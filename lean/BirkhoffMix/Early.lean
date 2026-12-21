module
public import BirkhoffMix.Reflect
public import BirkhoffMix.Stochastic
public import BirkhoffMix.Threshold
import all BirkhoffMix.Threshold
import BirkhoffMix.Harnack
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.BrownianMotion.QuadraticVariation
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section
noncomputable section

namespace BirkhoffMix
open Filter MeasureTheory ProbabilityTheory Set Reflection
open TauCeti TauCeti.Probability TauCeti.Finance
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

variable {k : ℕ}

/-! # Early separation on the unit-margin body (Chapter 10)

The driver has variance rate two. All clock times below are for X itself.
The identity matrix lives in the affine body, whereas the heat kernel acts on V.

`ReflectedRealization.radial_ito` and `ReflectedRealization.earlyBall_gap` use
the realization of 08 and the stochastic integral of X3. The entry point
`early` for 36 uses the unit-margin inputs of X2 on the driver space of 07.
The normal map of X1 supplies the realization. The Harnack estimate of X6
is used only to prove that the set defining the real infimum is nonempty.
-/

/-- The identity matrix, in physical coordinates. -/
def identityVertex (k : ℕ) : E k := matrixEquiv k 1

@[simp] theorem identityVertex_apply (i j : Fin k) :
    identityVertex k (i,j) = if i = j then 1 else 0 := by
  change (1 : Matrix (Fin k) (Fin k) ℝ) i j = _
  exact Matrix.one_apply

theorem identityVertex_mem (k : ℕ) : identityVertex k ∈ Body k 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j⟩
    rw [identityVertex_apply]
    split <;> norm_num
  · simp [rowSum]
  · simp [colSum]

/-- The starting point I in the centered coordinates of the Neumann kernel. -/
def identityStart (k : ℕ) : V k :=
  ⟨identityVertex k - center k 1, by
    constructor
    · intro i
      have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
      simp [center, Finset.sum_sub_distrib, hk]
    · intro j
      have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
      simp [center, Finset.sum_sub_distrib, hk]⟩

@[simp] theorem translate_identityStart (k : ℕ) :
    translate 1 (identityStart k) = identityVertex k := by
  simp [translate, identityStart]

theorem identityStart_mem (k : ℕ) : identityStart k ∈ relativeBody k 1 := by
  change translate 1 (identityStart k) ∈ Body k 1
  rw [translate_identityStart]
  exact identityVertex_mem k

/-- The profile at I, defined for every index for use with `StepLimit`. -/
def identityTV (P : HeatKernel k) (t : ℝ) : ℝ :=
  heatTV P 1 t.toNNReal (identityStart k)

def tableTrace (x : E k) : ℝ := ∑ i, x (i,i)

theorem dist_identity_sq (x : E k) :
    dist x (identityVertex k) ^ 2 = k + ‖x‖ ^ 2 - 2 * tableTrace x := by
  have hi : ‖identityVertex k‖ ^ 2 = (k : ℝ) := by
    rw [norm_sq, Fintype.sum_prod_type]
    simp [ite_pow]
  have ht : ⟪x, identityVertex k⟫ = tableTrace x := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp [tableTrace, RCLike.inner_apply]
  rw [dist_eq_norm, norm_sub_sq_real, hi, ht]
  ring

namespace Early

private theorem in_body (hk : 0 < k) :
    ∀ᵐ x ∂bodyUniform k 1, x ∈ Body k 1 := by
  rw [← bodyUniform_support hk one_pos]
  exact Measure.support_mem_ae

private theorem coord_integrable (hk : 0 < k) (p : Cell k) :
    Integrable (fun x : E k => x p) (bodyUniform k 1) := by
  have := bodyUniform_prob hk one_pos
  refine (integrable_const (1 : ℝ)).mono'
    (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).aestronglyMeasurable ?_
  filter_upwards [in_body hk] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 p)]
  exact (Finset.single_le_sum (fun j _ => hx.1 (p.1,j)) (Finset.mem_univ p.2)).trans_eq
    (hx.2.1 p.1)

private theorem trace_integrable (hk : 0 < k) : Integrable tableTrace (bodyUniform k 1) :=
  integrable_finsetSum _ fun i _ => coord_integrable hk (i,i)

end Early

/-- Column symmetry and unit row sums give mean trace one on the original body. -/
theorem integral_tableTrace (hk : 0 < k) : ∫ x, tableTrace x ∂bodyUniform k 1 = 1 := by
  let μ := bodyUniform k 1
  have : IsProbabilityMeasure μ := bodyUniform_prob hk one_pos
  have hdiag (i : Fin k) : (k : ℝ) * (∫ x, x (i,i) ∂μ) = 1 := by
    have hperm (j : Fin k) : (∫ x, x (i,i) ∂μ) = ∫ x, x (i,j) ∂μ := by
      let e := permute (1 : Equiv.Perm (Fin k)) (Equiv.swap i j)
      have he : μ.map e = μ := map_bodyUniform_permute hk one_pos _ _
      have h := integral_map (μ := μ) (φ := e) (f := fun x : E k => x (i,i))
        e.continuous_of_finiteDimensional.aemeasurable
        (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) (i,i)).aestronglyMeasurable
      rw [he] at h
      simpa [e, permute] using h
    calc
      _ = ∑ _j : Fin k, ∫ x, x (i,i) ∂μ := by simp
      _ = ∑ j, ∫ x, x (i,j) ∂μ := Finset.sum_congr rfl fun j _ => hperm j
      _ = ∫ x, ∑ j, x (i,j) ∂μ :=
        (integral_finsetSum _ fun j _ => Early.coord_integrable hk (i,j)).symm
      _ = ∫ _ : E k, (1 : ℝ) ∂μ := integral_congr_ae
        ((Early.in_body hk).mono fun _ hx => hx.2.1 i)
      _ = 1 := by simp
  change ∫ x, (∑ i, x (i,i)) ∂μ = 1
  rw [integral_finsetSum _ fun i _ => Early.coord_integrable hk (i,i)]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k : ℝ) ≠ 0)
  rw [Finset.mul_sum]
  unfold μ at hdiag
  simp [hdiag]

/-- The closed ball test, parametrized by its squared-radius deficit. -/
def earlyBall (k : ℕ) (A : ℝ) := {x : E k | dist x (identityVertex k) ^ 2 ≤ k - A}

theorem measurableSet_earlyBall (k : ℕ) (A : ℝ) : MeasurableSet (earlyBall k A) :=
  measurableSet_le (by fun_prop) measurable_const

theorem earlyBall_equilibrium (hk : 0 < k) {A : ℝ} (hA : 0 < A) :
    (bodyUniform k 1).real (earlyBall k A) ≤ 2 / A := by
  have := bodyUniform_prob hk one_pos
  have hpos : 0 ≤ᵐ[bodyUniform k 1] tableTrace :=
    (Early.in_body hk).mono fun _ hx => Finset.sum_nonneg fun i _ => hx.1 (i,i)
  have hm := mul_meas_ge_le_integral_of_nonneg hpos (Early.trace_integrable hk) (A/2)
  rw [integral_tableTrace hk] at hm
  have hsub : earlyBall k A ⊆ {x : E k | A/2 ≤ tableTrace x} := by
    intro x hx
    change dist x (identityVertex k) ^ 2 ≤ (k : ℝ) - A at hx
    rw [dist_identity_sq] at hx
    change A/2 ≤ tableTrace x
    linarith [sq_nonneg ‖x‖]
  refine (measureReal_mono hsub).trans ((le_div_iff₀ hA).mpr ?_)
  linarith

namespace Early

/-! ## The radial estimate

For a step ending at y, subtract the whole projected push from y before
expanding the square. This evaluates the boundary work at the right endpoint
and leaves a nonpositive square. The stochastic term still uses the left
endpoint. Only continuity and the support of the pushes enter the error.
-/

private def mass (l : E k) := ∑ p, l p

private theorem push_work {Z L : ℝ → E k} {z : E k} (hz : z ∈ Body k 1)
    (hL : PushSpec Z (fun t => «Π» k (L t)) L)
    {s t ε : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hosc : ∀ u ∈ Ioc s t, dist (Z t) (Z u) < ε) :
    ⟪Z t - z, L t - L s⟫ ≤ ε * (mass (L t) - mass (L s)) := by
  rw [PiLp.inner_apply, mass, mass, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  by_cases he : L t p = L s p
  · simp [he]
  have he' := mt (hL.flat p s t hs hst) he
  push Not at he'
  obtain ⟨u, hu, hu0⟩ := he'
  have hb := (PiLp.norm_apply_le (Z t - Z u) p).trans_lt
    (show ‖Z t - Z u‖ < ε by rw [← dist_eq_norm]; exact hosc u hu)
  rw [PiLp.sub_apply, hu0, sub_zero, Real.norm_eq_abs] at hb
  have hn := sub_nonneg.mpr (hL.mono p hs (hs.trans hst) hst)
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (by linarith [(le_abs_self (Z t p)), hz.1 p]) hn

private theorem radial_step {x y a l : E k}
    (hx : «Π» k x = x) (hy : «Π» k y = y)
    (he : y - «Π» k l = x + «Π» k a) :
    ‖y‖ ^ 2 - ‖x‖ ^ 2 ≤ 2 * ⟪x, a⟫ + ‖«Π» k a‖ ^ 2 + 2 * ⟪y, l⟫ := by
  have h := congrArg (fun v => ‖v‖ ^ 2) he
  rw [norm_sub_sq_real, norm_add_sq_real, ← proj_symmetric, hy, ← proj_symmetric, hx] at h
  linarith [sq_nonneg ‖«Π» k l‖]

private def gains {n : ℕ} (Z : ℝ → E k) (z : E k) (w : Driver k)
    (q : Fin (n + 1) → ℝ≥0) :=
  ∑ p, leftItoSum (fun t : ℝ≥0 => 2 * (Z t - z) p) (fun t => w t p) q

private def noiseSquare {n : ℕ} (w : Driver k) (q : Fin (n + 1) → ℝ≥0) :=
  ∑ p : Cell k, quadraticSum (fun t (b : Driver k) => «Π» k (b t) p) q w

private theorem gains_eq {n : ℕ} (Z : ℝ → E k) (z : E k) (w : Driver k)
    (q : Fin (n + 1) → ℝ≥0) :
    gains Z z w q = ∑ i : Fin n, 2 * ⟪Z (q i.castSucc) - z, w (q i.succ) - w (q i.castSucc)⟫ := by
  simp only [gains, leftItoSum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

private theorem noiseSquare_eq {n : ℕ} (w : Driver k) (q : Fin (n + 1) → ℝ≥0) :
    noiseSquare w q =
      ∑ i : Fin n, ‖«Π» k (w (q i.succ) - w (q i.castSucc))‖ ^ 2 := by
  simp only [noiseSquare, quadraticSum_def, norm_sq, map_sub, PiLp.sub_apply]
  rw [Finset.sum_comm]

private theorem radial_grid {Z L : ℝ → E k} {z : E k} {w : Driver k}
    (hz : z ∈ Body k 1) (h₀ : Z 0 = z)
    (hL : PushSpec Z (fun t => «Π» k (L t)) L)
    (he : ∀ t : ℝ≥0, Z t = z + «Π» k (w t) + «Π» k (L t))
    {T : ℝ≥0} {n : ℕ} {q : Fin (n + 1) → ℝ≥0} (hq : IsGridPartition T q)
    {ε : ℝ} (hosc : ∀ i : Fin n, ∀ u ∈ Ioc (q i.castSucc : ℝ) (q i.succ : ℝ),
      dist (Z (q i.succ)) (Z u) < ε) :
    dist (Z T) z ^ 2 ≤ gains Z z w q + noiseSquare w q + 2 * ε * mass (L T) := by
  have hproj (s : ℝ≥0) : «Π» k (Z s - z) = Z s - z := by
    rw [he, map_sub, map_add, map_add, proj_idempotent, proj_idempotent]
    abel
  have hstep (i : Fin n) :
      ‖Z (q i.succ) - z‖ ^ 2 - ‖Z (q i.castSucc) - z‖ ^ 2 ≤
        2 * ⟪Z (q i.castSucc) - z, w (q i.succ) - w (q i.castSucc)⟫ +
        ‖«Π» k (w (q i.succ) - w (q i.castSucc))‖ ^ 2 +
        2 * ε * (mass (L (q i.succ)) - mass (L (q i.castSucc))) := by
    have hs := NNReal.coe_le_coe.mpr (hq.monotone (Fin.castSucc_le_succ i))
    have hw := push_work hz hL (q i.castSucc).coe_nonneg hs (hosc i)
    apply (radial_step (hproj (q i.castSucc)) (hproj (q i.succ))
      (a := w (q i.succ) - w (q i.castSucc)) (l := L (q i.succ) - L (q i.castSucc)) ?_).trans
    · linarith only [hw]
    · rw [he, he, map_sub, map_sub]
      abel
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => hstep i
  rw [Fin.sum_univ_succ_sub_castSucc (fun i => ‖Z (q i) - z‖ ^ 2),
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ (2 * ε),
    Fin.sum_univ_succ_sub_castSucc (fun i => mass (L (q i))), hq.last_eq, hq.zero_eq,
    NNReal.coe_zero, h₀, hL.zero, show mass (0 : E k) = 0 by simp [mass],
    sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero] at hb
  rw [dist_eq_norm, gains_eq, noiseSquare_eq]
  exact hb

private theorem radial_limit {Z L : ℝ → E k} {z : E k} {w : Driver k}
    (hz : z ∈ Body k 1) (h₀ : Z 0 = z) (hc : Continuous Z)
    (hL : PushSpec Z (fun t => «Π» k (L t)) L)
    (he : ∀ t : ℝ≥0, Z t = z + «Π» k (w t) + «Π» k (L t))
    {T : ℝ≥0} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {m b : ℝ}
    (hg : Tendsto (fun n => gains Z z w (uniformNNRealGrid T (r n))) atTop (𝓝 m))
    (hb : Tendsto (fun n => noiseSquare w (uniformNNRealGrid T (r n))) atTop (𝓝 b)) :
    dist (Z T) z ^ 2 ≤ b + m := by
  have lim : Tendsto (fun ε : ℝ => m + b + 2 * ε * mass (L T)) (𝓝[>] 0) (𝓝 (b + m)) := by
    simpa [add_comm m b] using
      (show Continuous (fun ε : ℝ => m + b + 2 * ε * mass (L T)) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hc.continuousOn (s := Icc 0 (T : ℝ)))) ε hε
  have hmesh : Tendsto (fun n => (partitionMesh (uniformNNRealGrid T (r n)) : ℝ))
      atTop (𝓝 0) :=
    (NNReal.continuous_coe.continuousAt.tendsto.comp
      (tendsto_partitionMesh_uniformNNRealGrid T)).comp hr
  refine ge_of_tendsto ((hg.add hb).add_const (2 * ε * mass (L T))) ?_
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn
  let q := uniformNNRealGrid T (r n)
  have hq := isGridPartition_uniformNNRealGrid T (r n)
  refine radial_grid hz h₀ hL he hq ?_
  intro i u hu'
  have ht : (q i.succ : ℝ) ≤ T := NNReal.coe_le_coe.mpr (hq.mem_Icc i.succ).2
  have hs := (q i.castSucc).coe_nonneg.trans hu'.1.le
  refine hu _ ⟨(q i.succ).coe_nonneg, ht⟩ u ⟨hs, hu'.2.trans ht⟩ ?_
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu'.2)]
  exact lt_of_le_of_lt ((sub_le_sub_left hu'.1.le _).trans
    (coe_sub_coe_le_partitionMesh hq.monotone i)) hn

/-- One subsequence for the finitely many cells, chosen before the sample. -/
private theorem simultaneous {ι Ω F : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace F]
    {μ : Measure Ω} {f : ι → ℕ → Ω → F} {g : ι → Ω → F}
    (h : ∀ p, TendstoInMeasure μ (f p) atTop (g p)) (s : Finset ι) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ, ∀ p ∈ s,
      Tendsto (fun n => f p (r n) ω) atTop (𝓝 (g p ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, .of_forall fun _ p hp => (Finset.notMem_empty p hp).elim⟩
  | @insert p s _ ih =>
    obtain ⟨r, hr, hr'⟩ := ih
    obtain ⟨u, hu, hu'⟩ := ((h p).comp hr.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨r ∘ u, hr.comp hu, ?_⟩
    filter_upwards [hr', hu'] with ω hω hω' i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hω'
    · exact (hω i hi).comp hu.tendsto_atTop

/-! ## Stochastic integrals on the canonical driver space -/

private abbrev raw (k : ℕ) (t : ℝ≥0) (w : Driver k) := w t

private theorem raw_meas (k : ℕ) (t : ℝ≥0) :
    StronglyMeasurable (fun w p => standardDriver (raw k) p t w) := by
  apply Continuous.stronglyMeasurable
  unfold standardDriver raw
  fun_prop

variable {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k}
  {Z L : Driver k → ℝ → E k}
  {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Driver k))}

private theorem measurable_of_standard {Ω : Type*} {m : MeasurableSpace Ω} (f : Ω → Driver k)
    (hf : ∀ s p, Measurable[m] fun ω => standardDriver (raw k) p s (f ω)) :
    Measurable[m] f := by
  refine ContinuousMap.measurable_iff_eval.mpr fun s => ?_
  have ms := Measurable.of_eval (f := fun ω p => standardDriver (raw k) p s (f ω)) (hf s)
  have eq : (fun ω => f ω s) = fun ω =>
      Real.sqrt 2 • (WithLp.toLp 2 (fun p => standardDriver (raw k) p s (f ω)) : E k) := by
    funext ω
    ext p
    change f ω s p = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * f ω s p)
    rw [mul_inv_cancel_left₀ (by positivity)]
  rw [eq]
  exact (measurable_const (a := Real.sqrt 2)).smul ((PiLp.continuous_toLp 2 _).measurable.comp ms)

/-- Nonanticipation is used before taking the stochastic integral. A path cut
at time t and held constant afterwards is measurable in the past of the
standardized driver. -/
private theorem adapted (h : ReflectedRealization 1 P μ z Z L)
    (hW : IsFilteredIndepPreBrownian ℱ (standardDriver (raw k)) μ) :
    StronglyAdapted ℱ (fun t w => Z w t) := by
  intro t
  let cut (w : Driver k) : Driver k := ⟨fun s => w (min s t), by fun_prop⟩
  have me : Measurable[ℱ t] cut :=
    measurable_of_standard (m := ℱ t) cut fun s p =>
      ((hW.coord_isFilteredPreBrownianReal p).adapted (min s t)).mono
        (ℱ.mono (min_le_right s t)) le_rfl
  have he : (fun w => Z w (t : ℝ)) = (fun w => Z w (t : ℝ)) ∘ cut := by
    funext w
    exact (h.causal w (cut w) t fun s hs => by simp [cut, min_eq_left hs.2]).1
  change StronglyMeasurable[ℱ t] (fun w => Z w (t : ℝ))
  rw [he]
  exact ((h.measurable t).fst.comp me).stronglyMeasurable

/-- The displacement lies in V, so the driver can be left unprojected. -/
def radialIntegrand (z : E k) (Z : Driver k → ℝ → E k) (p : Cell k) (t : ℝ≥0)
    (w : Driver k) : ℝ := 2 * (Z w t - z) p

private theorem radial_cont (h : ReflectedRealization 1 P μ z Z L) (p : Cell k) (w : Driver k) :
    Continuous (radialIntegrand z Z p · w) :=
  continuous_const.mul ((PiLp.continuous_apply 2 _ p).comp
    (((h.continuous w).comp NNReal.continuous_coe).sub continuous_const))

private theorem radial_sq (h : ReflectedRealization 1 P μ z Z L) (t : ℝ≥0) (w : Driver k) :
    ∑ p, radialIntegrand z Z p t w ^ 2 ≤ 8 * (k : ℝ) := by
  have hz : z ∈ Body k 1 := h.initial w ▸ h.inside w 0
  have hb := body_dist_sq_le (h.inside w t) hz
  rw [dist_eq_norm] at hb
  simp only [radialIntegrand, mul_pow, ← Finset.mul_sum, ← norm_sq]
  linarith

private theorem integrable (h : ReflectedRealization 1 P μ z Z L)
    (hW : IsFilteredIndepPreBrownian ℱ (standardDriver (raw k)) μ) (p : Cell k) :
    BrownianIntegrable ℱ μ (radialIntegrand z Z p) := by
  have := hW.isProbabilityMeasure
  have ha : StronglyAdapted ℱ (radialIntegrand z Z p) := by
    intro t
    have hf : Continuous (fun x : E k => 2 * (x - z) p) := by fun_prop
    exact hf.comp_stronglyMeasurable (adapted h hW t)
  have hpred := ha.isStronglyPredictable_of_continuous (radial_cont h p)
  have hone : BrownianIntegrable ℱ μ (fun _ _ => (1 : ℝ)) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  have hb (t : ℝ≥0) (w : Driver k) :
      ‖radialIntegrand z Z p t w‖ ≤ Real.sqrt (8 * k) := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact (Finset.single_le_sum (f := fun i => radialIntegrand z Z i t w ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ p)).trans (radial_sq h t w)
  simpa only [one_mul] using hone.mul_of_bound hpred _ hb

private theorem bracket (h : ReflectedRealization 1 P μ z Z L) (T : ℝ≥0) (w : Driver k) :
    multiItoQuadVar (radialIntegrand z Z) T w ≤ (T : ℝ) * (8 * k) := by
  have hi (p : Cell k) : IntegrableOn (fun s => radialIntegrand z Z p s w ^ 2)
      (Ioc 0 T) nnvolume :=
    (((radial_cont h p w).pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  simp only [multiItoQuadVar_apply, itoQuadVar_apply]
  rw [← integral_finsetSum _ fun p _ => hi p]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  refine (integral_mono (integrable_finsetSum _ fun p _ => hi p)
    (integrable_const (8 * (k : ℝ))) (fun s => radial_sq h s w)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]

private theorem moment (h : ReflectedRealization 1 P μ z Z L)
    (hW : IsFilteredIndepPreBrownian ℱ (standardDriver (raw k)) μ) (T : ℝ≥0) :
    let M := rateTwoIto hW (radialIntegrand z Z)
    Integrable (fun w => M T w ^ 2) μ ∧ ∫ w, M T w ^ 2 ∂μ ≤ 16 * k * (T : ℝ) := by
  have := hW.isProbabilityMeasure
  have hc := h.noise.standardDriver_isIndepBrownian.ae_continuous
  have hi := integrable h hW
  constructor
  · exact (hW.memLp_indepMultiIto hc
      (fun i => (hi i).const_mul (Real.sqrt 2)) T).integrable_sq
  · rw [rateTwoIto_isometry hW hc hi T]
    have hb := integral_mono (hW.integrable_multiItoQuadVar hc hi T)
      (integrable_const ((T : ℝ) * (8 * k))) (bracket h T)
    rw [integral_const, probReal_univ, one_smul] at hb
    linarith

/-- Left sums of a continuous square-integrable predictable integrand. -/
private theorem left_limit {Ω : Type*} {m : MeasurableSpace Ω} {ν : Measure Ω}
    {F : Filtration ℝ≥0 m} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal F W ν) (hc : ∀ᵐ ω ∂ν, Continuous (W · ω))
    (hi : BrownianIntegrable F ν H) (hH : ∀ ω, Continuous (H · ω)) (T : ℝ≥0) :
    TendstoInMeasure ν (fun n ω =>
      leftItoSum (H · ω) (W · ω) (uniformNNRealGrid T n)) atTop (hW.itoIntegral H T) := by
  have hone : LocallyBrownianIntegrable F ν (fun _ _ => (1 : ℝ)) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have h := hW.tendstoInMeasure_leftItoSum_localItoIntegral_of_isCadlag hc
    hi.isStronglyPredictable.stronglyAdapted (fun ω => (hH ω).isCadlag) hone
    (isGridPartition_uniformNNRealGrid T)
    (NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_partitionMesh_uniformNNRealGrid T))
  have hl : leftLimProcess H = H := by
    ext t ω
    exact (hH ω).continuousWithinAt.leftLim_eq
  simp only [hl, mul_one] at h
  refine h.congr (fun n => ?_) ?_
  · filter_upwards [hW.localItoIntegral_one_indist hc] with ω hω
    exact congrArg (fun x => leftItoSum (H · ω) x (uniformNNRealGrid T n)) (funext hω)
  · exact (hW.localItoIntegral_eq_itoIntegral_indist hc hi).mono fun _ he => he T

private theorem gain_limit (h : ReflectedRealization 1 P μ z Z L)
    (hW : IsFilteredIndepPreBrownian ℱ (standardDriver (raw k)) μ)
    (p : Cell k) (T : ℝ≥0) :
    TendstoInMeasure μ (fun n (w : Driver k) =>
      leftItoSum (fun t : ℝ≥0 => 2 * (Z w t - z) p) (fun t => w t p) (uniformNNRealGrid T n))
      atTop ((hW.coord_isFilteredPreBrownianReal p).itoIntegral
        (fun t w => Real.sqrt 2 * radialIntegrand z Z p t w) T) := by
  have hl := left_limit (hW.coord_isFilteredPreBrownianReal p)
    (h.noise.standardDriver_isIndepBrownian.ae_continuous p)
    ((integrable h hW p).const_mul (Real.sqrt 2))
    (fun w => continuous_const.mul (radial_cont h p w)) T
  refine hl.congr_left fun n => .of_forall fun w => ?_
  simp only [leftItoSum_def, standardDriver, raw, radialIntegrand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  field_simp

/-- Variance per unit time of each projected coordinate. -/
private def rate (k : ℕ) : ℝ := 2 * (1 - 1 / (k : ℝ)) ^ 2

private theorem rate_pos (hk : 2 ≤ k) : 0 < rate k := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hu : 0 < 1 - 1 / (k : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using hk'))
  unfold rate
  positivity

private theorem sum_rate (hk : 2 ≤ k) (T : ℝ≥0) :
    (∑ _ : Cell k, rate k * (T : ℝ)) = 2 * d k * (T : ℝ) := by
  have hk' : 1 ≤ k := by omega
  simp only [rate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Cell, Fintype.card_prod,
    Fintype.card_fin, d, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hk', Nat.cast_one]
  field_simp

private theorem projected_standard (hk : 2 ≤ k) (hA : RawBM μ (raw k)) (p : Cell k) :
    IsPreBrownianReal (fun t (w : Driver k) => (Real.sqrt (rate k))⁻¹ * «Π» k (w t) p) μ := by
  let v : E k := «Π» k (EuclideanSpace.single p 1)
  have he (t : ℝ≥0) (w : Driver k) : ⟪v, raw k t w⟫ = «Π» k (w t) p := by
    simp [v, proj_symmetric, EuclideanSpace.inner_single_left, raw]
  have hg : IsGaussianProcess (fun t (w : Driver k) => «Π» k (w t) p) μ := by
    simpa only [he] using hA.linear_isGaussianProcess v
  have hz (t : ℝ≥0) : ∫ w : Driver k, «Π» k (w t) p ∂μ = 0 := by
    simpa only [he] using hA.linear_integral v t
  let c := Real.sqrt (rate k)
  have hc : 0 < c := Real.sqrt_pos.mpr (rate_pos hk)
  have hcsq : c ^ 2 = rate k := Real.sq_sqrt (rate_pos hk).le
  apply (hg.smul (fun _ => c⁻¹)).isPreBrownianReal_of_covariance
  · intro t
    simp [integral_const_mul, hz]
  · intro s t hst
    change cov[(fun w => c⁻¹ * projectedNoise (raw k) s w p),
      (fun w => c⁻¹ * projectedNoise (raw k) t w p); μ] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, hA.projected_covariance,
      min_eq_left hst, ite_eq_left rfl, ite_eq_left rfl]
    calc
      _ = (s : ℝ) * ((c ^ 2)⁻¹ * rate k) := by unfold rate; rw [← inv_pow]; ring
      _ = s := by rw [← hcsq, inv_mul_cancel₀ (by positivity), mul_one]

private theorem square_limit (hk : 2 ≤ k) (hA : RawBM μ (raw k)) (p : Cell k) (T : ℝ≥0) :
    TendstoInMeasure μ (fun n =>
      quadraticSum (fun t (w : Driver k) => «Π» k (w t) p) (uniformNNRealGrid T n)) atTop
      (fun _ => rate k * (T : ℝ)) := by
  have := hA.standardDriver_isIndepBrownian.toIsIndepPreBrownian.isProbabilityMeasure
  have h := projected_standard hk hA p
  have hq := isGridPartition_uniformNNRealGrid T
  have hm := h.tendstoInMeasure_quadraticSum (grid := uniformNNRealGrid T)
    (fun n => (hq n).monotone) (fun n => (hq n).zero_eq) (fun n => (hq n).last_eq)
    (fun n => coe_sub_coe_le_partitionMesh (hq n).monotone)
    (NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_partitionMesh_uniformNNRealGrid T))
  have hlim := hm.continuous_comp (φ := fun x => rate k * x) (by fun_prop)
    (.of_forall fun n => ((h.memLp_quadraticSum _).const_mul (rate k)).aestronglyMeasurable)
  refine hlim.congr (fun n => .of_forall fun w => ?_) (.of_forall fun w => by simp)
  simp only [quadraticSum_def, ← mul_sub, mul_pow, ← Finset.mul_sum]
  rw [← mul_assoc, inv_pow, Real.sq_sqrt (rate_pos hk).le, mul_inv_cancel₀ (rate_pos hk).ne',
    one_mul]

private theorem radial_at (hk : 2 ≤ k) (h : ReflectedRealization 1 P μ z Z L)
    (hW : IsFilteredIndepPreBrownian ℱ (standardDriver (raw k)) μ) (T : ℝ≥0) :
    ∀ᵐ w ∂μ, dist (Z w T) z ^ 2 ≤
      2 * d k * (T : ℝ) + rateTwoIto hW (radialIntegrand z Z) T w := by
  have lim (p : Cell k) := (gain_limit h hW p T).prodMk (square_limit hk h.noise p T)
  obtain ⟨r, hr, hlim⟩ := simultaneous lim Finset.univ
  filter_upwards [hlim, h.equation] with w hw he
  have hz : z ∈ Body k 1 := h.initial w ▸ h.inside w 0
  refine radial_limit hz (h.initial w) (h.continuous w) (h.pushes w) he hr.tendsto_atTop ?_ ?_
  · simp only [gains, rateTwoIto, indepMultiIto_apply]
    exact tendsto_finsetSum _ fun p hp => (hw p hp).fst_nhds
  · rw [← sum_rate hk T]
    exact tendsto_finsetSum _ fun p hp => (hw p hp).snd_nhds

end Early

variable {P : HeatKernel k} {μ : Measure (Driver k)}
  {z : E k} {Z L : Driver k → ℝ → E k}

/-- The radial martingale is the variance-two Itô integral of twice the
displacement against the driving matrix. This works for any filtration
in which the standardized driver is a family of independent Brownian motions. -/
theorem ReflectedRealization.radial_ito (h : ReflectedRealization 1 P μ z Z L) (hk : 2 ≤ k)
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Driver k))}
    (hW : IsFilteredIndepPreBrownian ℱ (standardDriver (fun t (w : Driver k) => w t)) μ) :
    let M := rateTwoIto hW (Early.radialIntegrand z Z)
    Martingale M ℱ μ ∧ (∀ᵐ w ∂μ, Continuous (M · w)) ∧ M 0 =ᵐ[μ] 0 ∧
    (∀ᵐ w ∂μ, ∀ t : ℝ≥0, dist (Z w t) z ^ 2 ≤ 2 * d k * (t : ℝ) + M t w) ∧
    ∀ t : ℝ≥0, Integrable (fun w => M t w ^ 2) μ ∧
      ∫ w, M t w ^ 2 ∂μ ≤ 16 * k * (t : ℝ) := by
  intro M
  obtain ⟨hm, hc, h₀⟩ := rateTwoIto_properties hW
    h.noise.standardDriver_isIndepBrownian.ae_continuous (Early.integrable h hW)
  refine ⟨hm, hc, h₀, ?_, Early.moment h hW⟩
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense (α := ℝ≥0)
  have : Countable D := hD.to_subtype
  filter_upwards [hc, ae_all_iff.mpr (fun t : D => Early.radial_at hk h hW t)] with w hw hDw
  have hs : IsClosed {t : ℝ≥0 | dist (Z w t) z ^ 2 ≤ 2 * d k * (t : ℝ) + M t w} :=
    isClosed_le ((((h.continuous w).comp NNReal.continuous_coe).dist continuous_const).pow 2)
      ((continuous_const.mul NNReal.continuous_coe).add hw)
  exact fun t => (closure_minimal (fun u hu => hDw ⟨u, hu⟩) hs) (hdense t)

/-- Radial estimate of Chapter 10, for every deterministic initial point.
The inequality holds simultaneously in time on a set of full probability. -/
theorem ReflectedRealization.radial_estimate (h : ReflectedRealization 1 P μ z Z L) (hk : 2 ≤ k) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Driver k)))
      (M : ℝ≥0 → Driver k → ℝ),
      Martingale M ℱ μ ∧ (∀ᵐ w ∂μ, Continuous (M · w)) ∧ M 0 =ᵐ[μ] 0 ∧
      (∀ᵐ w ∂μ, ∀ t : ℝ≥0, dist (Z w t) z ^ 2 ≤ 2 * d k * (t : ℝ) + M t w) ∧
      ∀ t : ℝ≥0, Integrable (fun w => M t w ^ 2) μ ∧
        ∫ w, M t w ^ 2 ∂μ ≤ 16 * k * (t : ℝ) := by
  have hW := h.noise.standardDriver_filtered_natural (Early.raw_meas k)
  exact ⟨_, rateTwoIto hW (Early.radialIntegrand z Z), h.radial_ito hk hW⟩

/-- A time no greater than `1/(2k) - A/k²` leaves expected drift at most
`k - 2A` and the martingale second moment at most eight. -/
private theorem early_clock (hk : 2 ≤ k) {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / (2 * k) - A / (k : ℝ) ^ 2) :
    2 * (d k : ℝ) * t ≤ k - 2 * A ∧ 16 * k * t ≤ 8 := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : (d k : ℝ) ≤ (k : ℝ) ^ 2 := by
    unfold d
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le k 1) 2
  constructor
  · calc
      _ ≤ 2 * (k : ℝ) ^ 2 * (1 / (2 * k) - A / (k : ℝ) ^ 2) :=
        mul_le_mul (by gcongr) ht' ht (by positivity)
      _ = _ := by field_simp
  · have ht'' := ht'.trans (sub_le_self _ (show 0 ≤ A / (k : ℝ) ^ 2 by positivity))
    field_simp at ht''
    linarith

/-- The moving law at I puts at most `8/A²` outside the ball. -/
theorem ReflectedRealization.earlyBall_compl
    (h : ReflectedRealization 1 P μ (identityVertex k) Z L) (hk : 2 ≤ k)
    {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (ht' : t ≤ 1 / (2 * k) - A / (k : ℝ) ^ 2) :
    μ.real {w | Z w t ∉ earlyBall k A} ≤ 8 / A ^ 2 := by
  have := h.noise.standardDriver_isIndepBrownian.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨_, M, _, _, _, hr, hm⟩ := h.radial_estimate hk
  obtain ⟨hd, h8⟩ := early_clock hk hA ht ht'
  let T : ℝ≥0 := ⟨t, ht⟩
  obtain ⟨hi, hb⟩ := hm T
  have hsub : {w | Z w t ∉ earlyBall k A} ≤ᵐ[μ] {w | A ^ 2 ≤ M T w ^ 2} := by
    filter_upwards [hr] with w hw hn
    change ¬dist (Z w t) (identityVertex k) ^ 2 ≤ (k : ℝ) - A at hn
    have hr' : dist (Z w t) (identityVertex k) ^ 2 ≤ 2 * d k * t + M T w := hw T
    exact pow_le_pow_left₀ hA.le (show A ≤ M T w by linarith) 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (A ^ 2)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((le_div_iff₀' (sq_pos_of_pos hA)).mpr (hmarkov.trans (hb.trans h8)))

/-- Difference of probabilities for the same physical ball, before
identifying the moving law with the Neumann kernel. -/
theorem ReflectedRealization.earlyBall_gap
    (h : ReflectedRealization 1 P μ (identityVertex k) Z L) (hk : 2 ≤ k)
    {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (ht' : t ≤ 1 / (2 * k) - A / (k : ℝ) ^ 2) :
    1 - 8 / A ^ 2 - 2 / A ≤
      μ.real {w | Z w t ∈ earlyBall k A} - (bodyUniform k 1).real (earlyBall k A) := by
  have := h.noise.standardDriver_isIndepBrownian.toIsIndepPreBrownian.isProbabilityMeasure
  have hm := h.earlyBall_compl hk hA ht ht'
  have hc : μ.real {w | Z w t ∉ earlyBall k A} = 1 - μ.real {w | Z w t ∈ earlyBall k A} :=
    probReal_compl_eq_one_sub ((measurableSet_earlyBall k A).preimage (h.measurable t).fst)
  rw [hc] at hm
  exact sub_le_sub (by linarith) (earlyBall_equilibrium (by omega) hA)

/-- Testing total variation against the same physical ball under both laws.
This holds throughout the early interval, including time zero. -/
theorem ReflectedRealization.earlyTV_lower
    (h : ReflectedRealization 1 P μ (identityVertex k) Z L) (hk : 2 ≤ k)
    (hP : NeumannSpec k 1 P) {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / (2 * k) - A / (k : ℝ) ^ 2) :
    1 - 8 / A ^ 2 - 2 / A ≤ identityTV P t := by
  have hk' : 0 < k := by omega
  have := relativeUniform_prob hk' one_pos
  have := hP.markov t.toNNReal
  obtain ⟨x, _, hx, hlaw, _⟩ := h.law
  have hx' : x = identityStart k := by
    rw [← translate_identityStart k] at hx
    exact Subtype.ext (add_left_cancel hx)
  subst x
  let B := earlyBall k A
  have hB := measurableSet_earlyBall k A
  have hmap := hlaw t.toNNReal
  rw [Real.coe_toNNReal _ ht] at hmap
  have he : μ {w | Z w t ∈ B} = P t.toNNReal (identityStart k) (translate 1 ⁻¹' B) := by
    have hm : Measurable (fun w => Z w t) := (h.measurable t).fst
    calc
      _ = (μ.map (fun w => Z w t)) B := (Measure.map_apply hm hB).symm
      _ = affineHeatLaw P 1 t.toNNReal (identityStart k) B := by rw [hmap]
      _ = _ := Measure.map_apply continuous_translate.measurable hB
  have hgap := h.earlyBall_gap hk hA ht ht'
  rw [Measure.real_def, he, bodyUniform, Measure.real_def,
    Measure.map_apply continuous_translate.measurable hB] at hgap
  exact hgap.trans (event_sub_le_tv (μ := P t.toNNReal (identityStart k))
    (ν := relativeUniform k 1) (s := translate 1 ⁻¹' B) (hB.preimage continuous_translate.measurable))

/-- At level α, the explicit choice A = 4/(1-α) leaves a strict gap. -/
private theorem early_gap {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) :
    α < 1 - 8 / (4 / (1 - α)) ^ 2 - 2 / (4 / (1 - α)) := by
  have hp : 0 < 1 - α := sub_pos.mpr ha.2
  field_simp
  nlinarith [mul_pos ha.1 hp]

/-- Every successful time satisfies the lower bound, even before proving
that a level is reached. No monotonicity or continuity of TV is required. -/
theorem ReflectedRealization.early_time_le
    (h : ReflectedRealization 1 P μ (identityVertex k) Z L)
    (hk : 2 ≤ k) (hP : NeumannSpec k 1 P) {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ hitSet (identityTV P) α) :
    1 / (2 * k) - (4 / (1 - α)) / (k : ℝ) ^ 2 ≤ t := by
  refine le_of_not_gt fun hlt => ?_
  exact (early_gap ha).not_ge
    ((h.earlyTV_lower hk hP (div_pos (by norm_num) (sub_pos.mpr ha.2)) ht.1 hlt.le).trans ht.2)

/-- Fixed-k bound for the real infimum. The reachability hypothesis is
discharged for the reflected Neumann process below. -/
theorem ReflectedRealization.early_hit
    (h : ReflectedRealization 1 P μ (identityVertex k) Z L)
    (hk : 2 ≤ k) (hP : NeumannSpec k 1 P) {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1)
    (hne : (hitSet (identityTV P) α).Nonempty) :
    1 / (2 * k) - (4 / (1 - α)) / (k : ℝ) ^ 2 ≤ hit (identityTV P) α :=
  le_csInf hne fun _ ht => h.early_time_le hk hP ha ht

/-- Left side of the step limit. Nothing is asserted at the critical constant. -/
def EarlyTV (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1/2 →
    Tendsto (fun k => f k (c / (k : ℝ))) atTop (𝓝 1)

/-- Quantified form of the one-sided error of order k⁻² at a fixed level. -/
def EarlyTimeLower (f : ℕ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    1 / (2 * k) - C / (k : ℝ) ^ 2 ≤ hit (f k) α

/-- Taking A proportional to k in the finite-dimensional ball test. -/
theorem earlyTV_of_reflection {K : (k : ℕ) → HeatKernel k}
    (hP : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k))
    (hI : ∀ k, 2 ≤ k → ∃ μ : Measure (Driver k), ∃ Z L,
      ReflectedRealization 1 (K k) μ (identityVertex k) Z L) :
    EarlyTV (fun k => identityTV (K k)) := by
  intro c hc hc'
  let A (k : ℕ) := (1/2 - c) * k
  have hA : Tendsto A atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hc') tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun k => A k ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hA
  have hlim : Tendsto (fun k => 1 - 8 / A k ^ 2 - 2 / A k) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hsq.const_div_atTop 8)).sub (hA.const_div_atTop 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨μ, Z, L, h⟩ := hI k hk
    refine h.earlyTV_lower hk (hP k hk) (A := A k) (mul_pos (sub_pos.mpr hc') kp) (by positivity) ?_
    unfold A
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have := (hP k hk).markov (c / (k : ℝ)).toNNReal
    have := relativeUniform_prob (k := k) (by omega) one_pos
    exact tv_le_one _ _

namespace Early

/-! ## Reachability for the real infimum

We only need a successful time at each fixed k. A coarse power Harnack
estimate suffices. Averaging in the second starting point and testing against
1 + α 𝟙_S controls the difference of the two probabilities on a Hahn set.
This argument uses no asymptotic late-time bound.
-/

private theorem averaged_square (hk : 0 < k) (hP : NeumannSpec k 1 P)
    (hH : DimensionFreeHarnack 1 P) {t : ℝ≥0} (ht : 0 < t)
    (hπ : P t ∘ₘ relativeUniform k 1 = relativeUniform k 1)
    {x : V k} (hx : x ∈ relativeBody k 1) {C : ℝ}
    (hC : Real.exp ((k : ℝ) / t) ≤ C)
    (f : V k → ℝ) (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h2 : ∀ y, f y ≤ 2) :
    (∫ z, f z ∂P t x) ^ 2 ≤ (∫ z, f z ^ 2 ∂relativeUniform k 1) * C := by
  have := relativeUniform_prob hk one_pos
  have := hP.markov t
  have ht' : 0 < (t : ℝ) := ht
  have hdist (y : V k) (hy : y ∈ relativeBody k 1) : dist x y ^ 2 ≤ 2 * k := by
    have hb := body_dist_sq_le (show translate 1 x ∈ Body k 1 from hx)
      (show translate 1 y ∈ Body k 1 from hy)
    change dist x.val y.val ^ 2 ≤ 2 * (k : ℝ)
    simpa only [translate, dist_add_left, one_pow, mul_one] using hb
  have hi : Integrable (fun z => f z ^ 2) (P t ∘ₘ relativeUniform k 1) := by
    rw [hπ]
    refine (integrable_const ((2 : ℝ)^2)).mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h0 z) (h2 z) _
  rw [Measure.comp_eq_comp_const_apply] at hi
  have hmean := Kernel.integral_comp hi
  rw [← Measure.comp_eq_comp_const_apply, hπ, Kernel.const_apply] at hmean
  rw [hmean, ← integral_mul_const]
  have hbody : ∀ᵐ y ∂relativeUniform k 1, y ∈ relativeBody k 1 :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k 1).measurableSet) _
  have hav : Integrable (fun y => ∫ z, f z ^ 2 ∂P t y) (relativeUniform k 1) := by
    simpa only [Kernel.const_apply] using hi.integral_comp
  refine le_trans (le_of_eq ?_) (integral_mono_ae (integrable_const ((∫ z, f z ∂P t x) ^ 2))
    (hav.mul_const C) ?_)
  · simp
  · filter_upwards [hbody] with y hy
    have hh := hH t ht 2 (by norm_num) x hx y hy f hf h0 ⟨2, h2⟩
    simp only [Real.rpow_two, sq_abs] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hC)
      (integral_nonneg fun z => sq_nonneg _))
    apply Real.exp_le_exp.mpr
    field_simp
    linarith [hdist y hy]

private theorem test_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {s : Set Ω} (hs : MeasurableSet s) (a : ℝ) :
    (∫ z, 1 + s.indicator (fun _ => a) z ∂ν) = 1 + ν.real s * a := by
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hs),
    integral_const, probReal_univ, one_smul, integral_indicator_const a hs, smul_eq_mul]

private theorem tv_of_square {Ω : Type*} [MeasurableSpace Ω] (ρ ν : Measure Ω)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1)
    (h : ∀ f : Ω → ℝ, Measurable f → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 2) →
      (∫ z, f z ∂ρ) ^ 2 ≤ (∫ z, f z ^ 2 ∂ν) * (1 + α ^ 2 / 4)) :
    tv ρ ν ≤ α := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition ν ρ
  rw [tv_comm, tv_hahn hs]
  let f := fun z => 1 + s.indicator (fun _ => α) z
  have hm : Measurable f := measurable_const.add (measurable_const.indicator hs.measurableSet)
  have hf (z) : 0 ≤ f z ∧ f z ≤ 2 := by
    by_cases hz : z ∈ s
    · simp only [f, indicator_of_mem hz]
      constructor <;> linarith [ha.1, ha.2]
    · norm_num [f, hz]
  have hsq : (fun z => f z ^ 2) = fun z =>
      1 + s.indicator (fun _ => 2 * α + α ^ 2) z := by
    funext z
    by_cases hz : z ∈ s <;> simp [f, hz]
    ring
  have hb := h f hm (fun z => (hf z).1) (fun z => (hf z).2)
  rw [hsq, test_integral ν hs.measurableSet] at hb
  unfold f at hb
  rw [test_integral ρ hs.measurableSet] at hb
  have hp : ν.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  have hupper : 1 + ν.real s * (2 * α + α ^ 2) ≤ 1 + 2 * α * ν.real s + α ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg α)]
  have hfour : 1 + ν.real s * (2 * α + α ^ 2) ≤ 4 := by
    have hα := mul_le_mul_of_nonneg_left hp ha.1.le
    linarith only [hupper, hα, ha.2, pow_le_pow_left₀ ha.1.le ha.2.le 2]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * α from mul_pos (by norm_num) ha.1)
  linarith only [hb, hupper, sq_nonneg (ρ.real s * α),
    mul_le_mul_of_nonneg_right hfour (sq_nonneg α)]

/-- A deliberately coarse time at which the target level is attained.
The constant is only used to make the set defining `hit` nonempty. -/
private theorem reaches (hk : 0 < k) (hP : NeumannSpec k 1 P)
    (hH : DimensionFreeHarnack 1 P)
    (hπ : ∀ t, P t ∘ₘ relativeUniform k 1 = relativeUniform k 1)
    {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) : (hitSet (identityTV P) α).Nonempty := by
  let C := 1 + α ^ 2 / 4
  have hc : 0 < Real.log C := Real.log_pos (lt_add_of_pos_right 1 (by
    have := ha.1
    positivity))
  let T := (k : ℝ) / Real.log C
  have hT : 0 < T := by unfold T; positivity
  have he : Real.exp ((k : ℝ) / (T.toNNReal : ℝ)) ≤ C := by
    rw [Real.coe_toNNReal _ hT.le, show (k : ℝ) / T = Real.log C by unfold T; field_simp,
      Real.exp_log (by unfold C; positivity)]
  have := hP.markov T.toNNReal
  have := relativeUniform_prob hk one_pos
  refine ⟨T, hT.le, tv_of_square (P T.toNNReal (identityStart k)) (relativeUniform k 1) ha ?_⟩
  exact averaged_square hk hP hH (Real.toNNReal_pos.mpr hT) (hπ _) (identityStart_mem k) he

/-- Test the weak equation with the constant one to preserve the volume
mean, including the trace at time zero. -/
private theorem invariant (hk : 0 < k) (hP : NeumannSpec k 1 P) (t : ℝ≥0) :
    P t ∘ₘ relativeUniform k 1 = relativeUniform k 1 := by
  have := relativeUniform_prob hk one_pos
  have := hP.markov t
  have htest : HeatSobolev 1 (fun _ : V k => 1) (fun _ => 0) := by
    refine ⟨memLp_const 1, memLp_const 0, fun _ _ => 1, fun _ _ => 0,
      fun _ => ⟨continuous_const, fun x => ?_⟩, ?_, ?_⟩
    · simpa using hasFDerivAt_const (1 : ℝ) x
    · simp
    · simp
      exact eLpNorm_zero
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h := hP.weak f
  obtain ⟨g, _, hw⟩ := h.gradient
  let F (s : ℝ) := ∫ x, ∫ y, f y ∂P s.toNNReal x ∂relativeUniform k 1
  have hF : ContinuousOn F (Ici 0) ∧ ∀ s > 0, HasDerivAt F 0 s := by
    simpa [F] using hw _ _ htest
  have hconst : EqOn F (fun _ => F 1) (Ioi 0) := by
    intro s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun r hr => (hF.2 r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hF.2 r hr).deriv) hs (by norm_num)
  have hall : EqOn F (fun _ => F 1) (Ici 0) :=
    hconst.of_subset_closure hF.1 continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  have hbody : ∀ᵐ x ∂relativeUniform k 1, x ∈ relativeBody k 1 :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k 1).measurableSet) _
  calc
    _ = F t := by
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
      · simp only [F, Kernel.const_apply, Real.toNNReal_coe]
      · rw [← Measure.comp_eq_comp_const_apply]
        exact f.integrable _
    _ = F 0 := (hall t.coe_nonneg).trans (hall le_rfl).symm
    _ = _ := integral_congr_ae (hbody.mono h.initial)

private theorem at_identity (hk : 2 ≤ k) (hP : NeumannSpec k 1 P)
    (hA : RawBM μ (fun t w => w t)) (hstat : StationaryNormalLaw 1 P μ) :
    ∃ Z L, ReflectedRealization 1 P μ (identityVertex k) Z L := by
  have := hA.standardDriver_isIndepBrownian.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨S⟩ := Skorokhod.reflectionNormalMap (k := k) (by omega) one_pos
  exact reflection hk one_pos hP S hA hstat _ (identityVertex_mem k)

end Early

/-- A finite-dimensional form with no reachability premise and an explicit
constant depending only on the level. -/
theorem early_hit_of_stationaryNormalLaw (hk : 2 ≤ k) (hP : NeumannSpec k 1 P)
    (hA : RawBM μ (fun t w => w t)) (hstat : StationaryNormalLaw 1 P μ)
    {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) :
    1 / (2 * k) - (4 / (1 - α)) / (k : ℝ) ^ 2 ≤ hit (identityTV P) α := by
  have := hA.standardDriver_isIndepBrownian.toIsIndepPreBrownian.isProbabilityMeasure
  have hk' : 0 < k := by omega
  obtain ⟨Z, L, h⟩ := Early.at_identity hk hP hA hstat
  have hH := Harnack.of_stationaryNormalLaw hk' one_pos hP hA hstat
  exact h.early_hit hk hP ha (Early.reaches hk' hP hH (Early.invariant hk' hP) ha)

/-- Lemma 10.1. The remaining inputs are the unit-body Neumann kernels,
the variance-two driver laws and their disintegrated stationary normal
representations. The starting point is I for every dimension. -/
theorem early {K : (k : ℕ) → HeatKernel k}
    (hP : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k))
    (hstat : ∀ k, 2 ≤ k → ∃ μ : Measure (Driver k),
      RawBM μ (fun t w => w t) ∧ StationaryNormalLaw 1 (K k) μ) :
    EarlyTV (fun k => identityTV (K k)) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, EarlyTimeLower (fun k => identityTV (K k)) α := by
  constructor
  · refine earlyTV_of_reflection hP fun k hk => ?_
    obtain ⟨μ, hA, hs⟩ := hstat k hk
    exact ⟨μ, Early.at_identity hk (hP k hk) hA hs⟩
  · intro α ha
    refine ⟨4 / (1 - α), div_pos (by norm_num) (sub_pos.mpr ha.2), ?_⟩
    filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨μ, hA, hs⟩ := hstat k hk
    exact early_hit_of_stationaryNormalLaw hk (hP k hk) hA hs ha

end BirkhoffMix
