module
public import BirkhoffMix.Matrix
public import BirkhoffMix.Uniform
public import Mathlib.Probability.BrownianMotion.Basic
import all BirkhoffMix.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

public section
noncomputable section

namespace BirkhoffMix

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
variable {P : Measure Ω} {A : ℝ≥0 → Ω → E k}

/-- The raw coordinates have variance rate two, and their coordinate processes are independent. -/
structure RawBM (P : Measure Ω) (A : ℝ≥0 → Ω → E k) : Prop where
  standard (p : Cell k) : IsBrownianReal (fun t ω => A (t / 2) ω p) P
  indep : iIndepFun (fun p : Cell k => fun ω t => A t ω p) P

/-- Projection acts on each sample value at each time. -/
@[expose] def projectedNoise (A : ℝ≥0 → Ω → E k) (t : ℝ≥0) (ω : Ω) : E k :=
  «Π» k (A t ω)

omit [MeasurableSpace Ω] in
theorem projectedNoise_mem (t : ℝ≥0) (ω : Ω) : projectedNoise A t ω ∈ V k :=
  proj_mem _

theorem RawBM.isGaussianProcess (h : RawBM P A) (p : Cell k) :
    IsGaussianProcess (fun t ω => A t ω p) P := by
  convert (h.standard p).isGaussianProcess.comp_right (fun t => t * 2) using 1
  simp [Function.comp_def]

theorem RawBM.covariance (h : RawBM P A) (p q : Cell k) (s t : ℝ≥0) :
    cov[fun ω => A s ω p, fun ω => A t ω q; P] =
      if p = q then 2 * ((min s t : ℝ≥0) : ℝ) else 0 := by
  classical
  split_ifs with hpq
  · subst q
    have hc := (h.standard p).covariance_eval (s * 2) (t * 2)
    simp only [mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)] at hc
    rw [hc, min_mul_mul_right]
    push_cast
    ring
  · have hi := (h.indep.indepFun hpq).comp (φ := fun f : ℝ≥0 → ℝ => f s) (ψ := fun f : ℝ≥0 → ℝ => f t)
        (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) s)
        (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t)
    exact hi.covariance_eq_zero
      ((h.isGaussianProcess p).hasGaussianLaw_eval s).memLp_two
      ((h.isGaussianProcess q).hasGaussianLaw_eval t).memLp_two

/-- Any linear functional of the raw driver is a centered Gaussian process.
The normalization of its covariance is the squared Euclidean norm of the coefficient vector. -/
theorem RawBM.linear_isGaussianProcess (h : RawBM P A) (c : E k) :
    IsGaussianProcess (fun t ω => ⟪c, A t ω⟫) P where
  hasGaussianLaw I := by
    let f (p : Cell k) (g : ℝ≥0 → ℝ) : I → ℝ := fun t => c p * g t
    have hind := h.indep.comp f (by intro p; fun_prop)
    have hlaw (p : Cell k) :
        HasGaussianLaw (fun ω => f p (fun t => A t ω p)) P :=
      ((h.isGaussianProcess p).hasGaussianLaw I).fun_smul (c p)
    have hsum := hind.hasGaussianLaw_fun_sum hlaw
    convert hsum using 1
    funext ω t
    simp [PiLp.inner_apply, f, mul_comm]

theorem RawBM.linear_covariance (h : RawBM P A) (c e : E k) (s t : ℝ≥0) :
    cov[fun ω => ⟪c, A s ω⟫, fun ω => ⟪e, A t ω⟫; P] =
      2 * ((min s t : ℝ≥0) : ℝ) * ⟪c, e⟫ := by
  classical
  have hinner (u : ℝ≥0) (a : E k) :
      (fun ω => ⟪a, A u ω⟫) = fun ω => ∑ p, a p * A u ω p := by
    funext ω
    simp [PiLp.inner_apply, mul_comm]
  have hmem (u : ℝ≥0) (a : E k) (p : Cell k) :
      MemLp (fun ω => a p * A u ω p) 2 P :=
    ((h.isGaussianProcess p).hasGaussianLaw_eval u).memLp_two.const_mul (a p)
  have : IsProbabilityMeasure P := (h.linear_isGaussianProcess c).isProbabilityMeasure
  rw [hinner s c, hinner t e, covariance_fun_sum_fun_sum (hmem s c) (hmem t e)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, h.covariance]
  have hdiag (p : Cell k) :
      (∑ q : Cell k, c p * (e q * (if p = q then 2 * ((min s t : ℝ≥0) : ℝ) else 0))) =
        2 * ((min s t : ℝ≥0) : ℝ) * (e p * c p) := by
    rw [Finset.sum_eq_single p]
    · simp; ring
    · intro q _ hqp
      simp [Ne.symm hqp]
    · simp
  simp_rw [hdiag, ← Finset.mul_sum]
  simp [PiLp.inner_apply]

private theorem cellUnit_eq_single (p : Cell k) :
    cellUnit p.1 p.2 = EuclideanSpace.single p 1 := by
  ext q
  rcases p with ⟨i, j⟩
  rcases q with ⟨a, b⟩
  by_cases hi : a = i <;> by_cases hj : b = j <;> simp [cellUnit, hi, hj]

private theorem inner_cellUnit (p : Cell k) (z : E k) :
    ⟪cellUnit p.1 p.2, z⟫ = z p := by
  rw [cellUnit_eq_single, EuclideanSpace.inner_single_left]
  simp

omit [MeasurableSpace Ω] in
private theorem inner_projectedNoise (p : Cell k) (t : ℝ≥0) (ω : Ω) :
    ⟪«Π» k (cellUnit p.1 p.2), A t ω⟫ = projectedNoise A t ω p := by
  rw [proj_symmetric, inner_cellUnit]
  rfl

theorem RawBM.linear_integral (h : RawBM P A) (c : E k) (t : ℝ≥0) :
    ∫ ω, ⟪c, A t ω⟫ ∂P = 0 := by
  have hsum (ω : Ω) : ⟪c, A t ω⟫ = ∑ p, c p * A t ω p := by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [hsum]
  rw [integral_finsetSum]
  · have hzero (p : Cell k) : ∫ ω, A t ω p ∂P = 0 := by
      simpa using (h.standard p).integral_eval (t * 2)
    simp [integral_const_mul, hzero]
  · exact fun p _ => ((h.isGaussianProcess p).hasGaussianLaw_eval t).integrable.const_mul _

theorem RawBM.linear_continuous (h : RawBM P A) (c : E k) :
    ∀ᵐ ω ∂P, Continuous (fun t => ⟪c, A t ω⟫) := by
  have hcont : ∀ᵐ ω ∂P, ∀ p, Continuous (fun t => A (t / 2) ω p) :=
    ae_all_iff.mpr fun p => (h.standard p).cont
  filter_upwards [hcont] with ω hω
  have hc (p : Cell k) : Continuous (fun t => A t ω p) := by
    have ht : Continuous (fun t : ℝ≥0 => t * 2) := continuous_id.mul continuous_const
    convert (hω p).comp ht using 1
    funext t
    simp
  have hsum : (fun t => ⟪c, A t ω⟫) = fun t => ∑ p, c p * A t ω p := by
    funext t
    simp [PiLp.inner_apply, mul_comm]
  rw [hsum]
  exact continuous_finsetSum _ (fun p _ => continuous_const.mul (hc p))

theorem RawBM.linear_zero (h : RawBM P A) (c : E k) :
    ∀ᵐ ω ∂P, ⟪c, A 0 ω⟫ = 0 := by
  have hzero : ∀ᵐ ω ∂P, ∀ p, A 0 ω p = 0 :=
    ae_all_iff.mpr fun p => by simpa using (h.standard p).eval_zero_ae_eq_zero
  filter_upwards [hzero] with ω hω
  simp [PiLp.inner_apply, hω]

/-- The covariance at two times. Taking `s = t` gives the covariance in Chapter 9. -/
theorem RawBM.projected_covariance (h : RawBM P A) (p q : Cell k) (s t : ℝ≥0) :
    cov[fun ω => projectedNoise A s ω p, fun ω => projectedNoise A t ω q; P] =
      2 * ((min s t : ℝ≥0) : ℝ) *
        (( (if p.1 = q.1 then 1 else 0 : ℝ) - 1 / k) *
         ( (if p.2 = q.2 then 1 else 0 : ℝ) - 1 / k)) := by
  have hrepl (u : ℝ≥0) (r : Cell k) :
      (fun ω => projectedNoise A u ω r) =
        fun ω => ⟪«Π» k (cellUnit r.1 r.2), A u ω⟫ := by
    funext ω
    exact (inner_projectedNoise r u ω).symm
  rw [hrepl s p, hrepl t q, h.linear_covariance, proj_symmetric, proj_idempotent,
    inner_cellUnit]
  rcases p with ⟨i, j⟩
  rcases q with ⟨a, b⟩
  rw [proj_cellUnit]
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  split_ifs <;> field_simp <;> ring

private theorem errorWeight_norm_sq (p : Cell k) :
    ‖cellUnit p.1 p.2 - «Π» k (cellUnit p.1 p.2)‖ ^ 2 =
      1 - (1 - 1 / (k : ℝ)) ^ 2 := by
  let e := cellUnit p.1 p.2
  have hdiag : «Π» k e p = (1 - 1 / (k : ℝ)) ^ 2 := by
    rcases p with ⟨i, j⟩
    simp [e, proj_cellUnit]
  have he : e p = 1 := by simp [e, cellUnit]
  change ‖e - «Π» k e‖ ^ 2 = _
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    proj_symmetric, proj_idempotent]
  change ⟪cellUnit p.1 p.2, e⟫ - ⟪cellUnit p.1 p.2, «Π» k e⟫ -
    (⟪cellUnit p.1 p.2, «Π» k e⟫ - ⟪cellUnit p.1 p.2, «Π» k e⟫) = _
  simp [inner_cellUnit, he, hdiag]

omit [MeasurableSpace Ω] in
private theorem inner_errorWeight (p : Cell k) (t : ℝ≥0) (ω : Ω) :
    ⟪cellUnit p.1 p.2 - «Π» k (cellUnit p.1 p.2), A t ω⟫ =
      A t ω p - projectedNoise A t ω p := by
  rw [inner_sub_left, inner_cellUnit, inner_projectedNoise]

/-- The projection error has variance rate `2 (1 - (1 - 1/k)^2)` in each cell. -/
theorem RawBM.projectionError_variance (h : RawBM P A) (p : Cell k) (t : ℝ≥0) :
    Var[fun ω => A t ω p - projectedNoise A t ω p; P] =
      2 * (t : ℝ) * (1 - (1 - 1 / (k : ℝ)) ^ 2) := by
  let f := cellUnit p.1 p.2 - «Π» k (cellUnit p.1 p.2)
  simp_rw [← inner_errorWeight]
  rw [← covariance_self ((h.linear_isGaussianProcess f).aemeasurable t),
    h.linear_covariance, min_self, real_inner_self_eq_norm_sq, errorWeight_norm_sq]

theorem RawBM.projectionError_variance_le (h : RawBM P A) (p : Cell k) (t : ℝ≥0) :
    Var[fun ω => A t ω p - projectedNoise A t ω p; P] ≤ 4 * (t : ℝ) / k := by
  rw [h.projectionError_variance]
  have hnonneg : 0 ≤ 2 * (t : ℝ) * (1 / (k : ℝ)) ^ 2 := by positivity
  linarith only [hnonneg, show 4 * (t : ℝ) / k = 4 * (t : ℝ) * (1 / k) by ring]


/-- The scalar exponential maximal inequality needed from X3, on arbitrary deterministic
time shifts. The drift is the exponential-martingale correction for variance rate `2 * r`. -/
@[expose] def GaussianMaximalInput (P : Measure Ω) : Prop :=
  ∀ (X : ℝ≥0 → Ω → ℝ) (r : ℝ), 0 ≤ r →
    IsGaussianProcess X P →
    (∀ t, ∫ ω, X t ω ∂P = 0) →
    (∀ s t, cov[X s, X t; P] = 2 * ((min s t : ℝ≥0) : ℝ) * r) →
    (∀ᵐ ω ∂P, Continuous (X · ω)) →
    ∀ (u : ℝ≥0) (θ : ℝ), 0 < θ → ∀ z : ℝ,
      P {ω | ∃ v : ℝ≥0, z + θ * r * (v : ℝ) < X (u + v) ω - X u ω} ≤
        ENNReal.ofReal (Real.exp (-θ * z))

private theorem RawBM.linear_expTail (h : RawBM P A) (hm : GaussianMaximalInput P)
    (c : E k) {r : ℝ} (hr : ‖c‖ ^ 2 ≤ r) (u : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) (z : ℝ) :
    P {ω | ∃ v : ℝ≥0, z + θ * r * (v : ℝ) < ⟪c, A (u + v) ω⟫ - ⟪c, A u ω⟫} ≤
      ENNReal.ofReal (Real.exp (-θ * z)) := by
  refine (measure_mono ?_).trans (hm _ (‖c‖ ^ 2) (sq_nonneg _) (h.linear_isGaussianProcess c)
    (h.linear_integral c) (fun s t => by rw [h.linear_covariance, real_inner_self_eq_norm_sq])
    (h.linear_continuous c) u θ hθ z)
  intro ω hω
  obtain ⟨v, hv⟩ := hω
  exact ⟨v, (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr hθ.le) v.coe_nonneg) z).trans_lt hv⟩

private theorem measure_exists_le {ι : Type*} [Fintype ι] (S : ι → Set Ω)
    (b : ℝ≥0∞) (hS : ∀ i, P (S i) ≤ b) :
    P {ω | ∃ i, ω ∈ S i} ≤ (Fintype.card ι : ℝ≥0∞) * b := by
  rw [show {ω | ∃ i, ω ∈ S i} = ⋃ i, S i by ext ω; simp]
  exact (measure_iUnion_fintype_le P S).trans
    ((Finset.sum_le_sum fun i _ => hS i).trans_eq (by simp [nsmul_eq_mul]))

private theorem RawBM.linear_window (h : RawBM P A) (hm : GaussianMaximalInput P)
    (c : E k) {r : ℝ} (hr : ‖c‖ ^ 2 ≤ r) (T : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) (R : ℝ) :
    P {ω | ∃ t : ℝ≥0, t ≤ T ∧ R < |⟪c, A t ω⟫|} ≤
      ENNReal.ofReal (2 * Real.exp (-θ * (R - θ * r * (T : ℝ)))) := by
  let z := R - θ * r * (T : ℝ)
  let S (e : E k) := {ω | ∃ v : ℝ≥0,
    z + θ * r * (v : ℝ) < ⟪e, A (0 + v) ω⟫ - ⟪e, A 0 ω⟫}
  have hr₀ : 0 ≤ r := (sq_nonneg _).trans hr
  have hset : {ω | ∃ t : ℝ≥0, t ≤ T ∧ R < |⟪c, A t ω⟫|} ≤ᵐ[P] S c ∪ S (-c) := by
    filter_upwards [h.linear_zero c] with ω hzero hω
    obtain ⟨t, ht, hval⟩ := hω
    have hb : z + θ * r * (t : ℝ) ≤ R := by
      dsimp [z]
      have := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (mul_nonneg hθ.le hr₀)
      linarith
    rcases lt_abs.mp hval with hp | hn
    · exact Or.inl ⟨t, by simpa [zero_add, hzero] using hb.trans_lt hp⟩
    · exact Or.inr ⟨t, by simpa [zero_add, inner_neg_left, hzero] using hb.trans_lt hn⟩
  have hpos := h.linear_expTail hm c hr 0 hθ z
  have hneg := h.linear_expTail hm (-c) (by simpa using hr) 0 hθ z
  calc
    _ ≤ P (S c ∪ S (-c)) := measure_mono_ae hset
    _ ≤ ENNReal.ofReal (Real.exp (-θ * z)) + ENNReal.ofReal (Real.exp (-θ * z)) :=
      (measure_union_le _ _).trans (add_le_add hpos hneg)
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← two_mul]

private theorem projected_norm_sq (p : Cell k) :
    ‖«Π» k (cellUnit p.1 p.2)‖ ^ 2 = (1 - 1 / (k : ℝ)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, proj_symmetric, proj_idempotent, inner_cellUnit]
  rcases p with ⟨i,j⟩
  simp [proj_cellUnit]

private theorem projected_norm_sq_le (p : Cell k) : ‖«Π» k (cellUnit p.1 p.2)‖ ^ 2 ≤ 1 := by
  rw [projected_norm_sq]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Fin.pos p.1
  have hdiv : 1 / (k : ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hk)
  have hdiv₀ : 0 ≤ 1 / (k : ℝ) := by positivity
  nlinarith [mul_nonneg hdiv₀ (sub_nonneg.mpr hdiv)]

/-- A two-sided bound for the maximum over all cells and times up to `T`. -/
theorem RawBM.projected_window_le (h : RawBM P A) (hm : GaussianMaximalInput P)
    (T : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) (R : ℝ) :
    P {ω | ∃ p t, t ≤ T ∧ R < |projectedNoise A t ω p|} ≤
      ENNReal.ofReal (2 * (k : ℝ) ^ 2 * Real.exp (-θ * (R - θ * (T : ℝ)))) := by
  let S (p : Cell k) := {ω | ∃ t, t ≤ T ∧ R < |projectedNoise A t ω p|}
  have hS (p : Cell k) : P (S p) ≤ ENNReal.ofReal (2 * Real.exp (-θ * (R - θ * T))) := by
    simpa [S, inner_projectedNoise] using
      h.linear_window hm («Π» k (cellUnit p.1 p.2)) (projected_norm_sq_le p) T hθ R
  calc
    _ ≤ (Fintype.card (Cell k) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-θ * (R - θ * (T : ℝ)))) :=
      measure_exists_le S _ hS
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      simp [Fintype.card_prod, pow_two]
      ring


/-- The all-cell window bound for the error between the raw and projected drivers. -/
theorem RawBM.error_window_le (h : RawBM P A) (hm : GaussianMaximalInput P)
    (T : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) (R : ℝ) :
    P {ω | ∃ p t, t ≤ T ∧ R < |A t ω p - projectedNoise A t ω p|} ≤
      ENNReal.ofReal (2 * (k : ℝ) ^ 2 *
        Real.exp (-θ * (R - θ * (2 / k) * (T : ℝ)))) := by
  let S (p : Cell k) := {ω | ∃ t, t ≤ T ∧ R < |A t ω p - projectedNoise A t ω p|}
  have hS (p : Cell k) : P (S p) ≤ ENNReal.ofReal (2 * Real.exp (-θ * (R - θ * (2/k) * T))) := by
    let c := cellUnit p.1 p.2 - «Π» k (cellUnit p.1 p.2)
    have hn : ‖c‖ ^ 2 ≤ 2 / (k : ℝ) := by
      rw [show c = _ from rfl, errorWeight_norm_sq]
      nlinarith [sq_nonneg (1 / (k : ℝ)), show 2 / (k : ℝ) = 2 * (1 / k) by ring]
    simpa [S, c, inner_errorWeight] using h.linear_window hm c hn T hθ R
  calc
    _ ≤ (Fintype.card (Cell k) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-θ * (R - θ * (2 / k) * (T : ℝ)))) :=
      measure_exists_le S _ hS
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      simp [Fintype.card_prod, pow_two]
      ring

/-- Failure mass for the simultaneous one-sided increment bound on `[0, 3k]`.
The two terms per cell and integer time control the forward increment and the
backward correction in the unit interval containing the starting time. -/
theorem RawBM.drawdown_le (h : RawBM P A) (hm : GaussianMaximalInput P)
    {b : ℝ} (hb : 0 < b) (z w : ℝ) :
    P {ω | ∃ (p : Cell k) (u v : ℝ≥0), u ≤ v ∧ v ≤ (3 * k : ℕ) ∧
        b * ((v : ℝ) - u) + (z + w + b + 1) <
          projectedNoise A v ω p - projectedNoise A u ω p} ≤
      ENNReal.ofReal ((k : ℝ)^2 * (3 * k + 1) * (Real.exp (-b * z) + Real.exp (-w))) := by
  let B := projectedNoise A
  let S (p : Cell k) (m : ℝ≥0) := {ω | ∃ t : ℝ≥0,
    z + b * (t : ℝ) < B (m + t) ω p - B m ω p}
  let U (p : Cell k) (m : ℝ≥0) := {ω | ∃ t : ℝ≥0,
    w + (t : ℝ) < B m ω p - B (m + t) ω p}
  let Q (a : Cell k × Fin (3 * k + 1)) := S a.1 (a.2.val : ℝ≥0) ∪ U a.1 (a.2.val : ℝ≥0)
  have hQ (a : Cell k × Fin (3 * k + 1)) :
      P (Q a) ≤ ENNReal.ofReal (Real.exp (-b * z) + Real.exp (-w)) := by
    let c := «Π» k (cellUnit a.1.1 a.1.2)
    have hS : P (S a.1 a.2.val) ≤ ENNReal.ofReal (Real.exp (-b * z)) := by
      simpa [S, B, c, inner_projectedNoise] using
        h.linear_expTail hm c (projected_norm_sq_le a.1) a.2.val hb z
    have hU : P (U a.1 a.2.val) ≤ ENNReal.ofReal (Real.exp (-w)) := by
      have hn : ‖-c‖ ^ 2 ≤ 1 := by simpa [c] using projected_norm_sq_le a.1
      simpa [U, B, c, inner_neg_left, inner_projectedNoise, neg_sub_neg, lt_sub_iff_add_lt, add_comm] using
        h.linear_expTail hm (-c) hn a.2.val (θ := 1) one_pos w
    rw [ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact (measure_union_le _ _).trans (add_le_add hS hU)
  have hsub : {ω | ∃ (p : Cell k) (u v : ℝ≥0), u ≤ v ∧ v ≤ (3 * k : ℕ) ∧
        b * ((v : ℝ) - u) + (z + w + b + 1) < B v ω p - B u ω p} ⊆
      {ω | ∃ a, ω ∈ Q a} := by
    rintro ω ⟨p, u, v, huv, hv, hgap⟩
    let m := ⌊(u : ℝ)⌋₊
    have hm : m ≤ 3 * k := Nat.floor_le_of_le (by exact_mod_cast huv.trans hv)
    have hmu : (m : ℝ≥0) ≤ u := by exact_mod_cast Nat.floor_le u.coe_nonneg
    have hmv : (m : ℝ≥0) ≤ v := hmu.trans huv
    refine ⟨(p, ⟨m, Nat.lt_succ_of_le hm⟩), ?_⟩
    by_contra hbad
    have hnS : ω ∉ S p (m : ℝ≥0) := fun hs => hbad (Or.inl hs)
    have hnU : ω ∉ U p (m : ℝ≥0) := fun hu => hbad (Or.inr hu)
    have hforward : B v ω p - B (m : ℝ≥0) ω p ≤ z + b * ((v : ℝ) - m) := by
      by_contra! hlt
      apply hnS
      exact ⟨v - m, by simpa [add_tsub_cancel_of_le hmv, NNReal.coe_sub hmv] using hlt⟩
    have hback : B (m : ℝ≥0) ω p - B u ω p ≤ w + ((u : ℝ) - m) := by
      by_contra! hlt
      apply hnU
      exact ⟨u - m, by simpa [add_tsub_cancel_of_le hmu, NNReal.coe_sub hmu] using hlt⟩
    have hx : (u : ℝ) - m < 1 := Nat.self_sub_floor_lt_one _
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hx.le)]
  calc
    _ ≤ P {ω | ∃ a, ω ∈ Q a} := measure_mono hsub
    _ ≤ (Fintype.card (Cell k × Fin (3 * k + 1)) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-b * z) + Real.exp (-w)) := measure_exists_le Q _ hQ
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      simp [Fintype.card_prod, pow_two]


section Uniform

open scoped Topology

variable {Start Sample : ℕ → Type*} [∀ k, MeasurableSpace (Sample k)]
variable {μ : (k : ℕ) → Start k → Measure (Sample k)}
variable {D : (k : ℕ) → Start k → ℝ≥0 → Sample k → E k}

private theorem highProb_of_tendsto_failure {G : (k : ℕ) → Start k → Set (Sample k)}
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hG : ∀ᶠ k in atTop, ∀ x, μ k x (G k x)ᶜ ≤ ENNReal.ofReal (f k)) :
    HighProb μ G := by
  intro ε hε
  have hf' : Tendsto (fun k => ENNReal.ofReal (f k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hf
  filter_upwards [hG, hf'.eventually (gt_mem_nhds hε)] with k hk hl
  exact fun x => (hk x).trans hl.le

private theorem exp_neg_mul_log (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.exp (-(n : ℝ) * Real.log r) = (r ^ n)⁻¹ := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr]

private theorem projected_highProb
    (hD : ∀ k x, RawBM (μ k x) (D k x))
    (hm : ∀ k x, GaussianMaximalInput (μ k x)) :
    HighProb μ (fun k x => {ω | ∀ (p : Cell k) (t : ℝ≥0), t ≤ (3 * k : ℕ) →
      |projectedNoise (D k x) t ω p| ≤ 6 * Real.sqrt ((k : ℝ) * Real.log k)}) := by
  refine highProb_of_tendsto_failure (f := fun k => 2 * (k : ℝ)⁻¹) ?_ ?_
  · have hlim := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using hlim.const_mul 2
  filter_upwards [eventually_ge_atTop 2] with k hk x
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  let L := Real.sqrt ((k : ℝ) * Real.log k)
  let θ := L / (k : ℝ)
  have hL : 0 < L := Real.sqrt_pos_of_pos (mul_pos hk₀ (Real.log_pos hk₁))
  have hθ : 0 < θ := div_pos hL hk₀
  have hsq : L ^ 2 = (k : ℝ) * Real.log k :=
    Real.sq_sqrt (mul_nonneg hk₀.le (Real.log_nonneg hk₁.le))
  have hexp : -θ * (6 * L - θ * (((3 * k : ℕ) : ℝ≥0) : ℝ)) = -3 * Real.log k := by
    push_cast
    dsimp [θ]
    field_simp
    nlinarith only [hsq]
  have hb := (hD k x).projected_window_le (hm k x) ((3 * k : ℕ) : ℝ≥0) hθ (6 * L)
  have hval : 2 * (k : ℝ)^2 * Real.exp (-3 * Real.log k) = 2 * (k : ℝ)⁻¹ := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, exp_neg_mul_log 3 hk₀]
    field_simp
  simpa only [Set.compl_ofPred, not_forall, not_le, exists_prop, hexp, hval] using hb

private theorem drawdown_highProb
    (hD : ∀ k x, RawBM (μ k x) (D k x))
    (hm : ∀ k x, GaussianMaximalInput (μ k x)) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ HighProb μ (fun k x => {ω |
      ∀ (p : Cell k) (u v : ℝ≥0), u ≤ v → v ≤ (3 * k : ℕ) →
        projectedNoise (D k x) v ω p - projectedNoise (D k x) u ω p ≤
          b * ((v : ℝ) - u) + C * Real.log k}) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 4 / b + 4 + (b + 1) / Real.log 2
  refine ⟨C, by positivity, highProb_of_tendsto_failure (f := fun k => 8 * (k : ℝ)⁻¹) ?_ ?_⟩
  · have hlim := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using hlim.const_mul 8
  filter_upwards [eventually_ge_atTop 2] with k hk x
  have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  let z := 4 * Real.log k / b
  let w := 4 * Real.log k
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hk₂
  have hC : z + w + b + 1 ≤ C * Real.log k := by
    have ht := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (b + 1) / Real.log 2 by positivity)
    have he : (b + 1) / Real.log 2 * Real.log 2 = b + 1 := div_mul_cancel₀ _ hlog₂.ne'
    dsimp [C, z, w]
    rw [he] at ht
    rw [add_mul, add_mul, div_mul_eq_mul_div]
    linarith
  have hsub : {ω | ∃ (p : Cell k) (u v : ℝ≥0), u ≤ v ∧ v ≤ (3 * k : ℕ) ∧
      b * ((v : ℝ) - u) + C * Real.log k <
        projectedNoise (D k x) v ω p - projectedNoise (D k x) u ω p} ⊆
      {ω | ∃ (p : Cell k) (u v : ℝ≥0), u ≤ v ∧ v ≤ (3 * k : ℕ) ∧
      b * ((v : ℝ) - u) + (z + w + b + 1) <
        projectedNoise (D k x) v ω p - projectedNoise (D k x) u ω p} := by
    rintro ω ⟨p, u, v, huv, hv, hval⟩
    exact ⟨p, u, v, huv, hv, (add_le_add_right hC _).trans_lt hval⟩
  have he₁ : -b * z = -(4 : ℕ) * Real.log k := by dsimp [z]; field_simp
  have he₂ : -w = -(4 : ℕ) * Real.log k := by dsimp [w]; ring
  have hval : (k : ℝ)^2 * (3 * k + 1) * (Real.exp (-b * z) + Real.exp (-w)) ≤
      8 * (k : ℝ)⁻¹ := by
    rw [he₁, he₂, exp_neg_mul_log 4 hk₀]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (show 0 ≤ (k : ℝ) - 1 by linarith)]
  simpa only [Set.compl_ofPred, not_forall, not_le, exists_prop] using
    (measure_mono hsub).trans (((hD k x).drawdown_le (hm k x) hb z w).trans
      (ENNReal.ofReal_le_ofReal hval))

private theorem error_highProb
    (hD : ∀ k x, RawBM (μ k x) (D k x))
    (hm : ∀ k x, GaussianMaximalInput (μ k x)) (T : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    HighProb μ (fun k x => {ω | ∀ (p : Cell k) (t : ℝ≥0), t ≤ T →
      |D k x t ω p - projectedNoise (D k x) t ω p| ≤ R}) := by
  let c := R ^ 2 / (8 * ((T : ℝ) + 1))
  have hc : 0 < c := by positivity
  have hlim : Tendsto (fun r : ℝ => r ^ (2 : ℝ) * Real.exp (-c * r)) atTop (𝓝 0) := by
    simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc
  refine highProb_of_tendsto_failure
    (f := fun k => 2 * (k : ℝ)^2 * Real.exp (-c * k)) ?_ ?_
  · simpa only [Real.rpow_two, Function.comp_def, mul_assoc, mul_zero] using
      (hlim.comp tendsto_natCast_atTop_atTop).const_mul 2
  filter_upwards [eventually_ge_atTop 1] with k hk x
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  let θ := (k : ℝ) * R / (4 * ((T : ℝ) + 1))
  have hθ : 0 < θ := by positivity
  have hcoef : θ * (2 / (k : ℝ)) * (T : ℝ) ≤ R / 2 := by
    have hT : 0 ≤ (T : ℝ) := T.coe_nonneg
    dsimp [θ]
    field_simp
    nlinarith
  have hexp : -θ * (R - θ * (2 / k) * (T : ℝ)) ≤ -c * k := by
    calc
      _ ≤ -θ * (R / 2) := mul_le_mul_of_nonpos_left (by linarith [hcoef]) (neg_nonpos.mpr hθ.le)
      _ = _ := by dsimp [θ, c]; field_simp; ring
  have hval := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
    (show 0 ≤ 2 * (k : ℝ)^2 by positivity)
  simpa only [Set.compl_ofPred, not_forall, not_le, exists_prop] using
    ((hD k x).error_window_le (hm k x) T hθ R).trans (ENNReal.ofReal_le_ofReal hval)

/-- Uniform path estimates for the projected driver and its difference from the raw driver. -/
structure ProjectedBounds (μ : (k : ℕ) → Start k → Measure (Sample k))
    (D : (k : ℕ) → Start k → ℝ≥0 → Sample k → E k) : Prop where
  fixedWindow (T : ℝ≥0) (R : ℝ) (hR : 0 < R) :
    HighProb μ (fun k x => {ω | ∀ (p : Cell k) (t : ℝ≥0), t ≤ T →
      |D k x t ω p - projectedNoise (D k x) t ω p| ≤ R})
  maximum :
    HighProb μ (fun k x => {ω | ∀ (p : Cell k) (t : ℝ≥0), t ≤ (3 * k : ℕ) →
      |projectedNoise (D k x) t ω p| ≤ 6 * Real.sqrt ((k : ℝ) * Real.log k)})
  drawdown (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ HighProb μ (fun k x => {ω |
      ∀ (p : Cell k) (u v : ℝ≥0), u ≤ v → v ≤ (3 * k : ℕ) →
        projectedNoise (D k x) v ω p - projectedNoise (D k x) u ω p ≤
          b * ((v : ℝ) - u) + C * Real.log k})

theorem projectedBounds (hD : ∀ k x, RawBM (μ k x) (D k x))
    (hm : ∀ k x, GaussianMaximalInput (μ k x)) : ProjectedBounds μ D where
  fixedWindow T _ hR := error_highProb hD hm T hR
  maximum := projected_highProb hD hm
  drawdown _ hb := drawdown_highProb hD hm hb

end Uniform

end BirkhoffMix
