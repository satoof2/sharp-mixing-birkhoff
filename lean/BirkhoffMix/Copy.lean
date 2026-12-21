module
import TauCeti.Algebra.BigOperators.Fin
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
public import BirkhoffMix.Ito
public import BirkhoffMix.Grid
import all BirkhoffMix.Uniform
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.BrownianMotion.Filtered
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.BrownianMotion.QuadraticVariation
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace BirkhoffMix.Copy
open MeasureTheory ProbabilityTheory Set Filter Reflection TauCeti TauCeti.Probability TauCeti.Finance
open scoped ENNReal NNReal Topology RealInnerProductSpace
variable {k : ℕ} {μ : Measure (Driver k)}

private lemma independent_vectors {ι A B Ω : Type*} [Fintype ι] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ι → Ω → A} {Y : ι → Ω → B}
    (mx : ∀ i, Measurable (X i)) (my : ∀ i, Measurable (Y i))
    (h : iIndepFun (fun i ω => (X i ω,Y i ω)) ρ) (hi : ∀ i, IndepFun (X i) (Y i) ρ) :
    IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) ρ := by
  have hx : iIndepFun X ρ := h.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hy : iIndepFun Y ρ := h.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hxy := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((mx i).prodMk (my i)).aemeasurable)).mp h
  have hpair (i : ι) := (hi i).map_prod_eq_prod_map_map (mx i).aemeasurable (my i).aemeasurable
  simp_rw [hpair] at hxy
  rw [indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_eval mx).aemeasurable
    (Measurable.of_eval my).aemeasurable,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mx i).aemeasurable)).mp hx,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (my i).aemeasurable)).mp hy]
  have he := measurePreserving_arrowProdEquivProdArrow A B ι
    (fun i => ρ.map (X i)) (fun i => ρ.map (Y i))
  have eq := he.map_eq
  rw [← hxy, Measure.map_map he.measurable (Measurable.of_eval fun i => (mx i).prodMk (my i))] at eq
  exact eq

abbrev Trace := ℝ≥0 → ℝ

def window (u h : ℝ≥0) (f : Trace) : Trace := fun t => f (u + min t h) - f u

def target (i : Fin k) (u h : ℝ≥0) (p : Cell k) (f : Trace) : Trace :=
  if p.1 = i then window u h f else 0

def visible (i : Fin k) (u h : ℝ≥0) (p : Cell k) (f : Trace) : Trace × Trace :=
  (fun t => f (min t u), if p.1 = i then 0 else window u h f)

def cells (w : Driver k) (p : Cell k) : Trace := fun t => w t p

def row (i : Fin k) (u h : ℝ≥0) (w : Driver k) (p : Cell k) :=
  target i u h p (cells w p)

def rest (i : Fin k) (u h : ℝ≥0) (w : Driver k) (p : Cell k) :=
  visible i u h p (cells w p)

variable (i : Fin k) (u h : ℝ≥0)

private lemma cells_meas (p : Cell k) : Measurable (fun w : Driver k => cells w p) :=
  Measurable.of_eval fun t =>
    (show Continuous (fun w : Driver k => w t p) by fun_prop).measurable

private lemma target_meas (p : Cell k) : Measurable (target i u h p) := by
  unfold target window
  by_cases e : p.1 = i
  · simp only [e, ↓reduceIte]
    fun_prop
  · simp only [e, ↓reduceIte]
    exact measurable_const

private lemma visible_meas (p : Cell k) : Measurable (visible i u h p) := by
  unfold visible window
  by_cases e : p.1 = i <;> simp only [e, ↓reduceIte] <;> fun_prop

lemma row_meas : Measurable (row i u h) :=
  Measurable.of_eval fun p => (target_meas i u h p).comp (cells_meas p)

lemma rest_meas : Measurable (rest i u h) :=
  Measurable.of_eval fun p => (visible_meas i u h p).comp (cells_meas p)

lemma row_rest_indep [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    IndepFun (row i u h) (rest i u h) μ := by
  apply independent_vectors (X := fun p w => target i u h p (cells w p))
    (Y := fun p w => visible i u h p (cells w p))
    (fun p => (target_meas i u h p).comp (cells_meas p))
    (fun p => (visible_meas i u h p).comp (cells_meas p))
  · exact ha.indep.comp (fun p f => (target i u h p f, visible i u h p f))
      fun p => (target_meas i u h p).prodMk (visible_meas i u h p)
  intro p
  by_cases e : p.1 = i
  · let τ : ℝ≥0 → Iic (u*2) := fun t =>
      ⟨min t u * 2, mul_le_mul_of_nonneg_right (min_le_right t u) (show (0:ℝ≥0) ≤ 2 from bot_le)⟩
    have H := ((ha.standard p).toIsPreBrownianReal.indepFun_shift (u*2)).comp
      (φ := fun f (t : ℝ≥0) => f (min t h * 2))
      (ψ := fun f => ((fun t => f (τ t)), (0 : Trace)))
      (Measurable.of_eval fun t => measurable_pi_apply _) (by fun_prop)
    unfold target visible window cells
    simpa [Function.comp_def, target, visible, e, window, cells, τ, ← add_mul, add_comm] using H
  · simp only [target, e, ↓reduceIte]
    exact indepFun_const_left _ _

/-- Only one row of the independent driver is observed in a given window. -/
def reveal (w : Driver k × Driver k) := (rest i u h w.1, row i u h w.2)

@[instance_reducible] def info (μ : Measure (Driver k)) : MeasurableSpace (Driver k × Driver k) :=
  eventuallyMeasurableSpace (MeasurableSpace.comap (reveal i u h) inferInstance) (ae (μ.prod μ))

private lemma extend_indep {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {ρ : Measure A} [IsProbabilityMeasure ρ]
    {X : A → B} {Y : A → C} {Z : A → D} (hx : Measurable X) (hy : Measurable Y)
    (hz : Measurable Z) (hi : IndepFun X Y ρ) :
    IndepFun (fun a : A × A => X a.1) (fun a => (Y a.1, Z a.2)) (ρ.prod ρ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hm : MeasurableSet ((fun a : A × A => (Y a.1, Z a.2)) ⁻¹' t) := ((hy.comp (measurable_fst (β := A))).prodMk (hz.comp measurable_snd)) ht
  have hm' : MeasurableSet ((fun a : A × A => X a.1) ⁻¹' s) := (hx.comp measurable_fst) hs
  rw [Measure.prod_apply_symm (hm'.inter hm),
    show (fun a : A × A => X a.1) ⁻¹' s = (X ⁻¹' s) ×ˢ univ by ext; simp,
    Measure.prod_prod, measure_univ, mul_one, Measure.prod_apply_symm hm,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hm)]
  refine lintegral_congr fun a => ?_
  rw [preimage_inter, show (fun x => (x, a)) ⁻¹' ((X ⁻¹' s) ×ˢ univ) = X ⁻¹' s by ext; simp]
  exact hi.measure_inter_preimage_eq_mul s ((fun y => (y, Z a)) ⁻¹' t) hs
    ((measurable_id.prodMk measurable_const) ht)

theorem row_indep_info [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    Indep (MeasurableSpace.comap (fun w : Driver k × Driver k => row i u h w.1) inferInstance)
      (info i u h μ) (μ.prod μ) := by
  have H : IndepFun (fun w : Driver k × Driver k => row i u h w.1) (reveal i u h)
      (μ.prod μ) := extend_indep (row_meas i u h) (rest_meas i u h) (row_meas i u h)
        (row_rest_indep i u h ha)
  rw [Indep_iff]
  rintro a b ha' ⟨c, hc, e⟩
  rw [measure_congr (Filter.EventuallyEqSet.inter (show a =ᵐ[μ.prod μ] a from .rfl) e),
    measure_congr e]
  exact (Indep_iff _ _ _).mp H a c ha' hc

def replaced (w : Driver k × Driver k) : Driver k :=
  ⟨fun t => WithLp.toLp 2 fun p =>
    (rest i u h w.1 p).2 t + row i u h w.2 p t, by
    apply (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ)).comp
    apply continuous_pi
    intro p
    change Continuous fun t => (rest i u h w.1 p).2 t + row i u h w.2 p t
    by_cases e : p.1 = i <;> simp [rest, visible, row, target, e, window, cells] <;> fun_prop⟩

lemma replaced_apply (w : Driver k × Driver k) (p : Cell k) {t : ℝ≥0} (ht : t ≤ h) :
    replaced i u h w t p =
      if p.1 = i then w.2 (u+t) p - w.2 u p else w.1 (u+t) p - w.1 u p := by
  by_cases e : p.1 = i <;> simp [replaced, rest, visible, row, target, e, window, cells, min_eq_left ht]

def path (S : NormalMap k k) (x : V k) (w : Driver k × Driver k) : Path k :=
  S.X (S.X (x, freezeDriver u w.1) u, replaced i u h w)

lemma path_eq (S : NormalMap k k) {x : V k} (hx : x ∈ relativeBody k k)
    (w : Driver k × Driver k) :
    path i u h S x w = S.X (S.X (x,w.1) u, replaced i u h w) := by
  unfold path
  rw [(S.causal x hx (freezeDriver u w.1) w.1 u
    (fun t ht => by simp [freezeDriver, min_eq_left ht.2])).1]

theorem path_meas (μ : Measure (Driver k)) (S : NormalMap k k) (x : V k) :
    Measurable[info i u h μ] (path i u h S x) := by
  have m : Measurable[info i u h μ] (reveal i u h) :=
    (Measurable.of_comap_le le_rfl).mono le_eventuallyMeasurableSpace le_rfl
  let : MeasurableSpace (Driver k × Driver k) := info i u h μ
  have m1 : Measurable[info i u h μ] (fun w : Driver k × Driver k => freezeDriver u w.1) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have mp (p : Cell k) : Measurable[info i u h μ]
        (fun w : Driver k × Driver k => w.1 (min t u) p) :=
      (measurable_pi_apply t).comp (((measurable_pi_apply p).comp m.fst).fst)
    exact (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ) |>.measurable).comp (Measurable.of_eval mp)
  have m2 : Measurable[info i u h μ] (replaced i u h) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ) |>.measurable).comp (Measurable.of_eval fun p =>
      ((measurable_pi_apply t).comp (((measurable_pi_apply p).comp m.fst).snd)).add
        ((measurable_pi_apply t).comp ((measurable_pi_apply p).comp m.snd)))
  have me := (show Continuous (fun b : Path k => b u) by fun_prop).measurable
  exact S.measurable.comp ((me.comp (S.measurable.comp
    ((measurable_const (a := x)).prodMk m1))).prodMk m2)

private def rightSum {n : ℕ} (f g : ℝ≥0 → ℝ) (τ : Fin (n+1) → ℝ≥0) :=
  ∑ j : Fin n, f (τ j.succ) * (g (τ j.succ) - g (τ j.castSucc))

private theorem tendsto_push_right_zero {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Monotone g)
    (hflat : ∀ s t, s ≤ t → (∀ u ∈ Ioc s t, f u ≠ 0) → g t = g s) (T : ℝ≥0) :
    Tendsto (fun n => rightSum f g (uniformNNRealGrid T n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := g T - g 0
  have hb : 0 ≤ b := sub_nonneg.mpr (hg bot_le)
  let a := ε / (b + 1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hf.continuousOn) a ha
  have ht : Tendsto (fun n => (partitionMesh (uniformNNRealGrid T n) : ℝ)) atTop (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_partitionMesh_uniformNNRealGrid T)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  let τ := uniformNNRealGrid T n
  have hτ : IsGridPartition T τ := isGridPartition_uniformNNRealGrid T n
  rw [Real.dist_eq, sub_zero, rightSum]
  calc
    _ ≤ ∑ i : Fin (2 ^ n), a * (g (τ i.succ) - g (τ i.castSucc)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hi := hτ.monotone (Fin.castSucc_le_succ i)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hg hi))]
      by_cases he : g (τ i.succ) = g (τ i.castSucc)
      · change |f (τ i.succ)| * (g (τ i.succ) - g (τ i.castSucc)) ≤ _
        rw [he, sub_self, mul_zero, mul_zero]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hg hi))
      have hx := mt (hflat _ _ hi) he
      push Not at hx
      obtain ⟨u, hu, hz⟩ := hx
      have hd : dist (τ i.succ) u < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.2))]
        exact (sub_le_sub_left (NNReal.coe_le_coe.mpr hu.1.le) _).trans_lt
          ((coe_sub_coe_le_partitionMesh hτ.monotone i).trans_lt hn)
      have hm := hmod _ (hτ.mem_Icc i.succ) u ⟨bot_le, hu.2.trans (hτ.mem_Icc i.succ).2⟩ hd
      rw [Real.dist_eq, hz, sub_zero] at hm
      exact hm.le
    _ = a * b := by
      rw [← Finset.mul_sum, Fin.sum_univ_succ_sub_castSucc (fun i : Fin (2 ^ n + 1) => g (τ i)),
        hτ.last_eq, hτ.zero_eq]
    _ < ε := by
      have he : a * (b + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith

/-- The cross terms are nonpositive. Each self term tends to zero by flatness. -/
theorem reflection_sign {a : ℝ} {w v : Driver k} {X Y : Path k} {L M : ℝ≥0 → E k}
    (hx : Regulates a w X L) (hy : Regulates a v Y M) (T : ℝ≥0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (∑ j : Fin (2^n),
      let τ := uniformNNRealGrid T n
      ⟪(X (τ j.succ)).val - (Y (τ j.succ)).val,
        (L (τ j.succ) - M (τ j.succ)) - (L (τ j.castSucc) - M (τ j.castSucc))⟫) ≤ ε := by
  let f (p : Cell k) (t : ℝ≥0) := translate a (X t) p
  let g (p : Cell k) (t : ℝ≥0) := translate a (Y t) p
  let B (n : ℕ) := ∑ p, (rightSum (f p) (fun t => L t p) (uniformNNRealGrid T n) +
    rightSum (g p) (fun t => M t p) (uniformNNRealGrid T n))
  have hb : Tendsto B atTop (𝓝 0) := by
    have H (p : Cell k) := (tendsto_push_right_zero (f := f p)
      (by unfold f translate; fun_prop) (hx.mono p) (hx.flat p) T).add
        (tendsto_push_right_zero (f := g p) (by unfold g translate; fun_prop)
          (hy.mono p) (hy.flat p) T)
    simpa [B] using tendsto_finsetSum (Finset.univ : Finset (Cell k)) fun p _ => H p
  filter_upwards [hb.eventually (gt_mem_nhds he)] with n hn
  refine le_trans ?_ (le_of_lt hn)
  simp only [PiLp.inner_apply, Real.inner_apply]
  rw [Finset.sum_comm]
  unfold B
  refine Finset.sum_le_sum fun p _ => ?_
  have hp (t : ℝ≥0) : (X t).val p - (Y t).val p = f p t - g p t := by
    simp [f,g,translate]
  simp only [rightSum, PiLp.sub_apply, hp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  let τ := uniformNNRealGrid T n
  have hj := (isGridPartition_uniformNNRealGrid T n).monotone (Fin.castSucc_le_succ j)
  have h1 := mul_nonneg (show 0 ≤ f p (τ j.succ) from (hx.inside _).1 p)
    (sub_nonneg.mpr (hy.mono p hj))
  have h2 := mul_nonneg (show 0 ≤ g p (τ j.succ) from (hy.inside _).1 p)
    (sub_nonneg.mpr (hx.mono p hj))
  unfold τ at h1 h2
  linarith

section Stop
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] {W H : ι → ℝ≥0 → Ω → ℝ}

/-- The progressive filtration here is separate from the completed window information. -/
theorem stopped_tail (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (U : ℝ≥0 → Ω → ℝ) {b : ℝ} (hh : 0 < h) (hb : 4 * (k : ℝ) * h < b)
    (hit : ∀ᵐ ω ∂P, (∃ t ≤ h, b < U t ω) → ∃ t ≤ h, b ≤ stoppedProcess U τ t ω)
    (energy : ∀ᵐ ω ∂P, ∀ t ≤ h, stoppedProcess U τ t ω ≤
      4 * (k : ℝ) * t + stoppedProcess (multiLocalItoIntegral hW H) τ t ω)
    (bracket : ∀ᵐ ω ∂P, ∀ t ≤ h, stoppedProcess (multiItoQuadVar H) τ t ω ≤
      16 * (h : ℝ) * b) :
    P {ω | ∃ t ≤ h, b < U t ω} ≤
      ENNReal.ofReal (Real.exp (-(b - 4 * (k : ℝ) * h)^2 / (32 * h * b))) := by
  have hb' : 0 < b := lt_of_le_of_lt (by positivity) hb
  rw [show 32 * (h : ℝ) * b = 2 * (16 * h * b) by ring]
  refine (measure_mono_ae ?_).trans (stoppedLocalIto_gaussian_maximal hW hc hH hτ
    (by positivity) (sub_pos.mpr hb) bracket)
  filter_upwards [hit, energy] with ω hw he hw'
  obtain ⟨t, ht, hx⟩ := hw hw'
  refine ⟨t, ht, ?_⟩
  have ht' : (t : ℝ) ≤ h := ht
  linarith [he t ht, mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 4 * (k : ℝ))]

private lemma stop_at (t : ℝ≥0) (r : WithTop ℝ≥0) :
    ∃ s : ℝ≥0, min (↑t : WithTop ℝ≥0) r = ↑s ∧ s ≤ t ∧ ↑s ≤ r := by
  cases r with
  | top => exact ⟨t, min_eq_left le_top, le_rfl, le_top⟩
  | coe r => exact ⟨min t r, by simp, min_le_left _ _, WithTop.coe_le_coe.mpr (min_le_right _ _)⟩

theorem energy_tail (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j))
    (hm : ∀ j ω, Continuous (H j · ω))
    (U : ℝ≥0 → Ω → ℝ) (ha : Adapted ℱ U) (hu : ∀ ω, Continuous (U · ω))
    (h0 : ∀ ω, U 0 ω = 0) {b : ℝ} (hh : 0 < h) (hb : 4 * (k : ℝ) * h < b)
    (energy : ∀ᵐ ω ∂P, ∀ t ≤ h, U t ω ≤ 4 * (k : ℝ) * t + multiLocalItoIntegral hW H t ω)
    (rate : ∀ ω, ∀ t ≤ h, ∑ j, H j t ω ^ 2 ≤ 16 * U t ω) :
    P {ω | ∃ t ≤ h, b < U t ω} ≤
      ENNReal.ofReal (Real.exp (-(b - 4 * (k : ℝ) * h)^2 / (32 * h * b))) := by
  have hb' : 0 < b := lt_of_le_of_lt (by positivity) hb
  let τ := hittingAfter U (Ici b) 0
  have hτ : IsStoppingTime ℱ τ := ha.isStoppingTime_hittingAfter_of_isClosed hu isClosed_Ici 0
  apply stopped_tail h hW hc hH hτ U hh hb
  · refine .of_forall fun ω hw => ?_
    obtain ⟨t,ht,he⟩ := hw
    have hr : τ ω ≤ ↑h := (isClosed_Ici.hittingAfter_le_iff (hu ω)).mpr
      ⟨t, ⟨bot_le, ht⟩, he.le⟩
    obtain ⟨s,hs,_,hmem⟩ := isClosed_Ici.exists_hittingAfter_eq (hu ω)
      (ne_top_of_le_ne_top WithTop.coe_ne_top hr)
    refine ⟨h,le_rfl,?_⟩
    change τ ω = ↑s at hs
    rw [stoppedProcess, min_eq_right hr, hs]
    exact hmem
  · filter_upwards [energy] with ω he t ht
    obtain ⟨s,hs,hst,_⟩ := stop_at t (τ ω)
    rw [stoppedProcess, stoppedProcess, hs]
    exact (he s (hst.trans ht)).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from hst) (by positivity)) _)
  · refine .of_forall fun ω t ht => ?_
    obtain ⟨s,hs,hst,hsr⟩ := stop_at t (τ ω)
    rw [stoppedProcess, hs]
    change multiItoQuadVar H s ω ≤ _
    have hi (j : ι) : IntegrableOn (fun r => H j r ω ^ 2) (Ioc 0 s) nnvolume :=
      (((hm j ω).pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    simp only [multiItoQuadVar_apply, itoQuadVar_apply]
    rw [← integral_finsetSum _ fun j _ => hi j]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 s)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    refine (integral_mono_ae (integrable_finsetSum _ fun j _ => hi j)
      (integrable_const (16 * b)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (rate ω r (hr.2.trans (hst.trans ht))).trans
        (mul_le_mul_of_nonneg_left ((hu ω).le_of_le_hittingAfter_Ici bot_le
          (by change U 0 ω ≤ b; rw [h0]; exact hb'.le) ((WithTop.coe_le_coe.mpr hr.2).trans hsr)) (by norm_num))
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal]
      nlinarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ h from hst.trans ht) hb'.le]
end Stop

def threshold (k : ℕ) : ℝ := (k : ℝ) ^ (3 / 2 : ℝ)

private lemma threshold_large :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ threshold k ∧ 8 * (k : ℝ) * h ≤ threshold k := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (max 1 (8 * (h : ℝ)))),
    eventually_gt_atTop 0] with k hk hk0
  have he : threshold k = (k : ℝ) * (k : ℝ) ^ (1/2:ℝ) := by
    rw [threshold, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  rw [he]
  obtain ⟨ha,hb⟩ := max_le_iff.mp (show max 1 (8 * (h:ℝ)) ≤ (k:ℝ) ^ (1/2:ℝ) from hk)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]

private lemma tail_le (hh : 0 < h) {b : ℝ} (hk : 0 < k)
    (hl : (k : ℝ) ≤ b) (hb : 8 * (k : ℝ) * h ≤ b) :
    -(b - 4 * (k : ℝ) * h)^2 / (32 * h * b) ≤ -(1 / (128 * (h : ℝ))) * k := by
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hl
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl hb'.le,
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ b/2)
      (by linarith : b/2 ≤ b - 4 * (k:ℝ) * h) 2]

/-- No joint independence across windows is needed for this step. -/
theorem simultaneous {Start Ω J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, Fintype (J n)] (P : (n : ℕ) → Start n → Measure (Ω n))
    (U : (n : ℕ) → Start n → J n → ℝ≥0 → Ω n → ℝ)
    (hh : 0 < h) {C : ℝ} (hc : 0 ≤ C)
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ C * (n : ℝ)^2)
    (tail : ∀ᶠ n : ℕ in atTop, ∀ x j, 4 * (n : ℝ) * h < threshold n →
      P n x {ω | ∃ t ≤ h, threshold n < U n x j t ω} ≤ ENNReal.ofReal
        (Real.exp (-(threshold n - 4 * (n : ℝ) * h)^2 / (32 * h * threshold n)))) :
    HighProb P (fun n x => {ω | ∀ j, ∀ t ≤ h, U n x j t ω ≤ threshold n}) := by
  let c := 1 / (128 * (h : ℝ))
  have hc' : 0 < c := by positivity
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (C * (n : ℝ)^2 * Real.exp (-c * n))) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r ^ (2 : ℝ) * Real.exp (-c * r)) atTop (𝓝 0) := by
      simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc'
    simpa only [Real.rpow_two, Function.comp_def, mul_assoc, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((ht.comp tendsto_natCast_atTop_atTop).const_mul C)
  intro ε hε
  filter_upwards [card, tail, threshold_large h, eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds hε)] with n hn ht hb hn0 hl x
  let F (j : J n) := {ω | ∃ t ≤ h, threshold n < U n x j t ω}
  have hf (j : J n) : P n x (F j) ≤ ENNReal.ofReal (Real.exp (-c * n)) :=
    (ht x j (by nlinarith [hb.2, show 0 < (n:ℝ) * h by positivity])).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (tail_le h hh hn0 hb.1 hb.2)))
  refine le_trans ?_ (le_of_lt hl)
  refine (measure_mono (t := ⋃ j, F j) ?_).trans ((measure_iUnion_fintype_le _ F).trans
    ((Finset.sum_le_sum fun j _ => hf j).trans ?_))
  · simp [F, subset_def]
  · rw [ENNReal.ofReal_mul (by positivity)]
    simpa [nsmul_eq_mul] using mul_le_mul_left (ENNReal.ofReal_le_ofReal hn)
      (ENNReal.ofReal (Real.exp (-c * n)))

abbrev Pair (k : ℕ) := Driver k × Driver k
abbrev Index (k : ℕ) := Cell k ⊕ Cell k

def W : Index k → ℝ≥0 → Pair k → ℝ
  | .inl p, t, w => driverVector k t w.1 p
  | .inr p, t, w => driverVector k t w.2 p

lemma wm (t : ℝ≥0) : StronglyMeasurable (fun w : Pair k => fun j => W j t w) := by
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  rintro (p|p)
  · exact (measurable_pi_apply p).comp ((driverVector_measurable k t).measurable.comp measurable_fst)
  · exact (measurable_pi_apply p).comp ((driverVector_measurable k t).measurable.comp measurable_snd)

def progress (k : ℕ) := Filtration.natural (fun t (w : Pair k) j => W j t w) wm

lemma pair_noise [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    IsFilteredIndepPreBrownian (progress k) W (μ.prod μ) := by
  have ho := ha.standardDriver_isIndepBrownian.toIsIndepPreBrownian
  let Z (p : Cell k) (w : Driver k) (t : ℝ≥0) := driverVector k t w p
  have mz (p) : Measurable (Z p) := Measurable.of_eval fun t =>
    (measurable_pi_apply p).comp (driverVector_measurable k t).measurable
  have mw (j : Index k) : Measurable (fun w : Pair k => fun t => W j t w) :=
    Measurable.of_eval fun t => (measurable_pi_apply j).comp (wm t).measurable
  suffices hb : IsIndepPreBrownian W (μ.prod μ) from
    hb.isFilteredIndepPreBrownian_natural wm
  refine ⟨inferInstance, ?_, ?_⟩
  · rintro (p|p)
    · have mp : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
      exact ⟨fun I => ((ho.coord p).hasLaw I).comp mp.hasLaw⟩
    · have mp : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
      exact ⟨fun I => ((ho.coord p).hasLaw I).comp mp.hasLaw⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (mw j).aemeasurable)]
  let ν (j : Index k) := (μ.prod μ).map (fun w => fun t => W j t w)
  have inst (j : Index k) : IsProbabilityMeasure (ν j) :=
    (Measure.isProbabilityMeasure_map_iff (mw j).aemeasurable).mpr inferInstance
  let F (w : Driver k) (p : Cell k) := Z p w
  have mf : Measurable F := Measurable.of_eval mz
  have he : μ.map F = Measure.pi (fun p => μ.map (Z p)) :=
    ho.iIndepFun.map_fun_eq_pi_map (fun p => (mz p).aemeasurable)
  have hl (p) : ν (.inl p) = μ.map (Z p) := by
    change (μ.prod μ).map (Z p ∘ Prod.fst) = _
    rw [← Measure.map_map (mz p) measurable_fst, measurePreserving_fst.map_eq]
  have hr (p) : ν (.inr p) = μ.map (Z p) := by
    change (μ.prod μ).map (Z p ∘ Prod.snd) = _
    rw [← Measure.map_map (mz p) measurable_snd, measurePreserving_snd.map_eq]
  have hp := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Index k => Trace) ν
  have eq := hp.map_eq
  simp_rw [hl,hr] at eq
  rw [← he, Measure.map_prod_map _ _ mf mf, Measure.map_map hp.measurable (mf.prodMap mf)] at eq
  convert eq using 2
  funext w j
  cases j <;> rfl

def shifted (j : Index k) (t : ℝ≥0) (w : Pair k) := W j (u+t) w - W j u w

def progressive (k : ℕ) := (progress k).comp (monotone_id.const_add u)

lemma shifted_noise [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    IsFilteredIndepPreBrownian (progressive u k) (shifted u) (μ.prod μ) := by
  have H := pair_noise ha
  refine ⟨inferInstance, fun j => (H.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal.shift u,
    fun j => ((H.coord_isFilteredPreBrownianReal j).shift u).adapted, ?_⟩
  intro s t hst
  simp only [shifted, sub_sub_sub_cancel_right]
  rw [progressive, Filtration.comp_apply]
  exact H.2.2.2 (add_le_add_right hst u)

lemma shifted_cont (j : Index k) (w : Pair k) : Continuous (shifted u j · w) := by
  cases j <;> unfold shifted W driverVector standardDriver <;> fun_prop

open scoped ProbabilityTheory

def diffBM (p : Cell k) (t : ℝ≥0) (w : Pair k) :=
  (Real.sqrt 2)⁻¹ * (shifted u (.inl p) t w - shifted u (.inr p) t w)

lemma diff_law [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) (p : Cell k) :
    IsPreBrownianReal (diffBM u p) (μ.prod μ) := by
  let A := shifted u (.inl p)
  let B := shifted u (.inr p)
  have hA : IsPreBrownianReal A (μ.prod μ) := (shifted_noise u ha).2.1 _
  have hB : IsPreBrownianReal B (μ.prod μ) := (shifted_noise u ha).2.1 _
  let G (w : Driver k) (t : ℝ≥0) := driverVector k (u+t) w p - driverVector k u w p
  have mg : Measurable G := Measurable.of_eval fun t =>
    ((measurable_pi_apply p).comp (driverVector_measurable k (u+t)).measurable).sub
      ((measurable_pi_apply p).comp (driverVector_measurable k u).measurable)
  have hind : IndepFun (fun w t => A t w) (fun w t => B t w) (μ.prod μ) :=
    indepFun_prod mg mg
  have hg : IsGaussianProcess (diffBM u p) (μ.prod μ) := by
    constructor
    intro I
    have hi := hind.comp (φ := fun f (j : I) => f j) (ψ := fun f (j : I) => f j)
      (by fun_prop) (by fun_prop)
    exact (iIndepFun.hasGaussianLaw_fun_sub (hA.isGaussianProcess.hasGaussianLaw I)
      (hB.isGaussianProcess.hasGaussianLaw I) hi).fun_smul (Real.sqrt 2)⁻¹
  apply hg.isPreBrownianReal_of_covariance
  · intro t
    change ∫ w, (Real.sqrt 2)⁻¹ * (A t w - B t w) ∂μ.prod μ = _
    rw [integral_const_mul, integral_sub (hA.integrable_eval t) (hB.integrable_eval t),
      hA.integral_eval, hB.integral_eval, sub_zero, mul_zero]
  intro s t hst
  have ma (r) := (hA.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have mb (r) := (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hi (s t) : IndepFun (A s) (B t) (μ.prod μ) :=
    hind.comp (measurable_pi_apply s) (measurable_pi_apply t)
  unfold diffBM
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sub_fun_sub (ma s) (mb s) (ma t) (mb t),
    (hi s t).covariance_eq_zero (ma s) (mb t), (hi t s).symm.covariance_eq_zero (mb s) (ma t),
    hA.covariance_eval, hB.covariance_eval, min_eq_left hst]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma diff_qv [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) (T : ℝ≥0) :
    TendstoInMeasure (μ.prod μ)
      (fun n w => ∑ j, quadraticSum (diffBM u (i,j)) (uniformNNRealGrid T n) w)
      atTop (fun _ => (k:ℝ) * T) := by
  have hq := isGridPartition_uniformNNRealGrid T
  have hlim (p : Cell k) := (diff_law u ha p).tendstoInMeasure_quadraticSum
    (grid := uniformNNRealGrid T) (fun n => (hq n).monotone)
    (fun n => (hq n).zero_eq) (fun n => (hq n).last_eq)
    (δ := fun n => (partitionMesh (uniformNNRealGrid T n) : ℝ))
    (fun n j => coe_sub_coe_le_partitionMesh (hq n).monotone j)
    (NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_partitionMesh_uniformNNRealGrid T))
  simpa using tendstoInMeasure_finset_sum_real Finset.univ (fun j _ => hlim (i,j))

private lemma energy_step (x y a l : E k) (hy : y ∈ V k)
    (he : y - x = «Π» k a + «Π» k l) :
    ‖y‖^2 - ‖x‖^2 ≤ 2 * ⟪x,a⟫ + ‖a‖^2 + 2 * ⟪y,l⟫ := by
  have hi := congrArg (fun z => ⟪y,z⟫) he
  simp only [inner_sub_right, inner_add_right, ← proj_symmetric,
    show «Π» k y = y from Submodule.starProjection_eq_self_iff.mpr hy,
    real_inner_self_eq_norm_sq] at hi
  have h := sq_nonneg ‖y - (x+a)‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right] at h
  linarith

variable (S : NormalMap k k) (x : V k)

def delta (t : ℝ≥0) (w : Pair k) : E k :=
  (S.X (x,w.1) (u+t)).val - (path i u h S x w t).val

lemma delta_cont (w : Pair k) : Continuous (delta i u h S x · w) := by
  unfold delta
  fun_prop

lemma delta_zero (hx : x ∈ relativeBody k k) (w : Pair k) : delta i u h S x 0 w = 0 := by
  rw [delta, path_eq i u h S hx, add_zero,
    (S.normal (_,_) ((S.normal (x,w.1) hx).inside u)).initial]
  simp

def freeze (t : ℝ≥0) (w : Pair k) : Pair k := (freezeDriver t w.1, freezeDriver t w.2)

lemma freeze_meas (t : ℝ≥0) : Measurable[progress k t] (freeze (k := k) t) := by
  let : MeasurableSpace (Pair k) := progress k t
  have m (s : ℝ≥0) (j : Index k) : Measurable[progress k t] (fun w => W j (min s t) w) := by
    have a : StronglyAdapted (progress k) (fun r (w : Pair k) j => W j r w) :=
      Filtration.stronglyAdapted_natural wm
    exact (measurable_pi_apply j).comp (((a _).mono ((progress k).mono (min_le_right s t))).measurable)
  have aux (f : Pair k → Driver k) (j : Cell k → Index k)
      (he : ∀ w s p, f w s p = Real.sqrt 2 * W (j p) (min s t) w) : Measurable f := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    have mp (p : Cell k) : Measurable (fun w => f w s p) := by
      simp_rw [he]
      exact measurable_const.mul (m s (j p))
    exact (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ)).measurable.comp (Measurable.of_eval mp)
  exact (aux (fun w => freezeDriver t w.1) Sum.inl (by
    intro w s p; simp [freezeDriver,W,driverVector,standardDriver])).prodMk
    (aux (fun w => freezeDriver t w.2) Sum.inr (by
      intro w s p; simp [freezeDriver,W,driverVector,standardDriver]))

lemma delta_meas (hx : x ∈ relativeBody k k) (t : ℝ≥0) : Measurable (delta i u h S x t) := by
  have mr : Measurable (replaced i u h) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ)).measurable.comp (Measurable.of_eval fun p =>
      ((measurable_pi_apply s).comp (((measurable_pi_apply p).comp
        ((rest_meas i u h).comp measurable_fst)).snd)).add
      ((measurable_pi_apply s).comp ((measurable_pi_apply p).comp
        ((row_meas i u h).comp measurable_snd))))
  have me (s) := (show Continuous (fun b : Path k => b s) by fun_prop).measurable
  have my : Measurable (fun w : Pair k => S.X (x,w.1)) := S.measurable.comp ((measurable_const (a := x)).prodMk (measurable_fst (β := Driver k)))
  have mz := S.measurable.comp (((me u).comp my).prodMk mr)
  unfold delta
  simp_rw [path_eq i u h S hx]
  exact (measurable_subtype_coe.comp ((me (u+t)).comp my)).sub
    (measurable_subtype_coe.comp ((me t).comp mz))

lemma delta_adapted (hx : x ∈ relativeBody k k) :
    StronglyAdapted (progressive u k) (delta i u h S x) := by
  intro t
  have eq : delta i u h S x t = delta i u h S x t ∘ freeze (u+t) := by
    funext w
    have hy (s : ℝ≥0) (hs : s ≤ u+t) :
        S.X (x,w.1) s = S.X (x,(freeze (u+t) w).1) s :=
      (S.causal x hx _ _ s fun r hr => by simp [freeze, freezeDriver, min_eq_left (hr.2.trans hs)]).1
    simp only [Function.comp_apply, delta, path_eq i u h S hx]
    rw [← hy _ le_rfl, ← hy u le_self_add]
    have er : EqOn (replaced i u h w) (replaced i u h (freeze (u+t) w)) (Icc 0 t) := by
      intro r hr
      have hl : u + min r h ≤ u+t := add_le_add_right ((min_le_left _ _).trans hr.2) _
      ext p
      by_cases e : p.1 = i <;> simp [replaced,rest,row,visible,target,cells,window,freeze,
        freezeDriver,e,min_eq_left hl]
    rw [(S.causal _ ((S.normal (x,w.1) hx).inside u) _ _ t er).1]
  change StronglyMeasurable[progressive u k t] _
  rw [progressive, Filtration.comp_apply, eq]
  exact ((delta_meas i u h S x hx t).comp (freeze_meas (u+t))).stronglyMeasurable

def coeff (i : Fin k) (j : Index k) (z : E k) : ℝ :=
  match j with
  | .inl p => if p.1 = i then 2 * Real.sqrt 2 * z p else 0
  | .inr p => if p.1 = i then -(2 * Real.sqrt 2 * z p) else 0

lemma coeff_cont (j : Index k) : Continuous (coeff i j) := by
  rcases j with p|p <;> by_cases he : p.1 = i <;> unfold coeff <;> simp [he] <;> fun_prop

lemma coeff_sq (z : E k) : ∑ j, coeff i j z ^ 2 ≤ 16 * ‖z‖ ^ 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases he : p.1 = i
  · simp [coeff, he, Real.norm_eq_abs, mul_pow, Real.sq_sqrt, sq_abs]
    ring_nf
    exact le_rfl
  · simp [coeff, he]; positivity

def H (j : Index k) (t : ℝ≥0) (w : Pair k) := coeff i j (delta i u h S x t w)

lemma H_cont (j : Index k) (w : Pair k) : Continuous (H i u h S x j · w) :=
  (coeff_cont i j).comp (delta_cont i u h S x w)

lemma H_adapted (hx : x ∈ relativeBody k k) (j : Index k) :
    StronglyAdapted (progressive u k) (H i u h S x j) :=
  fun t => (coeff_cont i j).comp_stronglyMeasurable (delta_adapted i u h S x hx t)

lemma H_local (hx : x ∈ relativeBody k k) (j : Index k) :
    LocallyBrownianIntegrable (progressive u k) (μ.prod μ) (H i u h S x j) := by
  have hone : LocallyBrownianIntegrable (progressive u k) (μ.prod μ) (fun _ _ => (1 : ℝ)) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have he : leftLimProcess (H i u h S x j) = H i u h S x j := by
    ext t w
    exact (H_cont i u h S x j w).continuousWithinAt.leftLim_eq
  simpa only [he, mul_one] using locallyBrownianIntegrable_leftLimProcess_mul
    (H_adapted i u h S x hx j) (fun w => (H_cont i u h S x j w).isCadlag) hone

def gains (T : ℝ≥0) (n : ℕ) (w : Pair k) :=
  ∑ j, leftItoSum (H i u h S x j · w) (shifted u j · w) (uniformNNRealGrid T n)

set_option maxHeartbeats 800000 in
lemma gains_limit (hx : x ∈ relativeBody k k) [IsProbabilityMeasure μ]
    (ha : RawBM μ (fun t w => w t)) (T : ℝ≥0) :
    TendstoInMeasure (μ.prod μ) (gains i u h S x T) atTop
      (multiLocalItoIntegral (shifted_noise u ha) (H i u h S x) T) := by
  have hone : LocallyBrownianIntegrable (progressive u k) (μ.prod μ) (fun _ _ => (1 : ℝ)) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have lim (j : Index k) : TendstoInMeasure (μ.prod μ)
      (fun n w => leftItoSum (H i u h S x j · w) (shifted u j · w) (uniformNNRealGrid T n))
      atTop (((shifted_noise u ha).coord_isFilteredPreBrownianReal j).localItoIntegral
        (H i u h S x j) T) := by
    have hj := (shifted_noise u ha).coord_isFilteredPreBrownianReal j
    have hc : ∀ᵐ w ∂μ.prod μ, Continuous (shifted u j · w) := .of_forall (shifted_cont u j)
    have ht := hj.tendstoInMeasure_leftItoSum_localItoIntegral_of_isCadlag hc
      (H_adapted i u h S x hx j) (fun w => (H_cont i u h S x j w).isCadlag) hone
      (isGridPartition_uniformNNRealGrid T)
      (NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_partitionMesh_uniformNNRealGrid T))
    have he : leftLimProcess (H i u h S x j) = H i u h S x j := by
      ext t w
      exact (H_cont i u h S x j w).continuousWithinAt.leftLim_eq
    simp only [he, mul_one] at ht
    refine ht.congr (fun n => ?_) .rfl
    filter_upwards [hj.localItoIntegral_one_indist hc] with w hw
    have eq (t : ℝ≥0) : hj.localItoIntegral (fun _ _ => 1) t w = shifted u j t w := hw t
    simp only [eq]
  rw [multiLocalItoIntegral_def]
  exact tendstoInMeasure_finset_sum_real Finset.univ fun j _ => lim j

def gap (w : Pair k) (t : ℝ≥0) := increments w.1 u t - replaced i u h w t

lemma gap_cell (w : Pair k) {t : ℝ≥0} (ht : t ≤ h) (p : Cell k) :
    gap i u h w t p = if p.1 = i then
      Real.sqrt 2 * (shifted u (.inl p) t w - shifted u (.inr p) t w) else 0 := by
  rw [gap, PiLp.sub_apply, replaced_apply i u h w p ht]
  by_cases e : p.1 = i
  · simp only [e, ↓reduceIte, increments, ContinuousMap.coe_mk, PiLp.sub_apply,
      shifted, W, driverVector, standardDriver]
    field_simp
  · simp [e,increments]

lemma gap_sq (w : Pair k) {s t : ℝ≥0} (hs : s ≤ h) (ht : t ≤ h) :
    ‖gap i u h w t - gap i u h w s‖ ^ 2 =
      4 * ∑ j, (diffBM u (i,j) t w - diffBM u (i,j) s w)^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [PiLp.sub_apply, gap_cell i u h w ht, gap_cell i u h w hs,
      ↓reduceIte, Real.norm_eq_abs, sq_abs, diffBM]
    rw [← mul_sub, ← mul_sub, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  · intro r _ hr
    simp [gap_cell i u h w ht, gap_cell i u h w hs, hr]
  · simp

lemma gap_inner (w : Pair k) {s t : ℝ≥0} (hs : s ≤ h) (ht : t ≤ h) :
    2 * ⟪delta i u h S x s w, gap i u h w t - gap i u h w s⟫ =
      ∑ j, H i u h S x j s w * (shifted u j t w - shifted u j s w) := by
  rw [PiLp.inner_apply, Finset.mul_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases e : p.1 = i <;>
    simp [H,coeff,gap_cell i u h w ht,gap_cell i u h w hs,e]
  ring

/-- Discrete energy comparison at right endpoints for the pushes and left
endpoints for the stochastic integral. The discarded square absorbs the projection. -/
theorem grid_bound (hx : x ∈ relativeBody k k) (w : Pair k) {T : ℝ≥0} (ht : T ≤ h)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖delta i u h S x T w‖^2 ≤ gains i u h S x T n w +
      4 * (∑ j, quadraticSum (diffBM u (i,j)) (uniformNNRealGrid T n) w) + 2 * ε := by
  let X := tailPath (S.X (x,w.1)) u
  let Y := path i u h S x w
  let L := fun t : ℝ≥0 => S.L (x,w.1) (u+t : ℝ≥0)
  let M := fun t : ℝ≥0 => S.L (S.X (x,w.1) u,replaced i u h w) t
  have hX : Regulates k (increments w.1 u) X L := (S.regulates hx w.1).shift u
  have hY : Regulates k (replaced i u h w) Y M := by
    unfold Y
    rw [path_eq i u h S hx]
    exact S.regulates ((S.normal (x,w.1) hx).inside u) _
  let D := fun t => delta i u h S x t w
  let F := fun t => L t - M t
  have step (s t : ℝ≥0) (hs : s ≤ h) (ht' : t ≤ h) :
      ‖D t‖^2 - ‖D s‖^2 ≤
        (∑ j, H i u h S x j s w * (shifted u j t w - shifted u j s w)) +
        4 * (∑ j, (diffBM u (i,j) t w - diffBM u (i,j) s w)^2) +
        2 * ⟪D t, F t - F s⟫ := by
    rw [← gap_inner i u h S x w hs ht', ← gap_sq i u h w hs ht']
    apply energy_step _ _ _ _ ((V k).sub_mem (X t).property (Y t).property)
    change ((X t).val - (Y t).val) - ((X s).val - (Y s).val) = _
    rw [sub_sub_sub_comm, hX.inc, hY.inc]
    simp only [gap,F,map_sub]
    abel
  filter_upwards [reflection_sign hX hY T he] with n hn
  let τ := uniformNNRealGrid T n
  have hτ := isGridPartition_uniformNNRealGrid T n
  have hg : ∑ j : Fin (2^n), (∑ p, H i u h S x p (τ j.castSucc) w *
      (shifted u p (τ j.succ) w - shifted u p (τ j.castSucc) w)) = gains i u h S x T n w := by
    rw [Finset.sum_comm]
    simp only [gains,leftItoSum_def,τ]
  have hq : (∑ j : Fin (2^n), ∑ p, (diffBM u (i,p) (τ j.succ) w -
      diffBM u (i,p) (τ j.castSucc) w)^2) =
      ∑ p, quadraticSum (diffBM u (i,p)) τ w := by
    rw [Finset.sum_comm]
    simp only [quadraticSum_def]
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2^n)))) fun j _ =>
    step (τ j.castSucc) (τ j.succ) ((hτ.mem_Icc _).2.trans ht) ((hτ.mem_Icc _).2.trans ht)
  have hs : (∑ j : Fin (2^n), (‖D (τ j.succ)‖^2 - ‖D (τ j.castSucc)‖^2)) = ‖D T‖^2 := by
    rw [Fin.sum_univ_succ_sub_castSucc (fun j => ‖D (τ j)‖^2)]
    simp [τ,D,delta_zero i u h S x hx]
  rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib, hg, ← Finset.mul_sum,
    hq, ← Finset.mul_sum] at hb
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn (by norm_num)) _)

theorem energy_at (hx : x ∈ relativeBody k k) [IsProbabilityMeasure μ]
    (ha : RawBM μ (fun t w => w t)) {T : ℝ≥0} (ht : T ≤ h) :
    ∀ᵐ w ∂μ.prod μ, ‖delta i u h S x T w‖^2 ≤
      4 * (k:ℝ) * T + multiLocalItoIntegral (shifted_noise u ha) (H i u h S x) T w := by
  obtain ⟨a,ha',hA⟩ := (gains_limit i u h S x hx ha T).exists_seq_tendsto_ae
  obtain ⟨b,hb,hB⟩ := ((diff_qv i u ha T).comp ha'.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hA,hB] with w h1 h2
  by_contra! hbad
  let ε := (‖delta i u h S x T w‖^2 -
    (4 * (k:ℝ) * T + multiLocalItoIntegral (shifted_noise u ha) (H i u h S x) T w)) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  have hlim := ((h1.comp hb.tendsto_atTop).add (h2.const_mul 4)).add_const (2 * ε)
  have hl := ge_of_tendsto hlim
    ((ha'.tendsto_atTop.comp hb.tendsto_atTop).eventually (grid_bound i u h S x hx w ht he))
  dsimp only [ε] at hl
  linarith

theorem copy_tail (hx : x ∈ relativeBody k k) [IsProbabilityMeasure μ]
    (ha : RawBM μ (fun t w => w t)) {b : ℝ} (hh : 0 < h) (hb : 4 * (k : ℝ) * h < b) :
    μ.prod μ {w | ∃ t ≤ h, b < ‖delta i u h S x t w‖^2} ≤
      ENNReal.ofReal (Real.exp (-(b - 4 * (k : ℝ) * h)^2 / (32 * h * b))) := by
  let U := fun t w => ‖delta i u h S x t w‖^2
  have hm : Adapted (progressive u k) U := fun t =>
    ((show Continuous (fun z : E k => ‖z‖^2) by fun_prop).comp_stronglyMeasurable
      (delta_adapted i u h S x hx t)).measurable
  have hc (w : Pair k) : Continuous (U · w) := (delta_cont i u h S x w).norm.pow 2
  have hw (j : Index k) : ∀ᵐ w ∂μ.prod μ, Continuous (shifted u j · w) :=
    .of_forall (shifted_cont u j)
  have hi := H_local (μ := μ) i u h S x hx
  refine energy_tail h (shifted_noise u ha) hw hi (H_cont i u h S x) U hm hc
    (fun w => by simp [U,delta_zero i u h S x hx]) hh hb ?_ (fun w t _ => coeff_sq i _)
  let R := fun t w => 4 * (k:ℝ) * (t:ℝ≥0) + multiLocalItoIntegral (shifted_noise u ha)
    (H i u h S x) t w
  let F := fun t w => U (min t h) w
  let G := fun t w => min (F t w) (R (min t h) w)
  have hf : ∀ᵐ w ∂μ.prod μ, Continuous (F · w) :=
    .of_forall fun w => (hc w).comp (continuous_id.min continuous_const)
  have hg : ∀ᵐ w ∂μ.prod μ, Continuous (G · w) := by
    filter_upwards [hf,(shifted_noise u ha).ae_continuous_multiLocalItoIntegral hw hi] with w h1 h2
    have hr : Continuous (R · w) := (continuous_const.mul NNReal.continuous_coe).add h2
    exact h1.min (hr.comp (continuous_id.min continuous_const))
  have he := (indist_iff_forall_ae_eq hf hg).mpr fun t =>
    (energy_at i u h S x hx ha (min_le_right t h)).mono fun _ hv => (min_eq_left hv).symm
  filter_upwards [he] with w hw' t ht
  have e := hw' t
  simp only [F,G,min_eq_left ht] at e
  exact min_eq_left_iff.mp e.symm

/-- The common driver and one independent replacement sample per requested copy.
Only the selected row of each replacement is used. -/
abbrev Samples (k : ℕ) (J : Type*) := Driver k × (J → Driver k)

def sampleLaw (μ : Measure (Driver k)) (J : Type*) [Fintype J] : Measure (Samples k J) :=
  μ.prod (Measure.pi fun _ : J => μ)

def select {J : Type*} (j : J) (w : Samples k J) : Pair k := (w.1,w.2 j)

lemma select_preserving [IsProbabilityMeasure μ] {J : Type*} [Fintype J] (j : J) :
    MeasurePreserving (select (k := k) j) (sampleLaw μ J) (μ.prod μ) := by
  have hp := measurePreserving_eval (fun _ : J => μ) j
  refine ⟨measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd), ?_⟩
  change (μ.prod (Measure.pi fun _ : J => μ)).map (Prod.map id (Function.eval j)) = _
  rw [← Measure.map_prod_map _ _ measurable_id hp.measurable, hp.map_eq, Measure.map_id]

/-- Simultaneous squared-distance estimate of local.tex, Lemma copy. Each index
chooses a row and a window start, with arbitrary overlap between windows. -/
theorem allCopiesClose {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (A : (n : ℕ) → Start n → NormalMap n n) (y : (n : ℕ) → Start n → V n)
    (r : (n : ℕ) → J n → Fin n) (a : (n : ℕ) → J n → ℝ≥0)
    (hh : 0 < h) {C : ℝ} (hc : 0 ≤ C)
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ C * (n : ℝ)^2)
    (init : ∀ᶠ n in atTop, ∀ z, y n z ∈ relativeBody n n)
    (noise : ∀ᶠ n in atTop, ∀ z, RawBM (P n z) (fun t w => w t)) :
    HighProb (fun n z => sampleLaw (P n z) (J n))
      (fun n z => {w | ∀ j, ∀ t ≤ h,
        ‖delta (r n j) (a n j) h (A n z) (y n z) t (select j w)‖^2 ≤ threshold n}) := by
  refine simultaneous h _ (fun n z j t w =>
    ‖delta (r n j) (a n j) h (A n z) (y n z) t (select j w)‖^2) hh hc card ?_
  filter_upwards [init,noise] with n hn ha z j hb
  exact ((select_preserving (μ := P n z) j).measure_preimage_le _).trans
    (copy_tail (r n j) (a n j) h (A n z) (y n z) (hn z) (ha z) hh hb)

section Family
variable {J : Type*} [Fintype J] (j : J)

instance sampleLaw_prob [IsProbabilityMeasure μ] : IsProbabilityMeasure (sampleLaw μ J) := by
  unfold sampleLaw
  infer_instance

/-- Completed information for just one index on the common sample space. -/
@[instance_reducible] def familyInfo (μ : Measure (Driver k)) (j : J) : MeasurableSpace (Samples k J) :=
  eventuallyMeasurableSpace (MeasurableSpace.comap (reveal i u h ∘ select j) inferInstance)
    (ae (sampleLaw μ J))

theorem family_path_meas [IsProbabilityMeasure μ] :
    Measurable[familyInfo i u h μ j] (path i u h S x ∘ select j) := by
  have mp : @Measurable _ _ (familyInfo i u h μ j) (info i u h μ) (select j) := by
    rintro s ⟨t, ⟨v,hv,rfl⟩,he⟩
    exact ⟨_, ⟨v,hv,rfl⟩, (select_preserving j).quasiMeasurePreserving.preimage_ae_eq he⟩
  exact (path_meas i u h μ S x).comp mp

theorem family_row_indep [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    Indep (MeasurableSpace.comap (fun w : Samples k J => row i u h w.1) inferInstance)
      (familyInfo i u h μ j) (sampleLaw μ J) := by
  let R := fun w : Pair k => row i u h w.1
  have mr : Measurable R := (row_meas i u h).comp measurable_fst
  have mv : Measurable (reveal i u h) :=
    ((rest_meas i u h).comp measurable_fst).prodMk ((row_meas i u h).comp measurable_snd)
  have mp := select_preserving (μ := μ) j
  rw [Indep_iff]
  rintro _ b ⟨s,hs,rfl⟩ ⟨c,⟨t,ht,rfl⟩,he⟩
  have eq := (Indep_iff _ _ _).mp (row_indep_info i u h ha)
    (R ⁻¹' s) (reveal i u h ⁻¹' t) ⟨s,hs,rfl⟩ ⟨_,⟨t,ht,rfl⟩,.rfl⟩
  let a := select j ⁻¹' (R ⁻¹' s)
  change sampleLaw μ J (a ∩ b) = sampleLaw μ J a * sampleLaw μ J b
  rw [measure_congr (Filter.EventuallyEqSet.inter (show a =ᵐ[sampleLaw μ J] a from .rfl) he),
    measure_congr he]
  change sampleLaw μ J (select j ⁻¹' (R ⁻¹' s ∩ reveal i u h ⁻¹' t)) =
    sampleLaw μ J (select j ⁻¹' (R ⁻¹' s)) * sampleLaw μ J (select j ⁻¹' (reveal i u h ⁻¹' t))
  rwa [mp.measure_preimage ((mr hs).inter (mv ht)).nullMeasurableSet,
    mp.measure_preimage (mr hs).nullMeasurableSet, mp.measure_preimage (mv ht).nullMeasurableSet]

end Family
end BirkhoffMix.Copy
