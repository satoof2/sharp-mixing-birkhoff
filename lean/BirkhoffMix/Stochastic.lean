module
public import BirkhoffMix.Noise
public import PaperLib.Probability.Martingale.ContinuousLpDoob
public import PaperLib.Probability.Martingale.SupermartingaleMaximal
public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Novikov
public import PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagRiemannIto
public import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import TauCeti.Probability.Martingale.ContinuousStopping
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Process.QuadraticVariation
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.QuadraticVariation

public section
noncomputable section

namespace BirkhoffMix

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability TauCeti.Finance TopologicalSpace
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Ville's inequality in terms of a crossing at some time in the closed interval. -/
theorem measure_exists_lt_of_supermartingale [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Supermartingale Z ℱ P) (hn : ∀ t, 0 ≤ᵐ[P] Z t)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ t ≤ T, a < Z t ω} ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂P) / a) := by
  let S := {ω | a < ⨆ t : Icc (0 : ℝ≥0) T, Z t ω}
  have hS : {ω | ∃ t ≤ T, a < Z t ω} ≤ᵐ[P] S := by
    filter_upwards [hc] with ω hω h
    obtain ⟨t, ht, hcross⟩ := h
    have hb : BddAbove (range fun u : Icc (0 : ℝ≥0) T ↦ Z u ω) := by
      rw [← image_eq_range (fun t : ℝ≥0 ↦ Z t ω) (Icc 0 T)]
      exact (isCompact_Icc.image hω).bddAbove
    exact hcross.trans_le (le_ciSup hb ⟨t, zero_le, ht⟩)
  have hbound := ENNReal.ofReal_le_ofReal (hZ.measureReal_iSup_gt_le hn hc T ha)
  change ENNReal.ofReal (P.real S) ≤ _ at hbound
  rw [ofReal_measureReal] at hbound
  exact (measure_mono_ae hS).trans hbound

private theorem measure_exists_le_of_supermartingale [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Supermartingale Z ℱ P) (hn : ∀ t, 0 ≤ᵐ[P] Z t)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ t ≤ T, a ≤ Z t ω} ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂P) / a) := by
  let S := {ω | a ≤ processRunningMax Z T ω}
  have hS : {ω | ∃ t ≤ T, a ≤ Z t ω} ≤ᵐ[P] S := by
    filter_upwards [hc] with ω hω h
    obtain ⟨t, ht, hcross⟩ := h
    have hb : BddAbove (range fun u : Icc (0 : ℝ≥0) T ↦ Z u ω) := by
      rw [← image_eq_range (fun t : ℝ≥0 ↦ Z t ω) (Icc 0 T)]
      exact (isCompact_Icc.image hω).bddAbove
    change a ≤ processRunningMax Z T ω
    rw [processRunningMax_eq_iSup_Icc]
    exact hcross.trans (le_ciSup hb ⟨t, zero_le, ht⟩)
  have hbound := ENNReal.ofReal_le_ofReal (hZ.measureReal_processRunningMax_ge_le hn hc T ha)
  change ENNReal.ofReal (P.real S) ≤ _ at hbound
  rw [ofReal_measureReal] at hbound
  exact (measure_mono_ae hS).trans hbound

private theorem measure_exists_lt_of_supermartingale_unbounded [IsFiniteMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : Supermartingale Z ℱ P) (hn : ∀ t, 0 ≤ᵐ[P] Z t)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ t, a < Z t ω} ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂P) / a) := by
  let S (n : ℕ) := {ω | ∃ t ≤ (n : ℝ≥0), a < Z t ω}
  have hmono : Monotone S := by
    intro n m hnm ω hω
    obtain ⟨t, ht, hz⟩ := hω
    exact ⟨t, ht.trans (by exact_mod_cast hnm), hz⟩
  have heq : {ω | ∃ t, a < Z t ω} = ⋃ n, S n := by
    ext ω
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.mpr ⟨n, t, hn, ht⟩
    · intro h
      obtain ⟨n, t, _, ht⟩ := mem_iUnion.mp h
      exact ⟨t, ht⟩
  rw [heq]
  exact le_of_tendsto (tendsto_measure_iUnion_atTop hmono)
    (.of_forall fun n ↦ measure_exists_lt_of_supermartingale hZ hn hc n ha)

private theorem gaussian_zero_of_zero_rate {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hm : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hv : ∀ t, cov[X t, X t; P] = 0) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = 0 := by
  have := hX.isProbabilityMeasure
  have ha (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω = 0 := by
    have hvar : Var[X t; P] = 0 := (covariance_self (hX.aemeasurable t)).symm.trans (hv t)
    simpa only [hm] using ae_eq_integral_of_variance_eq_zero
      (hX.hasGaussianLaw_eval t).memLp_two hvar
  obtain ⟨D, hD, hdense⟩ := exists_countable_dense (α := ℝ≥0)
  have hcount : Countable D := hD.to_subtype
  filter_upwards [hc, ae_all_iff.mpr (fun t : D ↦ ha t)] with ω hcont hzero t
  have hclosed : IsClosed {u | X u ω = 0} := isClosed_eq hcont continuous_const
  exact (closure_minimal (fun u hu ↦ hzero ⟨u, hu⟩) hclosed) (hdense t)

private theorem exists_measurable_continuous_version {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, AEMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, StronglyMeasurable (Y t)) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  obtain ⟨D, hD, hdense⟩ := exists_countable_dense (α := ℝ≥0)
  have : Countable D := hD.to_subtype
  have hap (t : ℝ≥0) := mem_closure_iff_seq_limit.mp (hdense t)
  choose q hq hlim using hap
  let f (t : ℝ≥0) := (hm t).mk (X t)
  refine ⟨fun t ω ↦ limUnder atTop (fun n ↦ f (q t n) ω), fun t ↦ ?_, ?_⟩
  · exact StronglyMeasurable.limUnder fun n ↦ (hm (q t n)).measurable_mk.stronglyMeasurable
  · have hD_eq : ∀ᵐ ω ∂P, ∀ t : D, X t ω = f t ω :=
      ae_all_iff.mpr fun t ↦ (hm t).ae_eq_mk
    filter_upwards [hc, hD_eq] with ω hω heq t
    have he (n : ℕ) : f (q t n) ω = X (q t n) ω := (heq ⟨q t n, hq t n⟩).symm
    simp_rw [he]
    exact ((hω.continuousAt (x := t)).tendsto.comp (hlim t)).limUnder_eq

/-- The unbounded-time Gaussian maximal input used by the projected and residual
Brownian estimates. The drift uses variance rate `2 * r`, including `r = 0`. -/
theorem gaussianMaximalInput (P : Measure Ω) : GaussianMaximalInput P := by
  intro X r hr hX hm hv hc u θ hθ z
  have := hX.isProbabilityMeasure
  rcases eq_or_lt_of_le hr with hr₀ | hrpos
  · subst r
    have hzero := gaussian_zero_of_zero_rate hX hm (fun t ↦ by simpa only [mul_zero] using hv t t) hc
    by_cases hz : z < 0
    · have he : 1 ≤ Real.exp (-θ * z) :=
        Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hθ.le) hz.le)
      exact (prob_le_one (μ := P)).trans (by simpa using ENNReal.ofReal_le_ofReal he)
    · have hnull : P {ω | ∃ v : ℝ≥0, z + θ * 0 * (v : ℝ) < X (u + v) ω - X u ω} = 0 := by
        have he : ∀ᵐ ω ∂P, ¬ ∃ v : ℝ≥0, z + θ * 0 * (v : ℝ) < X (u + v) ω - X u ω := by
          filter_upwards [hzero] with ω hω
          simp [hω, hz]
        simpa only [not_not] using ae_iff.mp he
      rw [hnull]
      exact zero_le
  · let c := Real.sqrt (2 * r)
    have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
    have hcsq : c ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
    let W (t : ℝ≥0) (ω : Ω) := c⁻¹ * X t ω
    have hW : IsPreBrownianReal W P := by
      apply (hX.smul (fun _ ↦ c⁻¹)).isPreBrownianReal_of_covariance
      · intro t
        simp [integral_const_mul, hm]
      · intro s t hst
        change cov[(fun ω ↦ c⁻¹ * X s ω), (fun ω ↦ c⁻¹ * X t ω); P] = _
        rw [covariance_const_mul_left, covariance_const_mul_right, hv, min_eq_left hst]
        calc
          _ = (s : ℝ) * ((c ^ 2)⁻¹ * (2 * r)) := by rw [← inv_pow]; ring
          _ = s := by rw [← hcsq, inv_mul_cancel₀ (by positivity), mul_one]
    let U (t : ℝ≥0) (ω : Ω) := W (u + t) ω - W u ω
    have hU : IsPreBrownianReal U P := hW.shift u
    have hUc : ∀ᵐ ω ∂P, Continuous (U · ω) := by
      filter_upwards [hc] with ω hω
      exact (continuous_const.mul (hω.comp (continuous_const.add continuous_id))).sub continuous_const
    obtain ⟨V, hVmeas, hVU⟩ := exists_measurable_continuous_version hU.aemeasurable hUc
    have hV : IsPreBrownianReal V P := hU.congr fun t ↦ hVU.mono fun _ hω ↦ (hω t).symm
    have hVc : ∀ᵐ ω ∂P, Continuous (V · ω) := by
      filter_upwards [hUc, hVU] with ω hω heq
      convert hω using 1
      exact funext heq
    let Z := exponentialMartingale (θ * c) V
    have hZ := (hV.isFilteredPreBrownianReal_natural hVmeas).martingale_exponentialMartingale (θ * c)
    have hZn : ∀ t, 0 ≤ᵐ[P] Z t := fun t ↦ .of_forall fun ω ↦ by
      simp only [Pi.zero_apply, Z, exponentialMartingale_def]
      exact Real.exp_nonneg _
    have hZc : ∀ᵐ ω ∂P, Continuous (Z · ω) := by
      filter_upwards [hVc] with ω hω
      simp only [Z, exponentialMartingale_def]
      exact Real.continuous_exp.comp
        ((continuous_const.mul hω).sub ((continuous_const.mul NNReal.continuous_coe).div_const 2))
    have hcross := measure_exists_lt_of_supermartingale_unbounded
      hZ.supermartingale hZn hZc (Real.exp_pos (θ * z))
    rw [show (∫ ω, Z 0 ω ∂P) = 1 from hV.integral_exponentialMartingale (θ * c) 0,
      one_div, ← Real.exp_neg] at hcross
    apply (measure_mono_ae ?_).trans (hcross.trans_eq ?_)
    · filter_upwards [hVU] with ω hω h'
      obtain ⟨v, h⟩ := h'
      refine ⟨v, ?_⟩
      simp only [exponentialMartingale_def, Real.exp_lt_exp]
      rw [hω, show U v ω = c⁻¹ * (X (u + v) ω - X u ω) by simp [U, W, mul_sub]]
      have hcoef : θ * c * c⁻¹ = θ := by rw [mul_assoc, mul_inv_cancel₀ hcpos.ne', mul_one]
      rw [mul_pow, hcsq, ← mul_assoc, hcoef]
      nlinarith only [mul_lt_mul_of_pos_left h hθ]
    · congr 2
      ring

/-- Optional sampling of a martingale at a stopping time bounded by a deterministic
horizon, in the expectation form used for the two-barrier argument. -/
theorem integral_stoppedValue_eq_initial [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hp : IsStronglyProgressive ℱ M)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hT : ∀ ω, τ ω ≤ T) :
    ∫ ω, stoppedValue M τ ω ∂P = ∫ ω, M 0 ω ∂P := by
  calc
    _ = ∫ ω, P[M T | hτ.measurableSpace] ω ∂P := integral_congr_ae
      (hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous hp hc hτ hT)
    _ = ∫ ω, M T ω ∂P := integral_condExp hτ.measurableSpace_le
    _ = _ := by simpa only [setIntegral_univ] using
      (hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm

/-- Optional sampling at an almost surely finite stopping time when its deterministic
truncations have a common bound. This is the form used for bounded two-barrier stops. -/
theorem integral_stoppedValue_eq_initial_of_bounded_truncations [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hp : IsStronglyProgressive ℱ M)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {C : ℝ}
    (hC : ∀ n : ℕ, ∀ᵐ ω ∂P, |stoppedValue M (fun x ↦ min (τ x) (n : ℝ≥0)) ω| ≤ C) :
    ∫ ω, stoppedValue M τ ω ∂P = ∫ ω, M 0 ω ∂P := by
  let σ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (τ ω) (n : ℝ≥0)
  have hσ (n : ℕ) : IsStoppingTime ℱ (σ n) :=
    hτ.min (isStoppingTime_const ℱ (n : ℝ≥0))
  have hσb (n : ℕ) (ω : Ω) : σ n ω ≤ (n : ℝ≥0) := min_le_right _ _
  have hm (n : ℕ) : AEStronglyMeasurable (stoppedValue M (σ n)) P :=
    (integrable_condExp (f := M (n : ℝ≥0)) (m := (hσ n).measurableSpace)).aestronglyMeasurable.congr
      (hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous hp hc
        (hσ n) (hσb n)).symm
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue M (σ n) ω) atTop
      (𝓝 (stoppedValue M τ ω)) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge ((τ ω).untop hω)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hn' : τ ω ≤ (n : ℝ≥0) := by
      rw [← WithTop.coe_untop (τ ω) hω]
      exact WithTop.coe_le_coe.mpr (hN.trans (by exact_mod_cast hn))
    simp only [stoppedValue, σ, min_eq_left hn']
  have hconv := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hm (integrable_const C)
    (fun n ↦ by simpa only [Real.norm_eq_abs, σ] using hC n) hlim
  have heq (n : ℕ) : ∫ ω, stoppedValue M (σ n) ω ∂P = ∫ ω, M 0 ω ∂P :=
    integral_stoppedValue_eq_initial hM hp hc (hσ n) (hσb n)
  simp_rw [heq] at hconv
  exact tendsto_nhds_unique hconv tendsto_const_nhds

section BrownianDriver

variable {k : ℕ} {A : ℝ≥0 → Ω → E k}

/-- Standard-rate coordinates at the same time as the variance-rate-two driver. -/
@[expose] def standardDriver (A : ℝ≥0 → Ω → E k) (i : Cell k) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt 2)⁻¹ * A t ω i

theorem RawBM.standardDriver_isIndepBrownian (hA : RawBM P A) :
    IsIndepBrownian (standardDriver A) P := by
  have hcoord (i : Cell k) : IsBrownianReal (standardDriver A i) P := by
    have h := (hA.standard i).smul (c := 2) (by norm_num)
    convert h using 1
    funext t ω
    have ht : (2 : ℝ≥0) * t / 2 = t := by rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num)]
    rw [ht]
    rfl
  refine ⟨⟨(hA.linear_isGaussianProcess 0).isProbabilityMeasure,
    fun i ↦ (hcoord i).toIsPreBrownianReal, ?_⟩, fun i ↦ (hcoord i).cont⟩
  exact hA.indep.comp (fun _ f t ↦ (Real.sqrt 2)⁻¹ * f t)
    (fun _ ↦ Measurable.of_eval fun t ↦ measurable_const.mul (measurable_pi_apply t))

/-- The natural filtration of the driver. For an enlarged filtration the corresponding
joint-increment independence needs to be supplied separately. -/
theorem RawBM.standardDriver_filtered_natural (hA : RawBM P A)
    (hm : ∀ t, StronglyMeasurable (fun ω i ↦ standardDriver A i t ω)) :
    IsFilteredIndepPreBrownian
      (Filtration.natural (fun t ω i ↦ standardDriver A i t ω) hm) (standardDriver A) P :=
  hA.standardDriver_isIndepBrownian.toIsIndepPreBrownian.isFilteredIndepPreBrownian_natural hm

end BrownianDriver

/-- The continuous Itô integral realizes the gains of any square-integrable
simple predictable holding on a deterministic finite grid. -/
theorem itoIntegral_simple_gains {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) :
    ∀ᵐ ω ∂P, ∀ t, hW.itoIntegral (simpleHolding τ n a) t ω = simpleGains τ n a W t ω :=
  hW.itoIntegral_simpleHolding_indist hc hτ ha ha₂

/-- Adding continuous finite variation to a Brownian coordinate leaves its
quadratic-variation limit unchanged on all deterministic vanishing-mesh grids. -/
theorem brownian_quadraticVariation_add_boundedVariation
    {W D : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {N : ℕ → ℕ} {grid : ∀ n, Fin (N n + 1) → ℝ≥0}
    {a b : ℝ≥0} (hgrid : ∀ n, Monotone (grid n)) (ha : ∀ n, grid n 0 = a)
    (hb : ∀ n, grid n (Fin.last (N n)) = b) {δ : ℕ → ℝ}
    (hmesh : ∀ n (i : Fin (N n)), dist (grid n i.succ) (grid n i.castSucc) ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hm : ∀ n i, AEStronglyMeasurable (D (grid n i)) P)
    (hD : ∀ᵐ ω ∂P, ContinuousOn (D · ω) (Icc a b) ∧ BoundedVariationOn (D · ω) (Icc a b)) :
    TendstoInMeasure P (fun n ↦ quadraticSum (W + D) (grid n)) atTop
      (fun _ ↦ (b : ℝ) - a) :=
  hW.tendstoInMeasure_quadraticSum_add_of_boundedVariationOn hgrid ha hb hmesh hδ hm hD

section Integral

variable {ι : Type*} [Fintype ι] {W : ι → ℝ≥0 → Ω → ℝ}

/-- The integral for a finite driver with variance rate two, represented by
standard Brownian coordinates multiplied by √2 at the same time. -/
@[expose] def rateTwoIto (hW : IsFilteredIndepPreBrownian ℱ W P) (H : ι → ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  indepMultiIto hW (fun i t ω ↦ Real.sqrt 2 * H i t ω)

/-- Jointly continuous martingale version, starting at zero, of the rate-two integral. -/
theorem rateTwoIto_properties (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
    Martingale (rateTwoIto hW H) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (rateTwoIto hW H · ω)) ∧
      rateTwoIto hW H 0 =ᵐ[P] 0 := by
  have hh i := (hH i).const_mul (Real.sqrt 2)
  exact ⟨hW.martingale_indepMultiIto hc hh, hW.ae_continuous_indepMultiIto hc hh,
    hW.indepMultiIto_zero_time_ae_eq hc hh⟩

/-- The predictable quadratic-variation compensation for variance rate two. -/
theorem rateTwoIto_compensated_square (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
    Martingale (fun t ω ↦ rateTwoIto hW H t ω ^ 2 - 2 * multiItoQuadVar H t ω) ℱ P := by
  simpa only [rateTwoIto, multiItoQuadVar_const_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    using hW.martingale_sq_indepMultiIto_sub_quadVar hc (fun i ↦ (hH i).const_mul (Real.sqrt 2))

/-- Itô's isometry for variance rate two. -/
theorem rateTwoIto_isometry (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) :
    ∫ ω, rateTwoIto hW H T ω ^ 2 ∂P = 2 * ∫ ω, multiItoQuadVar H T ω ∂P := by
  simpa only [rateTwoIto, multiItoQuadVar_const_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    integral_const_mul]
    using hW.integral_sq_indepMultiIto hc (fun i ↦ (hH i).const_mul (Real.sqrt 2)) T

/-- The factor four from Doob's inequality times the variance rate two. -/
theorem rateTwoIto_maximal_square (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) :
    ∫ ω, sSup ((fun t ↦ |rateTwoIto hW H t ω|) '' Icc 0 T) ^ 2 ∂P ≤
      8 * ∫ ω, multiItoQuadVar H T ω ∂P := by
  have := hW.isProbabilityMeasure
  obtain ⟨hM, hMc, _⟩ := rateTwoIto_properties hW hc hH
  have hLp : MemLp (rateTwoIto hW H T) 2 P :=
    hW.memLp_indepMultiIto hc (fun i ↦ (hH i).const_mul (Real.sqrt 2)) T
  have h := hM.integral_sq_sSup_Icc_norm_le
    (hMc.mono fun _ hω t _ ↦ hω.continuousWithinAt) hLp
  simpa only [Real.norm_eq_abs, sq_abs, rateTwoIto_isometry hW hc hH T, ← mul_assoc,
    show (4 : ℝ) * 2 = 8 by norm_num] using h

/-- A continuous local Brownian integral with bracket bounded by `C` on `[0,T]`
crosses level `z` with probability at most `exp (-θ z + θ² C / 2)`. -/
theorem localIto_exponential_maximal (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {T : ℝ≥0} {C z θ : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, multiItoQuadVar H t ω ≤ C) (hθ : 0 < θ) :
    P {ω | ∃ t ≤ T, z ≤ multiLocalItoIntegral hW H t ω} ≤
      ENNReal.ofReal (Real.exp (-θ * z + θ ^ 2 * C / 2)) := by
  have := hW.isProbabilityMeasure
  let K (i : ι) (t : ℝ≥0) (ω : Ω) := θ * H i t ω
  have hK i := (hH i).const_mul θ
  let Z := indepStochasticExp hW K
  let a := Real.exp (θ * z - θ ^ 2 * C / 2)
  have hZ := hW.supermartingale_indepStochasticExp hc hK
  have hn : ∀ t, 0 ≤ᵐ[P] Z t := fun t ↦ .of_forall fun ω ↦ indepStochasticExp_nonneg hW K t ω
  have hZc : ∀ᵐ ω ∂P, Continuous (Z · ω) := ae_continuous_indepStochasticExp hW hc hK
  have hZ0 : (∫ ω, Z 0 ω ∂P) = 1 := by
    rw [integral_congr_ae (indepStochasticExp_zero_time_ae_eq hW hc hK)]
    simp
  have hbound := measure_exists_le_of_supermartingale hZ hn hZc T
    (Real.exp_pos (θ * z - θ ^ 2 * C / 2))
  rw [hZ0, one_div] at hbound
  have hscale := hW.multiLocalItoIntegral_const_mul_indist hc θ hH
  apply (measure_mono_ae ?_).trans (hbound.trans_eq ?_)
  · filter_upwards [hC, hscale] with ω hCQ hω hx
    obtain ⟨t, ht, hz⟩ := hx
    refine ⟨t, ht, ?_⟩
    rw [indepStochasticExp_eq_exp_multiLocalItoIntegral, Real.exp_le_exp, hω t]
    have hq : multiItoQuadVar K t ω = θ ^ 2 * multiItoQuadVar H t ω := by
      exact congrFun (congrFun (multiItoQuadVar_const_mul θ H) t) ω
    rw [hq]
    nlinarith only [mul_le_mul_of_nonneg_left hz hθ.le,
      mul_le_mul_of_nonneg_left (hCQ t ht) (sq_nonneg θ)]
  · rw [← Real.exp_neg]
    congr 2
    ring

/-- The stopped exponential bound. The bracket is that of the stopped integral,
and the inequality includes time zero and the stopping time itself. -/
theorem stoppedLocalIto_exponential_maximal (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} {C z θ : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess (multiItoQuadVar H) τ t ω ≤ C)
    (hθ : 0 < θ) :
    P {ω | ∃ t ≤ T, z ≤ stoppedProcess (multiLocalItoIntegral hW H) τ t ω} ≤
      ENNReal.ofReal (Real.exp (-θ * z + θ ^ 2 * C / 2)) := by
  let K (i : ι) (t : ℝ≥0) (ω : Ω) := if (t : WithTop ℝ≥0) ≤ τ ω then H i t ω else 0
  have hK i := (hH i).ite_le hτ
  have hQM := stoppedProcess_multiItoQuadVar_indist hH τ
  have hM := hW.stoppedProcess_multiLocalItoIntegral_indist hc hH hτ
  have hC' : ∀ᵐ ω ∂P, ∀ t ≤ T, multiItoQuadVar K t ω ≤ C := by
    filter_upwards [hC, hQM] with ω hω heq t ht
    exact (heq t).symm.le.trans (hω t ht)
  refine (measure_mono_ae ?_).trans (localIto_exponential_maximal hW hc hK hC' hθ)
  filter_upwards [hM] with ω hω hx
  obtain ⟨t, ht, hz⟩ := hx
  exact ⟨t, ht, hz.trans (hω t).le⟩

/-- Optimized stopped bound for a positive barrier and positive energy bound. -/
theorem stoppedLocalIto_gaussian_maximal (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} {C z : ℝ} (hC : 0 < C) (hz : 0 < z)
    (hbracket : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess (multiItoQuadVar H) τ t ω ≤ C) :
    P {ω | ∃ t ≤ T, z ≤ stoppedProcess (multiLocalItoIntegral hW H) τ t ω} ≤
      ENNReal.ofReal (Real.exp (-z ^ 2 / (2 * C))) := by
  have h := stoppedLocalIto_exponential_maximal (z := z) hW hc hH hτ hbracket (div_pos hz hC)
  have he : -(z / C) * z + (z / C) ^ 2 * C / 2 = -z ^ 2 / (2 * C) := by
    field_simp; ring
  rwa [he] at h

end Integral

section FiniteVariation

private theorem leftItoSum_aestronglyMeasurable {F G : ℝ≥0 → Ω → ℝ}
    (hF : ∀ t, AEStronglyMeasurable (F t) P) (hG : ∀ t, AEStronglyMeasurable (G t) P)
    {n : ℕ} (q : Fin (n + 1) → ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ leftItoSum (F · ω) (G · ω) q) P := by
  simp only [leftItoSum_def]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (hF (q i.castSucc)).mul ((hG (q i.succ)).sub (hG (q i.castSucc)))

/-- Scalar quadratic Itô formula with a continuous finite-variation perturbation
at an arbitrary deterministic terminal time. -/
theorem ito_square_add_stieltjes {W X D : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hDm : ∀ t, AEStronglyMeasurable (D t) P)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous (X · ω))
    (heq : ∀ᵐ ω ∂P, ∀ t, X t ω = W t ω + D t ω) (T : ℝ≥0)
    (hD : ∀ᵐ ω ∂P, ContinuousOn (D · ω) (Icc 0 T) ∧ BoundedVariationOn (D · ω) (Icc 0 T)) :
    ∀ᵐ ω ∂P, X T ω ^ 2 - X 0 ω ^ 2 =
      2 * hW.localItoIntegral X T ω + 2 * stieltjesProcessIntegral X D T ω + T := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let q := uniformNNRealGrid T
  have hq (n : ℕ) : IsGridPartition T (q n) := isGridPartition_uniformNNRealGrid T n
  have hmesh := tendsto_partitionMesh_uniformNNRealGrid T
  have hXmeas (t : ℝ≥0) : AEStronglyMeasurable (X t) P :=
    ((hX t).mono (ℱ.le t)).aestronglyMeasurable
  have hquad := brownian_quadraticVariation_add_boundedVariation
    (D := D) (grid := q) (show IsBrownianReal W P from ⟨hW.toIsPreBrownianReal, hc⟩)
    (fun n ↦ (hq n).monotone) (fun n ↦ (hq n).zero_eq) (fun n ↦ (hq n).last_eq)
    (δ := fun n ↦ (partitionMesh (q n) : ℝ))
    (fun n i ↦ by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (NNReal.coe_le_coe.mpr ((hq n).monotone (Fin.castSucc_le_succ i))))]
      exact coe_sub_coe_le_partitionMesh (hq n).monotone i)
    (NNReal.continuous_coe.continuousAt.tendsto.comp hmesh) (fun n i ↦ hDm (q n i)) hD
  have hquadX : TendstoInMeasure P
      (fun n ω ↦ covariationSum (X · ω) (X · ω) (q n)) atTop (fun _ ↦ (T : ℝ)) := by
    refine hquad.congr (fun n ↦ ?_) (.of_forall fun _ ↦ sub_zero _)
    filter_upwards [heq] with ω hω
    simp only [quadraticSum_def, covariationSum_def, Pi.add_apply, hω, pow_two]
  have hone : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hstoch := hW.tendstoInMeasure_leftItoSum_localItoIntegral_of_isCadlag
    hc hX (fun ω ↦ (hXc ω).isCadlag) hone hq
    (NNReal.continuous_coe.continuousAt.tendsto.comp hmesh)
  have hleft : leftLimProcess X = X := by
    ext t ω
    exact (hXc ω).continuousWithinAt.leftLim_eq
  have hstochW : TendstoInMeasure P
      (fun n ω ↦ leftItoSum (X · ω) (W · ω) (q n)) atTop (hW.localItoIntegral X T) := by
    refine hstoch.congr (fun n ↦ ?_) (.of_forall fun ω ↦ ?_)
    · filter_upwards [hW.localItoIntegral_one_indist hc] with ω hω
      have hi (t : ℝ≥0) : hW.localItoIntegral (fun _ _ ↦ 1) t ω = W t ω := hω t
      simp only [hi]
    · simp only [hleft, mul_one]
  have hDsum : TendstoInMeasure P (fun n ω ↦ leftItoSum (X · ω) (D · ω) (q n)) atTop
      (stieltjesProcessIntegral X D T) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ leftItoSum_aestronglyMeasurable hXmeas hDm (q n))
    filter_upwards [hD] with ω hω
    exact tendsto_leftItoSum_stieltjesProcessIntegral (hXc ω).continuousOn hω.1 hω.2
      (fun n ↦ (hq n).monotone) (fun n ↦ (hq n).zero_eq) (fun n ↦ (hq n).last_eq)
      (fun n ↦ coe_sub_coe_le_partitionMesh (hq n).monotone)
      (NNReal.continuous_coe.continuousAt.tendsto.comp hmesh)
  have hsum : TendstoInMeasure P (fun n ω ↦ leftItoSum (X · ω) (X · ω) (q n)) atTop
      (fun ω ↦ hW.localItoIntegral X T ω + stieltjesProcessIntegral X D T ω) := by
    have h := hstochW.continuous_comp₂ hDsum (φ := (· + ·)) (by fun_prop)
      (.of_forall fun n ↦ (leftItoSum_aestronglyMeasurable hXmeas
        (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) (q n)).add
        (leftItoSum_aestronglyMeasurable hXmeas hDm (q n)))
    refine h.congr_left (fun n ↦ ?_)
    filter_upwards [heq] with ω hω
    simp only [leftItoSum_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [hω _, hω _]; ring
  have hidentity : TendstoInMeasure P (fun _ : ℕ ↦ fun ω ↦ X T ω ^ 2 - X 0 ω ^ 2)
      atTop (fun ω ↦ 2 * (hW.localItoIntegral X T ω + stieltjesProcessIntegral X D T ω) + T) := by
    have h := hsum.continuous_comp₂ hquadX (φ := fun a b : ℝ ↦ 2 * a + b) (by fun_prop)
      (.of_forall fun n ↦
        ((leftItoSum_aestronglyMeasurable hXmeas hXmeas (q n)).const_mul 2).add (by
          simp only [covariationSum_def]
          exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
            ((hXmeas ((q n) i.succ)).sub (hXmeas ((q n) i.castSucc))).mul
              ((hXmeas ((q n) i.succ)).sub (hXmeas ((q n) i.castSucc)))))
    refine h.congr_left (fun n ↦ .of_forall fun ω ↦ ?_)
    rw [leftItoSum_self, (hq n).last_eq, (hq n).zero_eq]
    ring
  have hconst : TendstoInMeasure P (fun _ : ℕ ↦ fun ω ↦ X T ω ^ 2 - X 0 ω ^ 2) atTop
      (fun ω ↦ X T ω ^ 2 - X 0 ω ^ 2) :=
    tendstoInMeasure_of_tendsto_ae
      (fun _ ↦ ((hXmeas T).pow 2).sub ((hXmeas 0).pow 2))
      (.of_forall fun _ ↦ tendsto_const_nhds)
  filter_upwards [tendstoInMeasure_ae_unique hconst hidentity] with ω hω
  rw [hω]
  ring

/-- A continuous local finite-variation perturbation gives the quadratic Itô
identity simultaneously at every time outside one null set. -/
theorem ito_square_add_stieltjes_all {W X D : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hDm : ∀ t, AEStronglyMeasurable (D t) P)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous (X · ω))
    (heq : ∀ᵐ ω ∂P, ∀ t, X t ω = W t ω + D t ω)
    (hD : ∀ᵐ ω ∂P, Continuous (D · ω) ∧ LocallyBoundedVariationOn (D · ω) univ) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ^ 2 - X 0 ω ^ 2 =
      2 * hW.localItoIntegral X t ω + 2 * stieltjesProcessIntegral X D t ω + t := by
  let Q (t : ℝ≥0) (ω : Ω) := X t ω ^ 2 - X 0 ω ^ 2
  let R (t : ℝ≥0) (ω : Ω) :=
    2 * hW.localItoIntegral X t ω + 2 * stieltjesProcessIntegral X D t ω + t
  have hone : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hleft : leftLimProcess X = X := by
    ext t ω
    exact (hXc ω).continuousWithinAt.leftLim_eq
  have hI : LocallyBrownianIntegrable ℱ P X := by
    simpa only [hleft, mul_one] using
      locallyBrownianIntegrable_leftLimProcess_mul hX (fun ω ↦ (hXc ω).isCadlag) hone
  have hQc : ∀ᵐ ω ∂P, Continuous (Q · ω) :=
    .of_forall fun ω ↦ ((hXc ω).pow 2).sub continuous_const
  have hRc : ∀ᵐ ω ∂P, Continuous (R · ω) := by
    filter_upwards [hW.ae_continuous_localItoIntegral hc hI, hD] with ω hω hd
    have hS := continuous_stieltjesProcessIntegral (hXc ω) hd.1 hd.2
    exact ((continuous_const.mul hω).add (continuous_const.mul hS)).add NNReal.continuous_coe
  exact (indist_iff_forall_ae_eq hQc hRc).2 fun t ↦
    ito_square_add_stieltjes hW hc hDm hX hXc heq t
      (hD.mono fun _ hω ↦ ⟨hω.1.continuousOn, by
        simpa only [univ_inter] using hω.2 0 t (mem_univ _) (mem_univ _)⟩)

end FiniteVariation

end BirkhoffMix
