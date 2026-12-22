module

public import BirkhoffMix.Concavity.GaussianTiltLimit
public import BirkhoffMix.Concavity.GaussianDisintegration
public import FunctionalInequalities.KLS.LogConcave.Density.ConcaveTilt
public import FunctionalInequalities.Probability.Posterior.JointRegularity

/-! The improved Lichnerowicz estimate for the actual compact-prior Gaussian posterior. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory FunctionalInequalities
open FunctionalInequalities.Probability.Posterior
open FunctionalInequalities.KLS.LogConcave
open scoped RealInnerProductSpace ContDiff

namespace BirkhoffMix.Localization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Improved posterior Poincaré bound for every observation parameter. The
Borell density may vanish or be nonsmooth, as for a uniform convex body. -/
theorem gaussianPosterior_improved_poincare (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {density : E → ℝ}
    (hdensity : KLS.IsBorellDensity (μ : Measure E) volume density)
    {t : ℝ} (ht : 0 < t) (c : E) :
    Poincare.SmoothTest.Holds
      (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)
      (Real.sqrt (‖Covariance.operator
        (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)‖ / t)) := by
  let φ : E → ℝ := fun x => ⟪c, x⟫
  have hφ : Continuous φ := by fun_prop
  let μc : ProbabilityMeasure E :=
    ⟨(μ : Measure E).tilted φ, isProbabilityMeasure_tilted_of_compact μ hc hφ⟩
  have hd := isBorellDensity_of_concave_tilt μ μc volume hdensity φ hφ
    ((innerSL ℝ c).toLinearMap.concaveOn convex_univ) rfl
  have heq : (Probability.quadraticTiltLaw μc t ht.le : Measure E) =
      (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E) := by
    change ((μ : Measure E).tilted φ).tilted (fun x => -(t / 2) * ‖x‖ ^ 2) =
      (μ : Measure E).tilted (quadraticExponent c (t • ContinuousLinearMap.id ℝ E))
    rw [tilted_tilted (integrable_exp_of_compact μ hc hφ)]
    congr 1
    funext x
    simp only [Pi.add_apply, φ, quadraticExponent, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have h := improved_quadratic_tilt_poincare μc hd ht
  rwa [heq] at h

/-- For a smooth function with squared gradient at most `L`, the actual posterior
variance is at most `L sqrt(‖Covposterior‖/t)`. -/
theorem gaussianPosterior_variance_le_improved (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {density : E → ℝ}
    (hdensity : KLS.IsBorellDensity (μ : Measure E) volume density)
    {t : ℝ} (ht : 0 < t) (c : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {L : ℝ} (hgrad : ∀ x, ‖gradient f x‖ ^ 2 ≤ L) :
    variance f (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E) ≤
      L * Real.sqrt (‖Covariance.operator
        (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)‖ / t) := by
  let ν : Measure E := compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E)
  have henergy : Integrable (fun x => ‖gradient f x‖ ^ 2) ν := by
    refine (integrable_const L).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((FunctionalInequalities.Analysis.BakryEmery.continuous_gradient_of_contDiff hf
        (by simp)).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hgrad x
  have hadm : Poincare.SmoothTest.Admissible ν f :=
    ⟨hf, memLp_two_tilted_quadraticExponent_of_compact μ hc c
      (t • ContinuousLinearMap.id ℝ E) hf.continuous, henergy⟩
  have he : Poincare.SmoothTest.energy ν f ≤ L := by
    calc
      _ ≤ ∫ _ : E, L ∂ν := integral_mono henergy (integrable_const L) hgrad
      _ = L := by simp [ν]
  have h := (gaussianPosterior_improved_poincare μ hc hdensity ht c).variance_le hadm
  exact h.trans (by nlinarith [Real.sqrt_nonneg (‖Covariance.operator ν‖ / t)])

/-- The directional posterior variance bound controls the covariance operator norm. -/
theorem gaussianPosterior_covariance_norm_le (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {density : E → ℝ}
    (hdensity : KLS.IsBorellDensity (μ : Measure E) volume density)
    {t : ℝ} (ht : 0 < t) (c : E) :
    ‖Covariance.operator
      (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)‖ ≤ t⁻¹ := by
  let ν : Measure E := compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E)
  let A := Covariance.operator ν
  have hm := compactPosterior_memLp_id_two μ hc c (t • ContinuousLinearMap.id ℝ E)
  apply ContinuousLinearMap.opNorm_le_bound A (inv_nonneg.mpr ht.le)
  intro v
  have hv : MemLp (fun x => ⟪v, x⟫) 2 ν := hm.const_inner v
  have hw : MemLp (fun x => ⟪A v, x⟫) 2 ν := hm.const_inner (A v)
  have h := (Probability.covariance_sq_le_variance_mul_variance hv hw).trans
    (mul_le_mul (gaussianPosterior_variance_inner_le μ hc hdensity ht c v)
      (gaussianPosterior_variance_inner_le μ hc hdensity ht c (A v))
      (variance_nonneg _ _) (div_nonneg (sq_nonneg _) ht.le))
  have heq : covariance (fun x => ⟪v, x⟫) (fun x => ⟪A v, x⟫) ν = ‖A v‖ ^ 2 := by
    rw [← covarianceBilin_apply_eq_cov hm, ← Covariance.operator_inner,
      real_inner_self_eq_norm_sq]
  rw [heq] at h
  have h' : (‖A v‖ ^ 2) ^ 2 ≤ (t⁻¹ * ‖v‖) ^ 2 * ‖A v‖ ^ 2 := by
    convert h using 1; field_simp
  have hnonneg : 0 ≤ t⁻¹ * ‖v‖ := mul_nonneg (inv_nonneg.mpr ht.le) (norm_nonneg _)
  by_cases hz : ‖A v‖ ^ 2 = 0
  · nlinarith [norm_nonneg (A v)]
  · have hp : 0 < ‖A v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    have hsq : ‖A v‖ ^ 2 ≤ (t⁻¹ * ‖v‖) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (A v)]

/-- The covariance-sensitive coefficient is integrable for every finite parameter law. -/
theorem gaussianPosterior_improved_coefficient_integrable (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {density : E → ℝ}
    (hdensity : KLS.IsBorellDensity (μ : Measure E) volume density)
    {t : ℝ} (ht : 0 < t) (κ : Measure E) [IsFiniteMeasure κ] :
    Integrable (fun c => Real.sqrt (‖Covariance.operator
      (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)‖ / t)) κ := by
  have hjoint := (contDiff_posteriorCovariance_joint μ hc).continuous
  have hparameter : Continuous (fun c : E => (c, t • ContinuousLinearMap.id ℝ E)) :=
    continuous_id.prodMk continuous_const
  have hcontinuous := hjoint.comp hparameter
  refine (integrable_const t⁻¹).mono' (hcontinuous.norm.div_const t).sqrt.aestronglyMeasurable
    (Filter.Eventually.of_forall fun c => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb := gaussianPosterior_covariance_norm_le μ hc hdensity ht c
  have hd := div_le_div_of_nonneg_right hb ht.le
  have hs := Real.sq_sqrt (div_nonneg (norm_nonneg (Covariance.operator
    (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E))) ht.le)
  have hinv := inv_pos.mpr ht
  have he : t⁻¹ / t = (t⁻¹) ^ 2 := by ring
  rw [he] at hd
  nlinarith [Real.sqrt_nonneg (‖Covariance.operator
    (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)‖ / t)]

/-- The concrete Gaussian variance transfer, now with the improved posterior
bound fully proved. Only the expected covariance coefficient remains to be estimated. -/
theorem gaussian_variance_transfer_improved (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {density : E → ℝ}
    (hdensity : KLS.IsBorellDensity (μ : Measure E) volume density) {P : ℝ}
    (hP : Poincare.SmoothTest.Holds (μ : Measure E) P)
    {t : ℝ} (ht : 0 < t) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hgrad : ∀ x, ‖gradient f x‖ ^ 2 ≤ 1) :
    variance f (μ : Measure E) ≤
      (2 + t * P) * ∫ c, Real.sqrt (‖Covariance.operator
        (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)‖ / t)
        ∂(gaussianParameterLaw (μ : Measure E) t) := by
  let κ := gaussianParameterLaw (μ : Measure E) t
  let := gaussianParameterLaw_probability (μ : Measure E) t
  have h := gaussian_variance_transfer μ hc hdensity hP ht hf.continuous
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by nlinarith [hP.constant_nonneg])
  apply integral_mono (posterior_variance_integrable μ hc _ hf.continuous κ)
    (gaussianPosterior_improved_coefficient_integrable μ hc hdensity ht κ)
  intro c
  simpa only [one_mul] using gaussianPosterior_variance_le_improved μ hc hdensity ht c
    hf hgrad

end BirkhoffMix.Localization
