module

public import BirkhoffMix.Concavity.PosteriorVariance
public import FunctionalInequalities.Poincare.Convolution
public import FunctionalInequalities.Poincare.Gaussian.Multivariate
public import FunctionalInequalities.KLS.LogConcave.Density.GaussianSmoothing.Hessian

/-! Gaussian observation parameters and posterior variance comparison.
The observation law is the law of `t X + sqrt(t) Z` with independent standard
Gaussian `Z`. No BKL localization bound is used. -/

@[expose] public section
noncomputable section

namespace BirkhoffMix.Localization

open MeasureTheory ProbabilityTheory FunctionalInequalities
open FunctionalInequalities.Probability.Posterior
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The parameter distribution for the Gaussian observation at time `t`. -/
def gaussianParameterLaw (μ : Measure E) (t : ℝ) : Measure E :=
  (μ.map (fun x => t • x)).conv ((stdGaussian E).map (fun z => Real.sqrt t • z))

omit [BorelSpace E] in
/-- The observation distribution is a probability measure, also at time zero. -/
theorem gaussianParameterLaw_probability (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) :
    IsProbabilityMeasure (gaussianParameterLaw μ t) := by
  unfold gaussianParameterLaw
  infer_instance

/-- The convolution is the observation map of the independent product law. -/
theorem gaussianParameterLaw_eq_map (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) :
    gaussianParameterLaw μ t =
      (μ.prod (stdGaussian E)).map (fun p => t • p.1 + Real.sqrt t • p.2) := by
  unfold gaussianParameterLaw Measure.conv
  rw [Measure.map_prod_map μ (stdGaussian E) (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Scaling and convolution give the parameter Poincaré constant `t² P + t`. -/
theorem gaussianParameterLaw_poincare {μ : Measure E} {P t : ℝ}
    (hμ : Poincare.SmoothTest.Holds μ P) (ht : 0 ≤ t) :
    Poincare.SmoothTest.Holds (gaussianParameterLaw μ t) (t ^ 2 * P + t) := by
  have h := (hμ.map_smul t).conv
    (Poincare.SmoothTest.holds_stdGaussian_map_smul (V := E) (Real.sqrt t))
  simpa only [gaussianParameterLaw, Real.sq_sqrt ht] using h

/-- Completing the square identifies the linear-quadratic posterior with the
Gaussian smoothing posterior, including the normalizing constant. -/
theorem compactPosterior_eq_gaussianTilt (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {t : ℝ} (ht : 0 < t) (c : E) :
    (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E) =
      (μ : Measure E).tilted (fun x => -(t / 2) * ‖t⁻¹ • c - x‖ ^ 2) := by
  let q := quadraticExponent c (t • ContinuousLinearMap.id ℝ E)
  let b := -(t / 2) * ‖t⁻¹ • c‖ ^ 2
  have heq : (fun x => -(t / 2) * ‖t⁻¹ • c - x‖ ^ 2) = q + (fun _ => b) := by
    funext x
    simp only [q, b, Pi.add_apply, quadraticExponent, norm_sub_sq_real,
      real_inner_smul_left, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq]
    field_simp [ht.ne']
    ring
  have hq : Continuous q := by unfold q quadraticExponent; fun_prop
  have hi := integrable_exp_of_compact μ hc hq
  let := isProbabilityMeasure_tilted_quadraticExponent_of_compact μ hc c
    (t • ContinuousLinearMap.id ℝ E)
  change (μ : Measure E).tilted q = _
  rw [heq, ← tilted_tilted hi]
  exact (tilted_const _ b).symm

/-- For a Borell log-concave density the Gaussian posterior has directional
variance at most `‖v‖²/t`, without a BKL or dimension-free KLS input. -/
theorem gaussianPosterior_variance_inner_le (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {ρ : E → ℝ}
    (hρ : KLS.IsBorellDensity (μ : Measure E) volume ρ)
    {t : ℝ} (ht : 0 < t) (c v : E) :
    variance (fun x => ⟪v, x⟫)
      (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E) ≤ ‖v‖ ^ 2 / t := by
  rw [compactPosterior_eq_gaussianTilt μ hc ht]
  have h := KLS.LogConcave.GaussianSmoothing.variance_inner_posterior_le
    hρ (half_pos ht) (t⁻¹ • c) v
  simpa only [real_inner_comm, show 2 * (t / 2) = t by ring] using h

/-- Gaussian posterior expectation gradients satisfy `‖∇M_f‖² ≤ Var(f)/t`. -/
theorem gaussianPosterior_gradient_sq_le (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {ρ : E → ℝ}
    (hρ : KLS.IsBorellDensity (μ : Measure E) volume ρ)
    {t : ℝ} (ht : 0 < t) (c : E) {f : E → ℝ} (hf : Continuous f) :
    ‖gradient (fun y => posteriorExpectation μ y (t • ContinuousLinearMap.id ℝ E) f) c‖ ^ 2 ≤
      variance f (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E) / t := by
  let Q := t • ContinuousLinearMap.id ℝ E
  let ν : Measure E := compactPosterior μ hc c Q
  let g := gradient (fun y => posteriorExpectation μ y Q f) c
  obtain ⟨C, hC, hb⟩ := exists_bound_on_support_of_compact μ hc hf
  have hresponse : ⟪g, g⟫ = covariance f (fun x => ⟪g, x⟫) ν := by
    change ⟪gradient (fun y => posteriorExpectation μ y Q f) c, g⟫ = _
    rw [inner_gradient_left]
    exact fderiv_posteriorExpectation_c_apply μ hc hf.measurable hC hb c Q g
  have hbound := (Probability.covariance_sq_le_variance_mul_variance (μ := ν)
    (memLp_two_tilted_quadraticExponent_of_compact μ hc c Q hf)
    ((compactPosterior_memLp_id_two μ hc c Q).const_inner g)).trans
      (mul_le_mul_of_nonneg_left (gaussianPosterior_variance_inner_le μ hc hρ ht c g)
        (variance_nonneg f ν))
  simp only [id_eq] at hbound
  rw [← hresponse, real_inner_self_eq_norm_sq] at hbound
  have hh : (‖g‖ ^ 2) ^ 2 ≤ (variance f ν / t) * ‖g‖ ^ 2 := by
    convert hbound using 1; ring
  change ‖g‖ ^ 2 ≤ variance f ν / t
  by_cases hz : ‖g‖ ^ 2 = 0
  · rw [hz]
    exact div_nonneg (variance_nonneg _ _) ht.le
  · have hp : 0 < ‖g‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    nlinarith

/-- The posterior-mean term in total variance, for the actual observation law.
The Poincaré constant and posterior covariance bound have both been discharged. -/
theorem gaussianParameter_posterior_variance_le (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {ρ : E → ℝ}
    (hρ : KLS.IsBorellDensity (μ : Measure E) volume ρ) {P : ℝ}
    (hμ : Poincare.SmoothTest.Holds (μ : Measure E) P)
    {t : ℝ} (ht : 0 < t) {f : E → ℝ} (hf : Continuous f) :
    variance (fun c => posteriorExpectation μ c (t • ContinuousLinearMap.id ℝ E) f)
      (gaussianParameterLaw (μ : Measure E) t) ≤
      (1 + t * P) * ∫ c,
        variance f (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)
          ∂(gaussianParameterLaw (μ : Measure E) t) := by
  let ν := gaussianParameterLaw (μ : Measure E) t
  let Q := t • ContinuousLinearMap.id ℝ E
  have hν := gaussianParameterLaw_poincare hμ ht.le
  let := hν.probability
  have htest := posterior_expectation_admissible μ hc Q hf ν
  have hint := posterior_variance_integrable μ hc Q hf ν
  have henergy : Poincare.SmoothTest.energy ν (fun c => posteriorExpectation μ c Q f) ≤
      (∫ c, variance f (compactPosterior μ hc c Q : Measure E) ∂ν) / t := by
    rw [← integral_div]
    apply integral_mono htest.energy_integrable (hint.div_const t)
    intro c
    exact gaussianPosterior_gradient_sq_le μ hc hρ ht c hf
  have h := (hν.variance_le htest).trans
    (mul_le_mul_of_nonneg_left henergy hν.constant_nonneg)
  convert h using 1
  field_simp [ht.ne']
  ring

end BirkhoffMix.Localization
