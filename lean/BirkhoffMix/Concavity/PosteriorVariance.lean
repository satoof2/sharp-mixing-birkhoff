module

public import FunctionalInequalities.Probability.Posterior.CompactDomain
public import FunctionalInequalities.Probability.Posterior.Generator
public import FunctionalInequalities.Probability.Covariance.CauchySchwarz
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import FunctionalInequalities.Poincare.SmoothTest.Basic

/-! Deterministic variance estimates for Gaussian localization posteriors.
These estimates do not use the BKL localization theorem. They are local
ingredients, not an unconditional logarithmic Cheeger estimate. -/

public section
noncomputable section

namespace BirkhoffMix.Localization

open MeasureTheory ProbabilityTheory FunctionalInequalities
open FunctionalInequalities.Probability.Posterior
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Linear statistics are controlled by the centered covariance operator. -/
theorem variance_inner_le_covariance_norm {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (v : E) :
    variance (fun x => ⟪v, x⟫) μ ≤ ‖Covariance.operator μ‖ * ‖v‖ ^ 2 := by
  rw [← covarianceBilin_self hμ, ← Covariance.operator_inner]
  calc
    ⟪Covariance.operator μ v, v⟫ ≤ ‖Covariance.operator μ v‖ * ‖v‖ :=
      real_inner_le_norm _ _
    _ ≤ (‖Covariance.operator μ‖ * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((Covariance.operator μ).le_opNorm v) (norm_nonneg v)
    _ = ‖Covariance.operator μ‖ * ‖v‖ ^ 2 := by ring

/-- The covariance response of any square-integrable statistic in direction `v`. -/
theorem covariance_inner_sq_le {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {f : E → ℝ} (hf : MemLp f 2 μ) (v : E) :
    covariance f (fun x => ⟪v, x⟫) μ ^ 2 ≤
      variance f μ * (‖Covariance.operator μ‖ * ‖v‖ ^ 2) := by
  exact (Probability.covariance_sq_le_variance_mul_variance hf (hμ.const_inner v)).trans
    (mul_le_mul_of_nonneg_left (variance_inner_le_covariance_norm hμ v)
      (variance_nonneg f μ))

/-- A concrete posterior expectation has a directional derivative whose square
is bounded by posterior variance times the covariance operator norm. -/
theorem posterior_directional_derivative_sq_le (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (c v : E) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) :
    (deriv (fun t : ℝ => ∫ x, f x ∂(compactPosterior μ hc (c + t • v) Q : Measure E)) 0) ^ 2 ≤
      variance f (compactPosterior μ hc c Q : Measure E) *
        (‖Covariance.operator (compactPosterior μ hc c Q : Measure E)‖ * ‖v‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := exists_bound_on_support_of_compact μ hc hf
  have hd := expectation_hasDerivAt_quadraticExponent_of_compact μ hc c v Q 0
    hf.measurable hC hb
  have hz : quadraticExponent v (0 : E →L[ℝ] E) = fun x => ⟪v, x⟫ := by
    funext x
    simp [quadraticExponent]
  have hd' : HasDerivAt
      (fun t : ℝ => ∫ x, f x ∂(compactPosterior μ hc (c + t • v) Q : Measure E))
      (covariance f (fun x => ⟪v, x⟫) (compactPosterior μ hc c Q : Measure E)) 0 := by
    simpa [compactPosterior, hz] using hd
  rw [hd'.deriv]
  exact covariance_inner_sq_le (compactPosterior_memLp_id_two μ hc c Q)
    (memLp_two_tilted_quadraticExponent_of_compact μ hc c Q hf) v

/-- Pointwise gradient estimate for the actual posterior expectation, with no
assumed differentiability or covariance-response identity. -/
theorem posterior_gradient_sq_le (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (c : E) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) :
    ‖gradient (fun y => posteriorExpectation μ y Q f) c‖ ^ 2 ≤
      ‖Covariance.operator (compactPosterior μ hc c Q : Measure E)‖ *
        variance f (compactPosterior μ hc c Q : Measure E) := by
  let g := gradient (fun y => posteriorExpectation μ y Q f) c
  obtain ⟨C, hC, hb⟩ := exists_bound_on_support_of_compact μ hc hf
  have hresponse : ⟪g, g⟫ =
      covariance f (fun x => ⟪g, x⟫) (compactPosterior μ hc c Q : Measure E) := by
    change ⟪gradient (fun y => posteriorExpectation μ y Q f) c, g⟫ = _
    rw [inner_gradient_left]
    exact fderiv_posteriorExpectation_c_apply μ hc hf.measurable hC hb c Q g
  have hbound := covariance_inner_sq_le (compactPosterior_memLp_id_two μ hc c Q)
    (memLp_two_tilted_quadraticExponent_of_compact μ hc c Q hf) g
  rw [← hresponse, real_inner_self_eq_norm_sq] at hbound
  change ‖g‖ ^ 2 ≤ _
  by_cases hz : ‖g‖ ^ 2 = 0
  · rw [hz]
    exact mul_nonneg (norm_nonneg _) (variance_nonneg _ _)
  · have hp : 0 < ‖g‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    nlinarith

/-- A support bound on a statistic bounds its variance under every posterior. -/
theorem posterior_variance_le_of_bound (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (c : E) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x ∈ (μ : Measure E).support, ‖f x‖ ≤ C) :
    variance f (compactPosterior μ hc c Q : Measure E) ≤ C ^ 2 := by
  have hae : ∀ᵐ x ∂(compactPosterior μ hc c Q : Measure E), f x ∈ Set.Icc (-C) C := by
    rw [compactPosterior_ae]
    filter_upwards [(μ : Measure E).support_mem_ae] with x hx
    exact abs_le.mp (hb x hx)
  have h := variance_le_sq_of_bounded hae hf.measurable.aemeasurable
  convert h using 1; ring

/-- Compact support gives a uniform bound on the posterior-expectation gradient. -/
theorem posterior_gradient_sq_le_of_bounds (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (c : E) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) {C R : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ x ∈ (μ : Measure E).support, ‖f x‖ ≤ C)
    (hR : ∀ x ∈ (μ : Measure E).support, ‖x‖ ≤ R) :
    ‖gradient (fun y => posteriorExpectation μ y Q f) c‖ ^ 2 ≤ C ^ 2 * R ^ 2 := by
  let g := gradient (fun y => posteriorExpectation μ y Q f) c
  have hresponse : ⟪g, g⟫ =
      covariance f (fun x => ⟪g, x⟫) (compactPosterior μ hc c Q : Measure E) := by
    change ⟪gradient (fun y => posteriorExpectation μ y Q f) c, g⟫ = _
    rw [inner_gradient_left]
    exact fderiv_posteriorExpectation_c_apply μ hc hf.measurable hC hfC c Q g
  have hlin : variance (fun x => ⟪g, x⟫) (compactPosterior μ hc c Q : Measure E) ≤
      (‖g‖ * R) ^ 2 := by
    apply posterior_variance_le_of_bound μ hc c Q (by fun_prop)
    intro x hx
    exact (norm_inner_le_norm g x).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg g))
  have hb := (Probability.covariance_sq_le_variance_mul_variance
    (μ := (compactPosterior μ hc c Q : Measure E))
    (memLp_two_tilted_quadraticExponent_of_compact μ hc c Q hf)
    ((compactPosterior_memLp_id_two μ hc c Q).const_inner g)).trans
      (mul_le_mul (posterior_variance_le_of_bound μ hc c Q hf hfC) hlin
        (variance_nonneg _ _) (sq_nonneg C))
  simp only [id_eq] at hb
  rw [← hresponse, real_inner_self_eq_norm_sq] at hb
  change ‖g‖ ^ 2 ≤ _
  by_cases hz : ‖g‖ ^ 2 = 0
  · rw [hz]
    positivity
  · have hp : 0 < ‖g‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    nlinarith

/-- Posterior expectations of continuous statistics are valid Poincaré tests
for every finite parameter measure, including noncompact Gaussian laws. -/
theorem posterior_expectation_admissible (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) (ν : Measure E) [IsFiniteMeasure ν] :
    Poincare.SmoothTest.Admissible ν (fun c => posteriorExpectation μ c Q f) := by
  obtain ⟨C, hC, hb⟩ := exists_bound_on_support_of_compact μ hc hf
  obtain ⟨R, _, hR⟩ := exists_bound_on_support_of_compact μ hc continuous_norm
  have hR' : ∀ x ∈ (μ : Measure E).support, ‖x‖ ≤ R := by
    simpa only [norm_norm] using hR
  have hsm := contDiff_posteriorExpectation_c μ hc hf.measurable hC hb Q
  refine ⟨hsm, ?_, ?_⟩
  · apply MemLp.of_bound hsm.continuous.aestronglyMeasurable C
    apply Filter.Eventually.of_forall
    intro c
    have hae : ∀ᵐ x ∂(compactPosterior μ hc c Q : Measure E), ‖f x‖ ≤ C := by
      rw [compactPosterior_ae]
      filter_upwards [(μ : Measure E).support_mem_ae] with x hx
      exact hb x hx
    have hn : ‖∫ x, f x ∂(compactPosterior μ hc c Q : Measure E)‖ ≤ C := by
      simpa using norm_integral_le_of_norm_le_const hae
    exact hn
  · have hmeas : Continuous (fun c => ‖gradient (fun y => posteriorExpectation μ y Q f) c‖ ^ 2) := by
      simp_rw [← Poincare.SmoothTest.norm_fderiv_eq_norm_gradient]
      exact (hsm.continuous_fderiv (by simp)).norm.pow 2
    apply (integrable_const (C ^ 2 * R ^ 2)).mono' hmeas.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro c
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact posterior_gradient_sq_le_of_bounds μ hc c Q hf hC hb hR'

/-- Posterior variances are integrable against every finite parameter measure. -/
theorem posterior_variance_integrable (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) (ν : Measure E) [IsFiniteMeasure ν] :
    Integrable (fun c => variance f (compactPosterior μ hc c Q : Measure E)) ν := by
  obtain ⟨C, hC, hb⟩ := exists_bound_on_support_of_compact μ hc hf
  obtain ⟨D, hD, hd⟩ := exists_bound_on_support_of_compact μ hc (hf.pow 2)
  have hsm := contDiff_posteriorExpectation_c μ hc hf.measurable hC hb Q
  have hsm2 := contDiff_posteriorExpectation_c μ hc (hf.pow 2).measurable hD hd Q
  have heq : (fun c => variance f (compactPosterior μ hc c Q : Measure E)) =
      fun c => posteriorExpectation μ c Q (fun x => f x ^ 2) -
        (posteriorExpectation μ c Q f) ^ 2 := by
    funext c
    exact variance_eq_sub
      (μ := (compactPosterior μ hc c Q : Measure E))
      (memLp_two_tilted_quadraticExponent_of_compact μ hc c Q hf)
  have hcont : Continuous (fun c => variance f (compactPosterior μ hc c Q : Measure E)) := by
    rw [heq]
    exact hsm2.continuous.sub (hsm.continuous.pow 2)
  apply (integrable_const (C ^ 2)).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro c
  rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]
  exact posterior_variance_le_of_bound μ hc c Q hf hb

/-- Integrate the pointwise response estimate against a parameter law satisfying
Poincaré. The posterior expectation's test-domain obligations are discharged. -/
theorem posterior_expectation_variance_le (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) {ν : Measure E} {C : ℝ}
    (hν : Poincare.SmoothTest.Holds ν C)
    (hint : Integrable (fun c =>
      ‖Covariance.operator (compactPosterior μ hc c Q : Measure E)‖ *
        variance f (compactPosterior μ hc c Q : Measure E)) ν) :
    variance (fun c => posteriorExpectation μ c Q f) ν ≤ C *
      ∫ c, ‖Covariance.operator (compactPosterior μ hc c Q : Measure E)‖ *
        variance f (compactPosterior μ hc c Q : Measure E) ∂ν := by
  let := hν.probability
  have htest := posterior_expectation_admissible μ hc Q hf ν
  apply (hν.variance_le htest).trans
  apply mul_le_mul_of_nonneg_left _ hν.constant_nonneg
  exact integral_mono htest.energy_integrable hint
    (fun c => posterior_gradient_sq_le μ hc c Q hf)

/-- A uniform covariance bound yields the posterior-variance comparison term.
This does not assume or assert a Gaussian-channel disintegration formula. -/
theorem posterior_expectation_variance_le_of_covariance_bound (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) (Q : E →L[ℝ] E)
    {f : E → ℝ} (hf : Continuous f) {ν : Measure E} {C a : ℝ}
    (hν : Poincare.SmoothTest.Holds ν C)
    (hcov : ∀ᵐ c ∂ν, ‖Covariance.operator (compactPosterior μ hc c Q : Measure E)‖ ≤ a) :
    variance (fun c => posteriorExpectation μ c Q f) ν ≤
      C * a * ∫ c, variance f (compactPosterior μ hc c Q : Measure E) ∂ν := by
  let := hν.probability
  have htest := posterior_expectation_admissible μ hc Q hf ν
  have hint := posterior_variance_integrable μ hc Q hf ν
  calc
    variance (fun c => posteriorExpectation μ c Q f) ν ≤
        C * Poincare.SmoothTest.energy ν (fun c => posteriorExpectation μ c Q f) :=
      hν.variance_le htest
    _ ≤ C * ∫ c, a * variance f (compactPosterior μ hc c Q : Measure E) ∂ν := by
      apply mul_le_mul_of_nonneg_left _ hν.constant_nonneg
      apply integral_mono_ae htest.energy_integrable (hint.const_mul a)
      filter_upwards [hcov] with c hc'
      exact (posterior_gradient_sq_le μ hc c Q hf).trans
        (mul_le_mul_of_nonneg_right hc' (variance_nonneg _ _))
    _ = _ := by rw [integral_const_mul]; ring

end BirkhoffMix.Localization
