module

public import BirkhoffMix.Concavity.GaussianChannel
public import FunctionalInequalities.Probability.Gaussian.Moments

/-! Density identities for the Gaussian observation. -/

public section
noncomputable section

namespace BirkhoffMix.Localization

open MeasureTheory ProbabilityTheory FunctionalInequalities
open FunctionalInequalities.Probability.Posterior
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The radial noise normalization agrees with the scaled standard Gaussian. -/
theorem gaussianNoise_eq_scaled {t : ℝ} (ht : 0 < t) :
    Probability.Gaussian.law (V := E) (1 / (2 * t)) =
      (stdGaussian E).map (fun z => Real.sqrt t • z) := by
  rw [Probability.Gaussian.law_eq_scaled_stdGaussian (by positivity : 0 < 1 / (2 * t))]
  have hs : 2 * (1 / (2 * t)) = t⁻¹ := by field_simp
  simp only [hs, Real.sqrt_inv, inv_inv]

/-- Translating the Gaussian noise by `t x` multiplies its density by the
localization likelihood `exp(⟪c,x⟫ - t‖x‖²/2)`. -/
theorem gaussianNoise_map_add (t : ℝ) (ht : 0 < t) (x : E) :
    (Probability.Gaussian.law (V := E) (1 / (2 * t))).map (fun z => t • x + z) =
      (Probability.Gaussian.law (V := E) (1 / (2 * t))).withDensity
        (fun c => ENNReal.ofReal (Real.exp
          (quadraticExponent c (t • ContinuousLinearMap.id ℝ E) x))) := by
  let s := 1 / (2 * t)
  let w := fun c : E => ENNReal.ofReal (Probability.Gaussian.normalizedKernel s c)
  have hw : Measurable w := (Probability.Gaussian.normalizedKernel_measurable s).ennreal_ofReal
  have hshift : ((volume : Measure E).withDensity w).map (fun z => t • x + z) =
      (volume : Measure E).withDensity (fun c => w (c - t • x)) := by
    have hm : (volume : Measure E).map (fun z => t • x + z) = volume :=
      map_add_left_eq_self volume (t • x)
    calc
      _ = ((volume : Measure E).map (fun z => t • x + z)).withDensity
          (fun c => w (c - t • x)) := by
        ext A hA
        rw [Measure.map_apply (by fun_prop) hA, withDensity_apply _ (hA.preimage (by fun_prop)),
          withDensity_apply _ hA, setLIntegral_map hA (by fun_prop) (by fun_prop)]
        simp only [add_sub_cancel_left]
      _ = _ := by rw [hm]
  have hfactor (c : E) : Probability.Gaussian.normalizedKernel s (c - t • x) =
      Probability.Gaussian.normalizedKernel s c *
        Real.exp (quadraticExponent c (t • ContinuousLinearMap.id ℝ E) x) := by
    have hexp : -s * ‖c - t • x‖ ^ 2 = -s * ‖c‖ ^ 2 +
        quadraticExponent c (t • ContinuousLinearMap.id ℝ E) x := by
      simp only [s, quadraticExponent, norm_sub_sq_real, inner_smul_right,
        real_inner_smul_left, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ht.ne']
      ring
    simp only [Probability.Gaussian.normalizedKernel, Probability.Gaussian.kernel, hexp,
      Real.exp_add]
    ring
  change ((volume : Measure E).withDensity w).map (fun z => t • x + z) =
    ((volume : Measure E).withDensity w).withDensity _
  rw [hshift, ← withDensity_mul volume hw (by unfold quadraticExponent; fun_prop)]
  congr 1
  funext c
  simp only [w, hfactor, ENNReal.ofReal_mul (le_of_lt (Probability.Gaussian.normalizedKernel_pos
    (by positivity : 0 < s) c)), Pi.mul_apply]

/-- The Gaussian likelihood has integral one for every fixed latent point. -/
theorem integral_gaussianLikelihood {t : ℝ} (ht : 0 < t) (x : E) :
    (∫ c, Real.exp (quadraticExponent c (t • ContinuousLinearMap.id ℝ E) x)
      ∂(Probability.Gaussian.law (V := E) (1 / (2 * t)))) = 1 := by
  have heq : (fun c => Real.exp (quadraticExponent c (t • ContinuousLinearMap.id ℝ E) x)) =
      fun c => Real.exp (-(t / 2) * ‖x‖ ^ 2) * Real.exp ⟪x, c⟫ := by
    funext c
    simp only [quadraticExponent, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [← Real.exp_add]
    congr 1
    rw [real_inner_comm]
    ring
  rw [heq, integral_const_mul,
    Probability.Gaussian.laplace (by positivity : 0 < 1 / (2 * t)), ← Real.exp_add]
  have hz : -(t / 2) * ‖x‖ ^ 2 + ‖x‖ ^ 2 / (4 * (1 / (2 * t))) = 0 := by
    field_simp [ht.ne']
    ring
  rw [hz, Real.exp_zero]

/-- Integrability is proved, so the likelihood normalization is not a totalized
nonintegrable integral. -/
theorem integrable_gaussianLikelihood {t : ℝ} (ht : 0 < t) (x : E) :
    Integrable (fun c => Real.exp (quadraticExponent c (t • ContinuousLinearMap.id ℝ E) x))
      (Probability.Gaussian.law (V := E) (1 / (2 * t))) := by
  by_contra h
  have heq := integral_gaussianLikelihood ht x
  rw [integral_undef h] at heq
  norm_num at heq

/-- The actual parameter law has the likelihood partition function as its
density with respect to centered Gaussian noise. -/
theorem gaussianParameterLaw_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    gaussianParameterLaw μ t =
      (Probability.Gaussian.law (V := E) (1 / (2 * t))).withDensity
        (fun c => ∫⁻ x, ENNReal.ofReal (Real.exp
          (quadraticExponent c (t • ContinuousLinearMap.id ℝ E) x)) ∂μ) := by
  let γ := Probability.Gaussian.law (V := E) (1 / (2 * t))
  let := Probability.Gaussian.law_probability (V := E) (by positivity : 0 < 1 / (2 * t))
  let L := fun c x : E => ENNReal.ofReal
    (Real.exp (quadraticExponent c (t • ContinuousLinearMap.id ℝ E) x))
  have hL : Measurable (Function.uncurry L) := by
    unfold L Function.uncurry quadraticExponent
    fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ c, f c ∂(gaussianParameterLaw μ t)) =
    ∫⁻ c, f c ∂γ.withDensity (fun c => ∫⁻ x, L c x ∂μ)
  rw [gaussianParameterLaw, ← gaussianNoise_eq_scaled ht, Measure.lintegral_conv hf]
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  calc
    (∫⁻ x, ∫⁻ z, f (t • x + z) ∂γ ∂μ) =
        ∫⁻ x, ∫⁻ c, L c x * f c ∂γ ∂μ := by
      apply lintegral_congr
      intro x
      rw [← lintegral_map hf (by fun_prop), gaussianNoise_map_add t ht x,
        lintegral_withDensity_eq_lintegral_mul γ (by unfold quadraticExponent; fun_prop) hf]
      rfl
    _ = ∫⁻ c, ∫⁻ x, L c x * f c ∂μ ∂γ := by
      apply lintegral_lintegral_swap
      exact ((hL.comp measurable_swap).mul (hf.comp measurable_snd)).aemeasurable
    _ = ∫⁻ c, (∫⁻ x, L c x ∂μ) * f c ∂γ := by
      apply lintegral_congr
      intro c
      exact lintegral_mul_const _ (hL.comp (measurable_const.prodMk measurable_id))
    _ = _ := (lintegral_withDensity_eq_lintegral_mul γ hL.lintegral_prod_right hf).symm

/-- The likelihood-weighted statistic is jointly integrable; this supplies the
Fubini justification for the posterior mixture identity. -/
theorem integrable_gaussianLikelihood_mul (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} (hf : Continuous f) :
    Integrable (fun p : E × E =>
      Real.exp (quadraticExponent p.1 (t • ContinuousLinearMap.id ℝ E) p.2) * f p.2)
      ((Probability.Gaussian.law (V := E) (1 / (2 * t))).prod (μ : Measure E)) := by
  let := Probability.Gaussian.law_probability (V := E) (by positivity : 0 < 1 / (2 * t))
  have hmeas : Continuous (fun p : E × E =>
      Real.exp (quadraticExponent p.1 (t • ContinuousLinearMap.id ℝ E) p.2) * f p.2) := by
    unfold quadraticExponent
    fun_prop
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).2
  refine ⟨Filter.Eventually.of_forall (fun x => (integrable_gaussianLikelihood ht x).mul_const (f x)), ?_⟩
  obtain ⟨C, _, hb⟩ := exists_bound_on_support_of_compact μ hc hf
  have hfi := integrable_of_bound_on_support μ hf.measurable C hb
  simpa only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, integral_mul_const,
    integral_gaussianLikelihood ht, one_mul] using hfi.norm

/-- Averaging the concrete posterior expectation under the actual Gaussian
observation law recovers the prior expectation. -/
theorem integral_gaussianPosterior_expectation (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} (hf : Continuous f) :
    (∫ c, posteriorExpectation μ c (t • ContinuousLinearMap.id ℝ E) f
      ∂(gaussianParameterLaw (μ : Measure E) t)) = ∫ x, f x ∂(μ : Measure E) := by
  let := Probability.Gaussian.law_probability (V := E) (by positivity : 0 < 1 / (2 * t))
  let Q := t • ContinuousLinearMap.id ℝ E
  let Z := fun c => ∫ x, Real.exp (quadraticExponent c Q x) ∂(μ : Measure E)
  have hZpos (c : E) : 0 < Z c :=
    integral_exp_pos (integrable_exp_of_compact μ hc (by unfold quadraticExponent; fun_prop))
  have hZmeas : Measurable Z := by
    have hm : Continuous (fun p : E × E => Real.exp (quadraticExponent p.1 Q p.2)) := by
      unfold quadraticExponent
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hZeq : (fun c => ∫⁻ x, ENNReal.ofReal (Real.exp (quadraticExponent c Q x)) ∂(μ : Measure E)) =
      fun c => ENNReal.ofReal (Z c) := by
    funext c
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_of_compact μ hc (by unfold quadraticExponent; fun_prop))
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm
  rw [gaussianParameterLaw_eq_withDensity (μ : Measure E) ht]
  change (∫ c, posteriorExpectation μ c Q f ∂(Probability.Gaussian.law (V := E)
    (1 / (2 * t))).withDensity
      (fun c => ∫⁻ x, ENNReal.ofReal (Real.exp (quadraticExponent c Q x)) ∂(μ : Measure E))) = _
  rw [hZeq, integral_withDensity_eq_integral_toReal_smul hZmeas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hZpos _).le, smul_eq_mul]
  have hcancel (c : E) : Z c * posteriorExpectation μ c Q f =
      ∫ x, Real.exp (quadraticExponent c Q x) * f x ∂(μ : Measure E) := by
    rw [posteriorExpectation, integral_tilted_eq_div]
    exact mul_div_cancel₀ _ (hZpos c).ne'
  simp_rw [hcancel]
  rw [integral_integral_swap (integrable_gaussianLikelihood_mul μ hc ht hf)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integral_mul_const, integral_gaussianLikelihood ht, one_mul]

/-- Total variance for the concrete Gaussian posterior, not an assumed
disintegration identity. -/
theorem gaussianPosterior_total_variance (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} (hf : Continuous f) :
    variance f (μ : Measure E) =
      (∫ c, variance f (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)
        ∂(gaussianParameterLaw (μ : Measure E) t)) +
      variance (fun c => posteriorExpectation μ c (t • ContinuousLinearMap.id ℝ E) f)
        (gaussianParameterLaw (μ : Measure E) t) := by
  let Q := t • ContinuousLinearMap.id ℝ E
  let ν := gaussianParameterLaw (μ : Measure E) t
  let := gaussianParameterLaw_probability (μ : Measure E) t
  have hM := (posterior_expectation_admissible μ hc Q hf ν).memLp_two
  have hM2 := (posterior_expectation_admissible μ hc Q (hf.pow 2) ν).memLp_two
  change MemLp (fun c => posteriorExpectation μ c Q (fun x => f x ^ 2)) 2 ν at hM2
  have hprior : MemLp f 2 (μ : Measure E) := by
    have hh : MemLp f 2 (compactPosterior μ hc 0 0 : Measure E) :=
      memLp_two_tilted_quadraticExponent_of_compact μ hc 0 0 hf
    simpa only [compactPosterior_zero] using hh
  have havg : (∫ c, variance f (compactPosterior μ hc c Q : Measure E) ∂ν) =
      (∫ x, f x ^ 2 ∂(μ : Measure E)) -
        ∫ c, (posteriorExpectation μ c Q f) ^ 2 ∂ν := by
    have heq (c : E) : variance f (compactPosterior μ hc c Q : Measure E) =
        posteriorExpectation μ c Q (fun x => f x ^ 2) - (posteriorExpectation μ c Q f) ^ 2 :=
      variance_eq_sub (μ := (compactPosterior μ hc c Q : Measure E))
        (memLp_two_tilted_quadraticExponent_of_compact μ hc c Q hf)
    simp_rw [heq]
    rw [integral_sub (hM2.integrable (by norm_num)) hM.integrable_sq,
      integral_gaussianPosterior_expectation μ hc ht (f := fun x => f x ^ 2) (hf.pow 2)]
  change variance f (μ : Measure E) = (∫ c, variance f (compactPosterior μ hc c Q : Measure E) ∂ν) +
    variance (fun c => posteriorExpectation μ c Q f) ν
  rw [havg, variance_eq_sub hprior, variance_eq_sub hM,
    integral_gaussianPosterior_expectation μ hc ht hf]
  simp only [Pi.pow_apply]
  ring

/-- The compact-prior Gaussian localization variance transfer, with coefficient
`2 + t P`. All posterior/parameter identities and covariance estimates are proved. -/
theorem gaussian_variance_transfer (μ : ProbabilityMeasure E)
    (hc : IsCompact (μ : Measure E).support) {ρ : E → ℝ}
    (hρ : KLS.IsBorellDensity (μ : Measure E) volume ρ) {P : ℝ}
    (hμ : Poincare.SmoothTest.Holds (μ : Measure E) P)
    {t : ℝ} (ht : 0 < t) {f : E → ℝ} (hf : Continuous f) :
    variance f (μ : Measure E) ≤ (2 + t * P) *
      ∫ c, variance f (compactPosterior μ hc c (t • ContinuousLinearMap.id ℝ E) : Measure E)
        ∂(gaussianParameterLaw (μ : Measure E) t) := by
  rw [gaussianPosterior_total_variance μ hc ht hf]
  have h := gaussianParameter_posterior_variance_le μ hc hρ hμ ht hf
  nlinarith

end BirkhoffMix.Localization
