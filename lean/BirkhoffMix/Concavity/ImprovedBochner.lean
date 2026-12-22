module

public import BirkhoffMix.Concavity.PosteriorVariance
public import FunctionalInequalities.Analysis.BakryEmery.Curvature
public import FunctionalInequalities.Poincare.SmoothTest.Linear

/-! Covariance-sensitive Bochner estimates on smooth compactly supported tests.
These are deterministic ingredients for the improved Lichnerowicz estimate. -/

@[expose] public section
noncomputable section

namespace BirkhoffMix.Localization

open MeasureTheory ProbabilityTheory FunctionalInequalities
open FunctionalInequalities.Analysis.BakryEmery
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Compact smooth tests meet all three smooth-test Poincaré obligations. -/
theorem compact_smooth_admissible (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Poincare.SmoothTest.Admissible μ f := by
  have hg := continuous_gradient_of_contDiff hf (by simp)
  have hgc := hasCompactSupport_gradient hfc
  refine ⟨hf, hf.continuous.memLp_of_hasCompactSupport hfc, ?_⟩
  have hcont : Continuous (fun x => ‖gradient f x‖ ^ 2) := hg.norm.pow 2
  exact hcont.integrable_of_hasCompactSupport
    (hgc.comp_left (g := fun v : E => ‖v‖ ^ 2) (by simp))

/-- The negative weighted Laplacian of a compact test has mean zero. -/
theorem integral_neg_weightedLaplacian_eq_zero (m : Measure E) [m.IsAddHaarMeasure]
    {μ : Measure E} {U f : E → ℝ} (hμ : μ = m.tilted (-U))
    (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ x, -weightedLaplacian U f x ∂μ) = 0 := by
  rw [hμ]
  have h := integral_inner_gradient_tilted m hU hf hfc (g := fun _ => (1 : ℝ)) contDiff_const
  simpa using h.symm

/-- Integration by parts identifies the mean gradient with covariance against
linear statistics of the negative weighted Laplacian. -/
theorem mean_gradient_inner_eq_covariance (m : Measure E) [m.IsAddHaarMeasure]
    {μ : Measure E} [IsProbabilityMeasure μ] {U f : E → ℝ}
    (hμ : μ = m.tilted (-U)) (hU : ContDiff ℝ 1 U)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hId : MemLp id 2 μ) (v : E) :
    ⟪∫ x, gradient f x ∂μ, v⟫ =
      covariance (fun x => -weightedLaplacian U f x) (fun x => ⟪v, x⟫) μ := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hgrad := (continuous_gradient_of_contDiff hf (by simp)).integrable_of_hasCompactSupport
    (hasCompactSupport_gradient hfc) (μ := μ)
  have hL2 : MemLp (fun x => -weightedLaplacian U f x) 2 μ :=
    (continuous_weightedLaplacian hU hf2).neg.memLp_of_hasCompactSupport
      (hasCompactSupport_weightedLaplacian U hfc).neg
  have hz := integral_neg_weightedLaplacian_eq_zero m hμ hU hf2 hfc
  have hv2 : MemLp (fun x => ⟪v, x⟫) 2 μ := hId.const_inner v
  rw [covariance_eq_sub hL2 hv2, hz, zero_mul, sub_zero]
  have hm : (∫ x, ⟪gradient f x, v⟫ ∂μ) = ⟪∫ x, gradient f x ∂μ, v⟫ := by
    simpa only [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ v).integral_comp_comm hgrad
  rw [← hm, hμ]
  have h := integral_inner_gradient_tilted m hU hf2 hfc
    (g := Poincare.SmoothTest.linear v) (innerSL ℝ v).contDiff
  simpa only [Poincare.SmoothTest.gradient_linear, Poincare.SmoothTest.linear_apply, Pi.mul_apply] using h

/-- Covariance controls the squared mean gradient through the generator norm. -/
theorem mean_gradient_sq_le_covariance_generator (m : Measure E) [m.IsAddHaarMeasure]
    {μ : Measure E} [IsProbabilityMeasure μ] {U f : E → ℝ}
    (hμ : μ = m.tilted (-U)) (hU : ContDiff ℝ 1 U)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hId : MemLp id 2 μ) :
    ‖∫ x, gradient f x ∂μ‖ ^ 2 ≤
      ‖Covariance.operator μ‖ * ∫ x, weightedLaplacian U f x ^ 2 ∂μ := by
  let g := ∫ x, gradient f x ∂μ
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hL2 : MemLp (fun x => -weightedLaplacian U f x) 2 μ :=
    (continuous_weightedLaplacian hU hf2).neg.memLp_of_hasCompactSupport
      (hasCompactSupport_weightedLaplacian U hfc).neg
  have h := covariance_inner_sq_le hId hL2 g
  rw [← mean_gradient_inner_eq_covariance m hμ hU hf hfc hId g,
    real_inner_self_eq_norm_sq] at h
  have hv : variance (fun x => -weightedLaplacian U f x) μ ≤
      ∫ x, weightedLaplacian U f x ^ 2 ∂μ := by
    simpa only [Pi.pow_apply, neg_sq] using variance_le_expectation_sq hL2.aestronglyMeasurable
  have hh := h.trans (mul_le_mul_of_nonneg_right hv
    (mul_nonneg (norm_nonneg _) (sq_nonneg _)))
  change ‖g‖ ^ 2 ≤ _
  by_cases hz : ‖g‖ ^ 2 = 0
  · rw [hz]
    exact mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  · have hp : 0 < ‖g‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    change (‖g‖ ^ 2) ^ 2 ≤ _ at hh
    nlinarith

/-- A directional derivative of a compact smooth test is again an admissible test. -/
theorem compact_directional_admissible (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (v : E) :
    Poincare.SmoothTest.Admissible μ (fun x => fderiv ℝ f x v) := by
  apply compact_smooth_admissible μ (contDiff_fderiv_apply hf (by simp) v)
  exact (hfc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The squared Hessian is the sum of the energies of coordinate derivatives. -/
theorem hessian_sq_eq_sum_gradient_derivative_sq {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    hessianSqStdBasis f x = ∑ i,
      ‖gradient (fun y => fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x‖ ^ 2 := by
  simp_rw [norm_gradient_sq_eq_sum, ← bilinearIteratedFDerivTwo_eq_fderiv_apply hf]
  rw [Finset.sum_comm]
  rfl

/-- Summing the coordinate Poincaré inequalities controls gradient fluctuations
by the integrated squared Hessian. -/
theorem gradient_fluctuation_le_hessian (μ : Measure E) [IsProbabilityMeasure μ]
    {P : ℝ} (hP : Poincare.SmoothTest.Holds μ P)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x, ‖gradient f x‖ ^ 2 ∂μ) - ‖∫ x, gradient f x ∂μ‖ ^ 2 ≤
      P * ∫ x, hessianSqStdBasis f x ∂μ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let d := fun i x => fderiv ℝ f x (b i)
  have hd i : Poincare.SmoothTest.Admissible μ (d i) := compact_directional_admissible μ hf hfc (b i)
  have hgrad := (continuous_gradient_of_contDiff hf (by simp)).integrable_of_hasCompactSupport
    (hasCompactSupport_gradient hfc) (μ := μ)
  have hmeans : ∑ i, (∫ x, d i x ∂μ) ^ 2 = ‖∫ x, gradient f x ∂μ‖ ^ 2 := by
    rw [← b.sum_sq_inner_left]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hm := (innerSL ℝ (b i)).integral_comp_comm hgrad
    simpa only [innerSL_apply_apply, real_inner_comm, inner_gradient_left] using hm
  have hsumvar : ∑ i, variance (d i) μ =
      (∫ x, ‖gradient f x‖ ^ 2 ∂μ) - ‖∫ x, gradient f x ∂μ‖ ^ 2 := by
    simp_rw [variance_eq_sub (hd _).memLp_two, Pi.pow_apply]
    rw [Finset.sum_sub_distrib, hmeans, ← integral_finsetSum Finset.univ (fun i _ => (hd i).memLp_two.integrable_sq)]
    simp only [norm_gradient_sq_eq_sum, d, b]
  have hsumenergy : ∑ i, Poincare.SmoothTest.energy μ (d i) =
      ∫ x, hessianSqStdBasis f x ∂μ := by
    simp only [Poincare.SmoothTest.energy]
    rw [← integral_finsetSum Finset.univ (fun i _ => (hd i).energy_integrable)]
    apply integral_congr_ae
    filter_upwards [] with x
    exact (hessian_sq_eq_sum_gradient_derivative_sq (hf.of_le (by simp)) x).symm
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hP.variance_le (hd i))
  rwa [hsumvar, ← Finset.mul_sum, hsumenergy] at h

/-- Strengthened compact-core Bochner inequality. It improves the curvature
coefficient from `ρ` to `(1+ρP)/(P+‖Cov μ‖)` using a valid Poincaré constant `P`. -/
theorem compact_improved_bochner (m : Measure E) [m.IsAddHaarMeasure]
    {μ : Measure E} [IsProbabilityMeasure μ] {U f : E → ℝ} {P ρ : ℝ}
    (hμ : μ = m.tilted (-U)) (hU : ContDiff ℝ 2 U)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hId : MemLp id 2 μ)
    (hP : Poincare.SmoothTest.Holds μ P)
    (hρ : ∀ x v, ρ * ‖v‖ ^ 2 ≤ bilinearIteratedFDerivTwo ℝ U x v v) :
    (1 + ρ * P) * (∫ x, ‖gradient f x‖ ^ 2 ∂μ) ≤
      (P + ‖Covariance.operator μ‖) * ∫ x, weightedLaplacian U f x ^ 2 ∂μ := by
  classical
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by simp)
  obtain ⟨hV, hJ, _⟩ := compact_ordinary_diffusion_coercivity m hU hf hfc
  rw [← hμ] at hV hJ
  have hH : Integrable (fun x => hessianSqStdBasis f x) μ := by
    simp_rw [hessian_sq_eq_sum_gradient_derivative_sq hf2]
    exact integrable_finsetSum _ (fun i _ => (compact_directional_admissible μ hf hfc
      (stdOrthonormalBasis ℝ E i)).energy_integrable)
  have hB : (∫ x, weightedLaplacian U f x ^ 2 ∂μ) =
      (∫ x, hessianSqStdBasis f x ∂μ) +
        ∫ x, bilinearIteratedFDerivTwo ℝ U x (gradient f x) (gradient f x) ∂μ := by
    rw [hμ, ← integral_gammaTwo_eq m hU hf3 hfc]
    simp_rw [gammaTwo_eq_hessianSqStdBasis_add hU hf3]
    exact integral_add (hμ ▸ hH) (hμ ▸ hV)
  have hcurv : ρ * (∫ x, ‖gradient f x‖ ^ 2 ∂μ) ≤
      ∫ x, bilinearIteratedFDerivTwo ℝ U x (gradient f x) (gradient f x) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((compact_smooth_admissible μ hf hfc).energy_integrable.const_mul ρ) hV
      (fun x => hρ x (gradient f x))
  have hfluct := gradient_fluctuation_le_hessian μ hP hf hfc
  have hmean := mean_gradient_sq_le_covariance_generator m hμ (hU.of_le (by norm_num)) hf hfc hId
  have hPB := congrArg (fun z : ℝ => P * z) hB
  have hPC := mul_le_mul_of_nonneg_left hcurv hP.constant_nonneg
  nlinarith

end BirkhoffMix.Localization
