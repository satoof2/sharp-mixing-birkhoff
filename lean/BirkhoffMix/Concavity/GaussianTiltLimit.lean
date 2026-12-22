module

public import BirkhoffMix.Concavity.ImprovedLichnerowicz
public import FunctionalInequalities.KLS.LogConcave.Density.GaussianSmoothing.Regular
public import FunctionalInequalities.KLS.LogConcave.Density.GaussianSmoothing.Approximation
public import FunctionalInequalities.Poincare.SmoothTest.WeakLimit

/-! Fixed Gaussian tilting preserves weak convergence and makes second moments
continuous. This passes the improved Lichnerowicz bound to nonsmooth densities. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology FunctionalInequalities
open FunctionalInequalities.KLS.LogConcave
open scoped RealInnerProductSpace ContDiff

namespace BirkhoffMix.Localization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Gaussian damping bounds a quadratic-growth test uniformly on the whole space. -/
theorem gaussian_weight_growth_bound {t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    {f : E → ℝ} (hf : ∀ x, ‖f x‖ ≤ K * (1 + ‖x‖ ^ 2)) (x : E) :
    ‖Real.exp (-(t / 2) * ‖x‖ ^ 2) * f x‖ ≤ K * (1 + 2 / t) := by
  let w := Real.exp (-(t / 2) * ‖x‖ ^ 2)
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos ht).le) (sq_nonneg _))
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t / 2 * ‖x‖ ^ 2)) hw
  have heq : Real.exp (t / 2 * ‖x‖ ^ 2) * w = 1 := by
    dsimp [w]
    rw [← Real.exp_add]
    rw [show t / 2 * ‖x‖ ^ 2 + -(t / 2) * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero]
  rw [heq] at he
  have hsq : w * ‖x‖ ^ 2 ≤ 2 / t := by
    apply (le_div_iff₀ ht).2
    nlinarith
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    w * ‖f x‖ ≤ w * (K * (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left (hf x) hw
    _ = K * (w + w * ‖x‖ ^ 2) := by ring
    _ ≤ K * (1 + 2 / t) := mul_le_mul_of_nonneg_left (add_le_add hw1 hsq) hK

/-- A quadratic-growth continuous test becomes bounded and continuous after damping. -/
def gaussian_weighted_test {t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    {f : E → ℝ} (hc : Continuous f) (hf : ∀ x, ‖f x‖ ≤ K * (1 + ‖x‖ ^ 2)) :
    BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.exp (-(t / 2) * ‖x‖ ^ 2) * f x) (by fun_prop)
    (K * (1 + 2 / t)) (gaussian_weight_growth_bound ht hK hf)

/-- Fixed Gaussian tilts have all second moments, even for priors without moments. -/
theorem fixed_gaussian_tilt_memLp_two (μ : ProbabilityMeasure E) {t : ℝ} (ht : 0 < t) :
    MemLp id 2 (Probability.quadraticTiltLaw μ t ht.le : Measure E) := by
  have hw : Integrable (fun x : E => Real.exp (-(t / 2) * ‖x‖ ^ 2)) (μ : Measure E) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos ht).le) (sq_nonneg _))
  apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
  change Integrable (fun x : E => ‖x‖ ^ 2)
    ((μ : Measure E).tilted (fun x => -(t / 2) * ‖x‖ ^ 2))
  apply (integrable_tilted_iff hw _).2
  let hb := gaussian_weighted_test ht (show (0 : ℝ) ≤ 1 by norm_num)
    (show Continuous (fun x : E => ‖x‖ ^ 2) by fun_prop)
    (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg ‖x‖])
  simpa only [smul_eq_mul, hb, gaussian_weighted_test,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
    ((integrable_const ‖hb‖ : Integrable (fun _ : E => ‖hb‖) (μ : Measure E)).mono' hb.continuous.aestronglyMeasurable
      (Eventually.of_forall hb.norm_coe_le_norm))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Under a fixed positive Gaussian tilt, expectations of continuous tests of
quadratic growth depend continuously on the prior in the weak topology. -/
theorem continuous_integral_fixed_gaussian_tilt {t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    {f : E → ℝ} (hc : Continuous f) (hf : ∀ x, ‖f x‖ ≤ K * (1 + ‖x‖ ^ 2)) :
    Continuous (fun μ : ProbabilityMeasure E =>
      ∫ x, f x ∂(Probability.quadraticTiltLaw μ t ht.le : Measure E)) := by
  let g := gaussian_weighted_test ht hK hc hf
  let w := gaussian_weighted_test ht (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_const : Continuous (fun _ : E => (1 : ℝ)))
    (fun x => by simp only [norm_one, one_mul]; nlinarith [sq_nonneg ‖x‖])
  have hZ := ProbabilityMeasure.continuous_integral_boundedContinuousFunction w
  have hI := ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have hZpos (μ : ProbabilityMeasure E) : 0 < ∫ x, w x ∂(μ : Measure E) := by
    have hi : Integrable (fun x : E => Real.exp (-(t / 2) * ‖x‖ ^ 2)) (μ : Measure E) := by
      simpa only [w, gaussian_weighted_test, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        mul_one] using ((integrable_const ‖w‖).mono' w.continuous.aestronglyMeasurable
          (Eventually.of_forall w.norm_coe_le_norm))
    simpa only [w, gaussian_weighted_test, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      mul_one] using integral_exp_pos hi
  have hnorm := hI.div hZ (fun μ => (hZpos μ).ne')
  convert hnorm using 1
  funext μ
  change (∫ x, f x ∂((μ : Measure E).tilted (fun x => -(t / 2) * ‖x‖ ^ 2))) = _
  rw [integral_tilted]
  simp only [g, w, gaussian_weighted_test, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    smul_eq_mul, mul_one, Pi.div_apply]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Fixed Gaussian tilting is a continuous map on probability laws. -/
theorem continuous_fixed_gaussian_tilt {t : ℝ} (ht : 0 < t) :
    Continuous (fun μ : ProbabilityMeasure E => Probability.quadraticTiltLaw μ t ht.le) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.2
  intro f
  exact continuous_integral_fixed_gaussian_tilt ht (norm_nonneg f) f.continuous
    (fun x => (f.norm_coe_le_norm x).trans (by nlinarith [sq_nonneg ‖x‖, norm_nonneg f]))

/-- Covariance depends continuously on the prior after a fixed positive Gaussian tilt. -/
theorem continuous_covariance_fixed_gaussian_tilt {t : ℝ} (ht : 0 < t) :
    Continuous (fun μ : ProbabilityMeasure E =>
      Covariance.operator (Probability.quadraticTiltLaw μ t ht.le : Measure E)) := by
  have hlinear (v : E) : Continuous (fun μ : ProbabilityMeasure E =>
      ∫ x, ⟪v, x⟫ ∂(Probability.quadraticTiltLaw μ t ht.le : Measure E)) := by
    apply continuous_integral_fixed_gaussian_tilt ht (norm_nonneg v) (by fun_prop)
    intro x
    calc
      ‖⟪v, x⟫‖ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (1 + ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x‖ - 1)]) (norm_nonneg _)
  have hprod (u v : E) : Continuous (fun μ : ProbabilityMeasure E =>
      ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂(Probability.quadraticTiltLaw μ t ht.le : Measure E)) := by
    apply continuous_integral_fixed_gaussian_tilt ht
      (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (by fun_prop)
    intro x
    rw [norm_mul]
    have h := mul_le_mul (norm_inner_le_norm (𝕜 := ℝ) u x) (norm_inner_le_norm (𝕜 := ℝ) v x)
      (norm_nonneg (⟪v, x⟫ : ℝ)) (mul_nonneg (norm_nonneg u) (norm_nonneg x))
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  have hscalar (u v : E) : Continuous (fun μ : ProbabilityMeasure E =>
      ⟪Covariance.operator (Probability.quadraticTiltLaw μ t ht.le : Measure E) u, v⟫) := by
    have h := (hprod u v).sub ((hlinear u).mul (hlinear v))
    convert h using 1
    funext μ
    have hm := fixed_gaussian_tilt_memLp_two μ ht
    have hu : MemLp (fun x => ⟪u, x⟫) 2
        (Probability.quadraticTiltLaw μ t ht.le : Measure E) := hm.const_inner u
    have hv : MemLp (fun x => ⟪v, x⟫) 2
        (Probability.quadraticTiltLaw μ t ht.le : Measure E) := hm.const_inner v
    rw [Covariance.operator_inner, covarianceBilin_apply_eq_cov hm, covariance_eq_sub hu hv]
    rfl
  apply continuous_clm_apply.2
  intro u
  let b := stdOrthonormalBasis ℝ E
  rw [b.toBasis.equivFunL.toHomeomorph.isInducing.continuous_iff]
  apply continuous_pi
  intro i
  change Continuous (fun μ : ProbabilityMeasure E =>
    b.toBasis.equivFun (Covariance.operator (Probability.quadraticTiltLaw μ t ht.le : Measure E) u) i)
  simpa only [Function.comp_apply, Module.Basis.equivFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    real_inner_comm] using hscalar u (b i)

/-- The improved bound for the quadratic tilt of any law with a Borell
log-concave density. No smoothness or compact support of the density is assumed. -/
theorem improved_quadratic_tilt_poincare (μ : ProbabilityMeasure E) {density : E → ℝ}
    (hdensity : KLS.IsBorellDensity (μ : Measure E) volume density)
    {t : ℝ} (ht : 0 < t) :
    Poincare.SmoothTest.Holds (Probability.quadraticTiltLaw μ t ht.le : Measure E)
      (Real.sqrt (‖Covariance.operator
        (Probability.quadraticTiltLaw μ t ht.le : Measure E)‖ / t)) := by
  let μn (n : ℕ) := GaussianSmoothing.smoothedProbabilityLaw μ ((n : ℝ) + 1) (by positivity)
  let νn (n : ℕ) := Probability.quadraticTiltLaw (μn n) t ht.le
  let ν := Probability.quadraticTiltLaw μ t ht.le
  have hweak : Tendsto νn atTop (𝓝 ν) :=
    (continuous_fixed_gaussian_tilt ht).continuousAt.tendsto.comp
      (GaussianSmoothing.smoothedProbabilityLaw_tendsto hdensity)
  have hcov : Tendsto (fun n => Covariance.operator (νn n : Measure E)) atTop
      (𝓝 (Covariance.operator (ν : Measure E))) :=
    (continuous_covariance_fixed_gaussian_tilt ht).continuousAt.tendsto.comp
      (GaussianSmoothing.smoothedProbabilityLaw_tendsto hdensity)
  have hcoeff : Tendsto
      (fun n => Real.sqrt (‖Covariance.operator (νn n : Measure E)‖ / t)) atTop
      (𝓝 (Real.sqrt (‖Covariance.operator (ν : Measure E)‖ / t))) :=
    (hcov.norm.div_const t).sqrt
  have hn (n : ℕ) : Poincare.SmoothTest.Holds (νn n : Measure E)
      (Real.sqrt (‖Covariance.operator (νn n : Measure E)‖ / t)) := by
    have hreg := GaussianSmoothing.regularPotential_quadraticPotential
      hdensity (show 0 < (n : ℝ) + 1 by positivity) ht
    apply improved_smoothTest_holds_sqrt_of_eq_tilted
      (W := GaussianSmoothing.quadraticPotential density ((n : ℝ) + 1) t)
    · exact GaussianSmoothing.quadraticTilt_smoothedLaw_eq_tilted hdensity (by positivity) t
    · exact hreg.temperate.1.of_le (by simp)
    · exact ht
    · exact hreg.lower
  apply Poincare.SmoothTest.Holds.of_compactSupport (Real.sqrt_nonneg _)
  intro f hf hfc
  exact Poincare.SmoothTest.variance_le_mul_energy_of_tendsto hweak hcoeff
    hf.smooth' hfc (fun n => (hn n).variance_le (compact_smooth_admissible _ hf.smooth' hfc))

end BirkhoffMix.Localization
