module

public import BirkhoffMix.Concavity
import KlsLean

/-!
# An unconditional Cheeger bound for X4

This module is independent of the window estimates. It uses the proved
Bizeul–Klartag–Lehec theorem and the Buser comparison from kls-lean.
The logarithmic estimate uses only dimensions at least two. The stronger
uniform estimate below also covers dimensions zero and one.
-/

public section
noncomputable section

namespace BirkhoffMix

open MeasureTheory
open scoped ENNReal

private theorem cheeger_scale_le {x : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (h : x ^ 2 ≤ ENNReal.ofReal a) : x ≤ ENNReal.ofReal (Real.sqrt a) := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rwa [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ha]

section KLS

open FunctionalInequalities.KLS
open FunctionalInequalities.KLS.Isoperimetry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The KLS library takes its infimum on the affine support. Identity covariance
makes that support the entire space. On measurable sets the two boundary
conventions agree, including at mass zero and one. -/
private theorem inverseCheegerLE_of_inverseScale (ν : ProbabilityMeasure F)
    (hiso : Isotropic ν) {D : ℝ} (hD : 0 < D) (h : inverseScale ν ≤ ENNReal.ofReal D) :
    InverseCheegerLE (ν : Measure F) D := by
  rw [inverseScale, constant_eq_minkowskiConstant hiso.affineSupport_eq_top,
    ENNReal.inv_le_iff_inv_le] at h
  intro A hA
  rw [prob_compl_eq_one_sub hA, outerBoundaryMass_eq_liminf_sub hA]
  apply (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hD).ne' ENNReal.ofReal_ne_top).mp
  exact (mul_le_mul_left h _).trans (minkowskiConstant_mul_min_le ν hA)

/-- Uniform in the law, space and dimension. We use the formalized BKL
Poincaré bound and the log-concave Buser comparison. -/
theorem exists_universal_inverseCheeger :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, CheegerAdmissible n D := by
  obtain ⟨C, hC, hall⟩ := BKL.Localization.exists_isotropicBound.{0}
  have hp : 0 < Real.pi * (C : ℝ) := mul_pos Real.pi_pos hC
  refine ⟨Real.sqrt (Real.pi * C), Real.sqrt_pos_of_pos hp, ?_⟩
  intro n F _ _ _ _ _ μ _ hlc hiso _
  let ν : ProbabilityMeasure F := ⟨μ, inferInstance⟩
  have hlog : LogConcave ν := compact_interpolation_le hlc
  have hi : Isotropic ν :=
    isotropic_of_moments ν hiso.memLp_id hiso.mean_zero hiso.integral_inner_mul_inner
  apply inverseCheegerLE_of_inverseScale ν hi (Real.sqrt_pos_of_pos hp)
  apply cheeger_scale_le hp.le
  rw [ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_coe_nnreal]
  exact hlog.inverseScale_sq_le_pi_literature.trans
    (mul_le_mul_right (hall F ν hlog hi) _)

end KLS

/-- Ticket X4. The dimension in the logarithm is the dimension of the
intrinsic Euclidean space. No localization or comparison premise remains. -/
theorem isotropicCheegerBound : IsotropicCheegerBound := by
  obtain ⟨_, hp, hall⟩ := exists_universal_inverseCheeger
  exact isotropicCheegerBound_of_uniform hp hall

/-- The two independent assertions of ticket X4. -/
theorem concavity : LogConcaveToolbox ∧ IsotropicCheegerBound :=
  ⟨logConcaveToolbox, isotropicCheegerBound⟩

/-- Undo a scalar isotropic normalization for the original law. The factor σ
is the standard deviation in every unit direction of the intrinsic space. -/
theorem relativeUniform_cheeger_of_isotropicScale :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ) (a σ : ℝ), 0 < k → 0 < a → 0 < σ →
      IsIsotropicLaw ((relativeUniform k a).map (fun x => σ⁻¹ • x)) →
      InverseCheegerLE (relativeUniform k a) (D * σ) := by
  obtain ⟨D, hD, hall⟩ := exists_universal_inverseCheeger
  refine ⟨D, hD, fun k a σ hk ha hσ hi => ?_⟩
  let T := σ⁻¹ • ContinuousLinearMap.id ℝ (V k)
  have : IsProbabilityMeasure (relativeUniform k a) := relativeUniform_prob hk ha
  have : IsProbabilityMeasure ((relativeUniform k a).map T) := inferInstance
  apply InverseCheegerLE.of_div_scale hσ
  refine hall (d k) (V k) ((relativeUniform k a).map T) ?_ hi (finrank_V k)
  intro θ h₀ h₁
  exact (relativeUniform_hasPrekopaLeindler h₀ h₁).map T
    ⟨T.continuous.measurable, rfl⟩ (fun x y => by simp)

end BirkhoffMix
