import BirkhoffMix.Concavity.ImprovedPosterior
import Lean

/- Declaration-body audit. Legacy imports deliberately load private proof bodies.
Run with `lake env lean scripts/PosteriorVarianceAudit.lean`. A forbidden path is a failure. -/
open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut failed := false
  -- Cache only adjacency lists; every root still receives a fresh closure traversal.
  let mut dependencies : NameMap (List Name) := {}
  for root in #[`BirkhoffMix.Localization.variance_inner_le_covariance_norm,
      `BirkhoffMix.Localization.covariance_inner_sq_le,
      `BirkhoffMix.Localization.posterior_directional_derivative_sq_le,
      `BirkhoffMix.Localization.posterior_gradient_sq_le,
      `BirkhoffMix.Localization.posterior_variance_le_of_bound,
      `BirkhoffMix.Localization.posterior_gradient_sq_le_of_bounds,
      `BirkhoffMix.Localization.posterior_expectation_admissible,
      `BirkhoffMix.Localization.posterior_variance_integrable,
      `BirkhoffMix.Localization.posterior_expectation_variance_le,
      `BirkhoffMix.Localization.posterior_expectation_variance_le_of_covariance_bound,
      `BirkhoffMix.Localization.gaussianParameterLaw_probability,
      `BirkhoffMix.Localization.gaussianParameterLaw_eq_map,
      `BirkhoffMix.Localization.gaussianParameterLaw_poincare,
      `BirkhoffMix.Localization.compactPosterior_eq_gaussianTilt,
      `BirkhoffMix.Localization.gaussianPosterior_variance_inner_le,
      `BirkhoffMix.Localization.gaussianPosterior_gradient_sq_le,
      `BirkhoffMix.Localization.gaussianParameter_posterior_variance_le,
      `BirkhoffMix.Localization.gaussianNoise_eq_scaled,
      `BirkhoffMix.Localization.gaussianNoise_map_add,
      `BirkhoffMix.Localization.integral_gaussianLikelihood,
      `BirkhoffMix.Localization.integrable_gaussianLikelihood,
      `BirkhoffMix.Localization.gaussianParameterLaw_eq_withDensity,
      `BirkhoffMix.Localization.integrable_gaussianLikelihood_mul,
      `BirkhoffMix.Localization.integral_gaussianPosterior_expectation,
      `BirkhoffMix.Localization.gaussianPosterior_total_variance,
      `BirkhoffMix.Localization.gaussian_variance_transfer,
      `BirkhoffMix.Localization.compact_smooth_admissible,
      `BirkhoffMix.Localization.integral_neg_weightedLaplacian_eq_zero,
      `BirkhoffMix.Localization.mean_gradient_inner_eq_covariance,
      `BirkhoffMix.Localization.mean_gradient_sq_le_covariance_generator,
      `BirkhoffMix.Localization.compact_directional_admissible,
      `BirkhoffMix.Localization.hessian_sq_eq_sum_gradient_derivative_sq,
      `BirkhoffMix.Localization.gradient_fluctuation_le_hessian,
      `BirkhoffMix.Localization.compact_improved_bochner,
      `BirkhoffMix.Localization.improved_bochner_toLp,
      `BirkhoffMix.Localization.improved_bochner_domain,
      `BirkhoffMix.Localization.norm_center_sq_sub_le_of_generator_curvature,
      `BirkhoffMix.Localization.norm_center_sq_le_inv_of_generator_curvature,
      `BirkhoffMix.Localization.smoothTest_holds_of_generator_curvature,
      `BirkhoffMix.Localization.improved_poincare_step,
      `BirkhoffMix.Localization.improved_smoothTest_holds_sqrt_of_eq_tilted,
      `BirkhoffMix.Localization.gaussian_weight_growth_bound,
      `BirkhoffMix.Localization.gaussian_weighted_test,
      `BirkhoffMix.Localization.fixed_gaussian_tilt_memLp_two,
      `BirkhoffMix.Localization.continuous_integral_fixed_gaussian_tilt,
      `BirkhoffMix.Localization.continuous_fixed_gaussian_tilt,
      `BirkhoffMix.Localization.continuous_covariance_fixed_gaussian_tilt,
      `BirkhoffMix.Localization.improved_quadratic_tilt_poincare,
      `BirkhoffMix.Localization.gaussianPosterior_improved_poincare,
      `BirkhoffMix.Localization.gaussianPosterior_variance_le_improved,
      `BirkhoffMix.Localization.gaussianPosterior_covariance_norm_le,
      `BirkhoffMix.Localization.gaussianPosterior_improved_coefficient_integrable,
      `BirkhoffMix.Localization.gaussian_variance_transfer_improved] do
    for forbidden in #[`FunctionalInequalities.KLS.BKL, `BirkhoffMix.WindowBKL] do
      let mut queue : Array (Name × List Name) := #[(root, [root])]
      let mut seen : NameSet := {}
      let mut index := 0
      let mut found := false
      let mut missing := 0
      while index < queue.size && !found do
        let (name, path) := queue[index]!
        index := index + 1
        if seen.contains name then continue
        seen := seen.insert name
        let owner := match env.getModuleIdxFor? name with
          | some i => env.header.moduleNames[i.toNat]!
          | none => env.header.mainModule
        if forbidden.isPrefixOf name || forbidden.isPrefixOf owner then
          logInfo m!"FORBIDDEN_PATH {root}: {path.reverse}"
          found := true
          failed := true
          continue
        match env.find? name with
        | none => missing := missing + 1
        | some ci =>
          if ci.isTheorem && (ci.value? (allowOpaque := true)).isNone then
            missing := missing + 1
          let deps ← match dependencies.find? name with
            | some ds => pure ds
            | none => do
              let ds := ci.getUsedConstantsAsSet.toList
              dependencies := dependencies.insert name ds
              pure ds
          for dep in deps do
            if !seen.contains dep then queue := queue.push (dep, dep :: path)
      logInfo m!"DEPENDENCY_RESULT root={root} forbidden={forbidden} found={found} visited={seen.size} unresolved={missing}"
      if missing > 0 then failed := true
  if failed then throwError "Posterior variance independence audit failed; see paths/unresolved counts above"

#check BirkhoffMix.Localization.gaussian_variance_transfer

#print axioms BirkhoffMix.Localization.variance_inner_le_covariance_norm

#print axioms BirkhoffMix.Localization.covariance_inner_sq_le

#print axioms BirkhoffMix.Localization.posterior_directional_derivative_sq_le

#print axioms BirkhoffMix.Localization.posterior_gradient_sq_le

#print axioms BirkhoffMix.Localization.posterior_variance_le_of_bound

#print axioms BirkhoffMix.Localization.posterior_gradient_sq_le_of_bounds

#print axioms BirkhoffMix.Localization.posterior_expectation_admissible

#print axioms BirkhoffMix.Localization.posterior_variance_integrable

#print axioms BirkhoffMix.Localization.posterior_expectation_variance_le

#print axioms BirkhoffMix.Localization.posterior_expectation_variance_le_of_covariance_bound

#print axioms BirkhoffMix.Localization.gaussianParameterLaw_probability

#print axioms BirkhoffMix.Localization.gaussianParameterLaw_eq_map

#print axioms BirkhoffMix.Localization.gaussianParameterLaw_poincare

#print axioms BirkhoffMix.Localization.compactPosterior_eq_gaussianTilt

#print axioms BirkhoffMix.Localization.gaussianPosterior_variance_inner_le

#print axioms BirkhoffMix.Localization.gaussianPosterior_gradient_sq_le

#print axioms BirkhoffMix.Localization.gaussianParameter_posterior_variance_le

#print axioms BirkhoffMix.Localization.gaussianNoise_eq_scaled

#print axioms BirkhoffMix.Localization.gaussianNoise_map_add

#print axioms BirkhoffMix.Localization.integral_gaussianLikelihood

#print axioms BirkhoffMix.Localization.integrable_gaussianLikelihood

#print axioms BirkhoffMix.Localization.gaussianParameterLaw_eq_withDensity

#print axioms BirkhoffMix.Localization.integrable_gaussianLikelihood_mul

#print axioms BirkhoffMix.Localization.integral_gaussianPosterior_expectation

#print axioms BirkhoffMix.Localization.gaussianPosterior_total_variance

#print axioms BirkhoffMix.Localization.gaussian_variance_transfer

#check BirkhoffMix.Localization.improved_smoothTest_holds_sqrt_of_eq_tilted
#check BirkhoffMix.Localization.improved_quadratic_tilt_poincare
#check BirkhoffMix.Localization.gaussian_variance_transfer_improved

#print axioms BirkhoffMix.Localization.compact_smooth_admissible
#print axioms BirkhoffMix.Localization.integral_neg_weightedLaplacian_eq_zero
#print axioms BirkhoffMix.Localization.mean_gradient_inner_eq_covariance
#print axioms BirkhoffMix.Localization.mean_gradient_sq_le_covariance_generator
#print axioms BirkhoffMix.Localization.compact_directional_admissible
#print axioms BirkhoffMix.Localization.hessian_sq_eq_sum_gradient_derivative_sq
#print axioms BirkhoffMix.Localization.gradient_fluctuation_le_hessian
#print axioms BirkhoffMix.Localization.compact_improved_bochner
#print axioms BirkhoffMix.Localization.improved_bochner_toLp
#print axioms BirkhoffMix.Localization.improved_bochner_domain
#print axioms BirkhoffMix.Localization.norm_center_sq_sub_le_of_generator_curvature
#print axioms BirkhoffMix.Localization.norm_center_sq_le_inv_of_generator_curvature
#print axioms BirkhoffMix.Localization.smoothTest_holds_of_generator_curvature
#print axioms BirkhoffMix.Localization.improved_poincare_step
#print axioms BirkhoffMix.Localization.improved_smoothTest_holds_sqrt_of_eq_tilted
#print axioms BirkhoffMix.Localization.gaussian_weight_growth_bound
#print axioms BirkhoffMix.Localization.gaussian_weighted_test
#print axioms BirkhoffMix.Localization.fixed_gaussian_tilt_memLp_two
#print axioms BirkhoffMix.Localization.continuous_integral_fixed_gaussian_tilt
#print axioms BirkhoffMix.Localization.continuous_fixed_gaussian_tilt
#print axioms BirkhoffMix.Localization.continuous_covariance_fixed_gaussian_tilt
#print axioms BirkhoffMix.Localization.improved_quadratic_tilt_poincare
#print axioms BirkhoffMix.Localization.gaussianPosterior_improved_poincare
#print axioms BirkhoffMix.Localization.gaussianPosterior_variance_le_improved
#print axioms BirkhoffMix.Localization.gaussianPosterior_covariance_norm_le
#print axioms BirkhoffMix.Localization.gaussianPosterior_improved_coefficient_integrable
#print axioms BirkhoffMix.Localization.gaussian_variance_transfer_improved
