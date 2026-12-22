module
import BirkhoffMix.WindowBKL
import KlsLean

/-! The optional improved rate uses the formalized Bizeul–Klartag–Lehec result. -/
open BirkhoffMix Filter Asymptotics

example : DimensionFreeIsotropicPI := dimensionFreeIsotropicPI

example (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) (1/2)) :
    maxWindow unitHeatKernel a =O[atTop] (fun k : ℕ => 1 / ((k : ℝ) * Real.sqrt k)) :=
  windowBKL_unconditional a ha

example (σ : MixStart) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) (1/2)) :
    mixWindow unitHeatKernel σ a =O[atTop] (fun k : ℕ => 1 / ((k : ℝ) * Real.sqrt k)) :=
  windowBKL_start_unconditional σ a ha

#check FunctionalInequalities.KLS.BKL.Localization.exists_isotropicBound
#print axioms FunctionalInequalities.KLS.BKL.Localization.exists_isotropicBound
#check dimensionFreeIsotropicPI
#print axioms dimensionFreeIsotropicPI
#check windowBKL_bounds
#print axioms windowBKL_bounds
#check windowBKL_unconditional
#print axioms windowBKL_unconditional
#check windowBKL_start_unconditional
#print axioms windowBKL_start_unconditional
