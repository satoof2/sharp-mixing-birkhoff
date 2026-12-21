module
import BirkhoffMix
import BirkhoffMix.Concavity.KLS
import BirkhoffMix.WindowBKL

open BirkhoffMix

-- Check the continuous statement with the concrete kernels and Cheeger estimate.
#check mixing_cutoff isotropicCheegerBound
#check window unitHeatKernel_spec isotropicCheegerBound

-- The discrete theorem still needs the Sobolev graph identification.
example (hs : ∀ k ≥ 2, Unique.Resolution.sameGraph k) :
    ∀ σ, Iterated.IteratedTime σ ∧ Iterated.IteratedProfile σ :=
  Iterated.discrete_of_sameGraph infiniteDelmotte hs isotropicCheegerBound

#print axioms BirkhoffMix.mixing_cutoff
#print axioms BirkhoffMix.isotropicCheegerBound
#print axioms BirkhoffMix.window
#print axioms BirkhoffMix.uniformFiniteGaussianAndPHI
#print axioms BirkhoffMix.Iterated.discrete_of_sameGraph
#print axioms BirkhoffMix.obstruction
