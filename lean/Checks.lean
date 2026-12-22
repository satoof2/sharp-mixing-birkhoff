module
import BirkhoffMix

open BirkhoffMix

-- Theorem 3.1 and Corollaries 3.2 and 3.3.
#check Audit.continuous
#check Audit.continuous_step
#check Audit.continuous_ratio
#check Audit.standard_window

-- Theorems 7.1 and 7.2 and Proposition 7.3.
#check Audit.profile_sup
#check Audit.crossing
#check Audit.discrete
#check Iterated.first_passage
#check Iterated.diagonal_diverges

-- The library supplies the graph identification and the analytic estimates.
example : ∀ σ, Iterated.IteratedTime σ ∧ Iterated.IteratedProfile σ :=
  Audit.discrete

#print axioms BirkhoffMix.Audit.continuous
#print axioms BirkhoffMix.Audit.standard_window
#print axioms BirkhoffMix.Audit.profile_sup
#print axioms BirkhoffMix.Audit.crossing
#print axioms BirkhoffMix.Audit.discrete
#print axioms BirkhoffMix.Iterated.diagonal_diverges
