module
public import BirkhoffMix.Delmotte.Complete
public import BirkhoffMix.Transfer

public section
namespace BirkhoffMix

/-- Lemma 22.1 with the infinite-graph input to ticket 45f discharged.
The estimates hold simultaneously at all positive margins for each fixed k. -/
theorem uniformFiniteGaussianAndPHI : ∀ k : ℕ, 2 ≤ k → UniformFiniteGaussianAndPHI k :=
  transfer infiniteDelmotte

end BirkhoffMix
