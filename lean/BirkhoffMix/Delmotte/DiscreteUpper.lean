module
public import BirkhoffMix.Delmotte.LazyComparison

@[expose] public section
noncomputable section
namespace BirkhoffMix

universe u
variable {V : Type u} {G : DelmotteGraph V} {D P α C c : ℝ}

/-- The continuous estimate uses the source volume already. At integer times
the holding comparison changes only its prefactor. -/
theorem InfiniteGraphHyp.discrete_upper (h : InfiniteGraphHyp G D P α)
    (hα : 0 < α) (hc : ContinuousGaussianUpper G G.poisson C c) :
    GaussianUpper G (Real.exp (1 - 2 * Real.log (α / 2)) * C) c := by
  intro m x y hm hd
  have hu := hc m x y (by exact_mod_cast hm) (by exact_mod_cast hd)
  refine (h.power_le_poisson hα m x y).trans
    ((mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq ?_)
  ring

/-- Extend the upper estimate to all distances by finite propagation. -/
theorem GaussianUpper.all_distances (hu : GaussianUpper G C c) (hC : 0 ≤ C)
    (m : ℕ) (x y : V) (hm : 0 < m) :
    G.power m x y ≤ C * G.mass y / G.volume x (Real.sqrt m) *
      Real.exp (-c * ((G.distance x y : ℝ) ^ 2 / m)) := by
  rcases le_or_gt (G.distance x y) m with hd | hd
  · exact hu m x y hm hd
  rw [G.power_eq_zero_of_lt_distance hd]
  exact mul_nonneg (div_nonneg (mul_nonneg hC (G.mass_nonneg y))
    (Finset.sum_nonneg fun z _ ↦ G.mass_nonneg z)) (Real.exp_pos _).le

theorem uniform_discrete_upper (hα : 0 < α) (hC : 0 < C) (hc : 0 < c)
    (hu : ∀ (W : Type u) (F : DelmotteGraph W), InfiniteGraphHyp F D P α →
      ContinuousGaussianUpper F F.poisson C c) :
    ∃ A : ℝ, 0 < A ∧ 0 < c ∧ ∀ (W : Type u) (F : DelmotteGraph W),
      InfiniteGraphHyp F D P α → GaussianUpper F A c :=
  ⟨Real.exp (1 - 2 * Real.log (α / 2)) * C, mul_pos (Real.exp_pos _) hC, hc,
    fun W F h ↦ h.discrete_upper hα (hu W F h)⟩

end BirkhoffMix
