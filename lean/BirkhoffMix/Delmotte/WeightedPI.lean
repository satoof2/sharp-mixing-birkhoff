module
public import BirkhoffMix.Delmotte.Volume

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

/-- The square of the radial cutoff in Proposition 2.2, on the closed ball. -/
def cutoffSq (x : V) (R : ℕ) (y : V) : ℝ :=
  (1 - (G.distance x y : ℝ) / R)^2

def cutoffMean (x : V) (R : ℕ) (f : V → ℝ) : ℝ :=
  (∑ y ∈ G.ball x R, G.mass y * G.cutoffSq x R y * f y) /
    ∑ y ∈ G.ball x R, G.mass y * G.cutoffSq x R y

def cutoffEnergy (x : V) (R : ℕ) (f : V → ℝ) : ℝ :=
  ∑ y ∈ G.ball x R, ∑ z ∈ G.ball x R,
    G.weight y z * min (G.cutoffSq x R y) (G.cutoffSq x R z) * (f z - f y)^2

def WeightedPI (C : ℝ) : Prop :=
  ∀ (x : V) (R : ℕ), 0 < R → ∀ f : V → ℝ,
    (∑ y ∈ G.ball x R, G.mass y * G.cutoffSq x R y * (f y - G.cutoffMean x R f)^2) ≤
      C * (R : ℝ)^2 * G.cutoffEnergy x R f

theorem cutoffMean_minimizes (x : V) (R : ℕ) (f : V → ℝ)
    (hx : 0 < G.weight x x) (a : ℝ) :
    (∑ y ∈ G.ball x R, G.mass y * G.cutoffSq x R y * (f y - G.cutoffMean x R f)^2) ≤
      ∑ y ∈ G.ball x R, G.mass y * G.cutoffSq x R y * (f y - a)^2 := by
  let w (y : V) := G.mass y * G.cutoffSq x R y
  let b := G.cutoffMean x R f
  have hn (y : V) : 0 ≤ w y := mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  have hp : 0 < ∑ y ∈ G.ball x R, w y := by
    apply Finset.sum_pos' (fun y _ ↦ hn y)
    refine ⟨x, by simp [distance], ?_⟩
    simpa [w, cutoffSq, distance] using G.mass_pos hx
  have hz : ∑ y ∈ G.ball x R, w y * (f y - b) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hp.ne').symm
  calc
    _ ≤ ∑ y ∈ G.ball x R, (w y * (f y - b)^2 + w y * (b - a)^2) :=
      Finset.sum_le_sum fun y _ ↦ le_add_of_nonneg_right (mul_nonneg (hn y) (sq_nonneg _))
    _ = ∑ y ∈ G.ball x R, (w y * (f y - b)^2 + w y * (b - a)^2 +
          2 * (b - a) * (w y * (f y - b))) := by
      conv_rhs => rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      unfold w
      ring

end BirkhoffMix.DelmotteGraph
