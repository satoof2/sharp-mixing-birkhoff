module
public import BirkhoffMix.ProductWalk

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Finset
open scoped Classical

variable {k n : ℕ}

/-- The equation is imposed only inside the cylinder. Its one-step spatial
extension carries the sign condition but no additional equation. -/
def FiniteLocalSolution (x : Table k n) (r s e : ℝ) (u : ℤ → Table k n → ℝ) : Prop :=
  (∀ (t : ℤ) (y : Table k n), s ≤ (t : ℝ) → (t : ℝ) ≤ e →
    ((graph k n).dist x y : ℝ) ≤ r + 1 → 0 ≤ u t y) ∧
  (∀ (t : ℤ) (y : Table k n), s ≤ (t : ℝ) → ((t + 1 : ℤ) : ℝ) ≤ e →
    ((graph k n).dist x y : ℝ) ≤ r →
    u (t + 1) y = ∑ z, K k n y z * u t z)

/-- Pairwise discrete parabolic Harnack inequality with integer comparison times. -/
def TablePHI (k n : ℕ) (a : CylinderRatios) (C : ℝ) : Prop :=
  ∀ (x : Table k n) (r s : ℝ) (u : ℤ → Table k n → ℝ), 0 < r →
    FiniteLocalSolution x r s (s + a.t₄ * r ^ 2) u →
    ∀ (tEarly tLate : ℤ) (xEarly xLate : Table k n),
      s + a.t₁ * r ^ 2 ≤ (tEarly : ℝ) → (tEarly : ℝ) ≤ s + a.t₂ * r ^ 2 →
      s + a.t₃ * r ^ 2 ≤ (tLate : ℝ) → (tLate : ℝ) ≤ s + a.t₄ * r ^ 2 →
      ((graph k n).dist x xEarly : ℝ) ≤ a.θ * r →
      ((graph k n).dist x xLate : ℝ) ≤ a.θ * r →
      ((graph k n).dist xEarly xLate : ℤ) ≤ tLate - tEarly →
      u tEarly xEarly ≤ C * u tLate xLate

def ProductPHI (k : ℕ) : Prop :=
  ∃ hk : 2 ≤ k, ∀ a : CylinderRatios, a.Valid →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → PHI (liftFamily hk n) a C

def FinitePHI (k : ℕ) : Prop :=
  ∀ a : CylinderRatios, a.Valid →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → TablePHI k n a C

namespace HarnackDown

def lift (u : ℤ → Table k n → ℝ) (t : ℤ) (y : LiftVertex k n) := u t y.1

lemma distance_zero (hk : 2 ≤ k) (x y : Table k n) :
    (liftFamily hk n).distance (x,0) (y,0) = (graph k n).dist x y := by
  simp [lift_distance]

lemma mem_zero (hk : 2 ≤ k) {x y : Table k n} {r : ℝ} :
    (y,0) ∈ (liftFamily hk n).ball (x,0) r ↔ ((graph k n).dist x y : ℝ) ≤ r := by
  rw [DelmotteGraph.mem_ball, distance_zero]

lemma project_ball (hk : 2 ≤ k) {x : Table k n} {y : LiftVertex k n} {r : ℝ}
    (hy : y ∈ (liftFamily hk n).ball (x,0) r) :
    ((graph k n).dist x y.1 : ℝ) ≤ r := by
  rw [DelmotteGraph.mem_ball, lift_distance, Nat.cast_max] at hy
  exact (max_le_iff.mp hy).1

/-- At every height the lifted update is the original finite update. -/
lemma update (hk : 2 ≤ k) (y : LiftVertex k n) (u : ℤ → Table k n → ℝ) (t : ℤ) :
    ∑ z ∈ (liftFamily hk n).neighbors y, (liftFamily hk n).weight y z * lift u t z =
      ∑ z, K k n y.1 z * u t z := by
  change ∑ z ∈ (liftFamily hk n).neighbors y, liftWeight y z * lift u t z = _
  rw [lift_sum hk y (lift u t)]
  refine sum_congr rfl fun z _ => ?_
  simp only [liftWeight, lift, ← sum_mul, ← mul_sum, L_sum, mul_one]

theorem local_iff (hk : 2 ≤ k) {x : Table k n} {r s e : ℝ} {u : ℤ → Table k n → ℝ} :
    (liftFamily hk n).LocalSolution (x,0) r s e (lift u) ↔
      FiniteLocalSolution x r s e u := by
  constructor
  · intro h
    refine ⟨fun t y ht he hy => h.1 t (y,0) ht he ((mem_zero hk).mpr hy), ?_⟩
    intro t y ht he hy
    have H := h.2 t (y,0) ht he ((mem_zero hk).mpr hy)
    rw [lift_mass, one_mul, update] at H
    exact H
  · intro h
    refine ⟨fun t y ht he hy => h.1 t y.1 ht he (project_ball hk hy), ?_⟩
    intro t y ht he hy
    rw [lift_mass, one_mul, update]
    exact h.2 t y.1 ht he (project_ball hk hy)

/-- The same constant works at each margin and for the same time bands. -/
theorem table_phi (hk : 2 ≤ k) {a : CylinderRatios} {C : ℝ}
    (h : PHI (liftFamily hk n) a C) : TablePHI k n a C := by
  intro x r s u hr hu t₁ t₂ y z h₁ h₂ h₃ h₄ hy hz hgap
  exact h (x,0) r s (lift u) hr ((local_iff hk).mpr hu) t₁ t₂ (y,0) (z,0)
    h₁ h₂ h₃ h₄ ((mem_zero hk).mpr hy) ((mem_zero hk).mpr hz)
    (by rw [distance_zero]; exact hgap)

end HarnackDown

theorem harnack_down (h : ProductPHI k) : FinitePHI k := by
  obtain ⟨hk,h⟩ := h
  intro a ha
  obtain ⟨C,hC,hphi⟩ := h a ha
  exact ⟨C,hC,fun n hn => HarnackDown.table_phi hk (hphi n hn)⟩

end BirkhoffMix
