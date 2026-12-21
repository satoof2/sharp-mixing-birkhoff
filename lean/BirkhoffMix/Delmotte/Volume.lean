module
public import BirkhoffMix.Delmotte
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Ball comparison, packing and finite covers

Only volume doubling and, for packing, positive vertex masses through positive
loops are used. No Poincaré inequality or ellipticity constant is needed.
The closed-ball convention requires strict separation. All radii are real;
iteration and comparison begin at any positive radius, not only at `1/2`.
-/

@[expose] public section
noncomputable section
namespace BirkhoffMix
open scoped BigOperators Classical

namespace DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

lemma ball_mono {x : V} {r R : ℝ} (h : r ≤ R) : G.ball x r ⊆ G.ball x R :=
  fun _ hz ↦ G.mem_ball.mpr ((G.mem_ball.mp hz).trans h)

lemma ball_subset_shift (x y : V) (R : ℝ) :
    G.ball y R ⊆ G.ball x (R + G.distance x y) := by
  intro z hz
  have ht : (G.distance x z : ℝ) ≤ G.distance x y + (G.distance y z : ℝ) := by
    exact_mod_cast G.connected_graph.dist_triangle (u := x) (v := y) (w := z)
  exact G.mem_ball.mpr (by linarith [G.mem_ball.mp hz])

lemma volume_nonneg (x : V) (r : ℝ) : 0 ≤ G.volume x r :=
  Finset.sum_nonneg fun z _ ↦ G.mass_nonneg z

lemma volume_mono {x : V} {r R : ℝ} (h : r ≤ R) : G.volume x r ≤ G.volume x R :=
  Finset.sum_le_sum_of_subset_of_nonneg (G.ball_mono h) (fun z _ _ ↦ G.mass_nonneg z)

lemma volume_shift (x y : V) (R : ℝ) :
    G.volume y R ≤ G.volume x (R + G.distance x y) :=
  Finset.sum_le_sum_of_subset_of_nonneg (G.ball_subset_shift x y R)
    (fun z _ _ ↦ G.mass_nonneg z)

namespace Doubling
variable {G} {D : ℝ} (h : G.Doubling D)
include h

/-- Iteration starts at every positive real radius, including radii below one. -/
theorem volume_iterate (hD : 0 ≤ D) (x : V) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    G.volume x (2 ^ k * r) ≤ D ^ k * G.volume x r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ' D, mul_assoc]
    exact (h x _ (by positivity)).trans (mul_le_mul_of_nonneg_left ih hD)

theorem volume_compare_dyadic (hD : 0 ≤ D) (x y : V) {r R : ℝ}
    (hr : 0 < r) (k : ℕ) (hk : R + G.distance x y ≤ 2 ^ k * r) :
    G.volume y R ≤ D ^ k * G.volume x r :=
  (G.volume_shift x y R).trans ((G.volume_mono hk).trans (h.volume_iterate hD x hr k))

/-- An integer growth exponent suffices; its only requirement is `D ≤ 2^n`. -/
theorem volume_compare (hD : 0 ≤ D) {n : ℕ} (hn : D ≤ (2 : ℝ) ^ n)
    (x y : V) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    G.volume y R ≤ (2 : ℝ) ^ n *
      (1 + (R + G.distance x y) / r) ^ n * G.volume x r := by
  let a : ℝ := 1 + (R + G.distance x y) / r
  have ha : 1 ≤ a := by
    dsimp [a]
    have : 0 ≤ (R + G.distance x y) / r := by positivity
    linarith
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ha (by norm_num : (1 : ℝ) < 2)
  have hrad : R + G.distance x y ≤ 2 ^ (k + 1) * r := by
    have : (R + G.distance x y) / r < 2 ^ (k + 1) := by dsimp [a] at hk'; linarith
    exact (div_lt_iff₀ hr).mp this |>.le
  apply (h.volume_compare_dyadic hD x y hr (k + 1) hrad).trans
  apply mul_le_mul_of_nonneg_right _ (G.volume_nonneg x r)
  calc
    D ^ (k + 1) ≤ ((2 : ℝ) ^ n) ^ (k + 1) := pow_le_pow_left₀ hD hn _
    _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n := by
      rw [← pow_mul, Nat.mul_comm n (k + 1), pow_mul, pow_succ', mul_pow]
    _ ≤ (2 : ℝ) ^ n * a ^ n := by gcongr

omit h in
/-- Constants are selected from `D` before the graph and vertices. -/
theorem uniform_volume_compare (D : ℝ) (hD : 0 ≤ D) :
    ∃ n : ℕ, ∀ {V : Type*} (G : DelmotteGraph V), G.Doubling D →
      ∀ (x y : V) (r R : ℝ), 0 < r → 0 ≤ R →
        G.volume y R ≤ (2 : ℝ) ^ n *
          (1 + (R + G.distance x y) / r) ^ n * G.volume x r := by
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near (le_max_left 1 D)
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨n + 1, fun G h x y r R hr hR ↦
    h.volume_compare hD ((le_max_right 1 D).trans hn.le) x y hr hR⟩

end Doubling

/-- Strict separation is appropriate for the closed graph balls used here. -/
def Separated (S : Finset V) (r : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < (G.distance x y : ℝ)

lemma Separated.disjoint_balls {S : Finset V} {r : ℝ} (hs : G.Separated S (2 * r)) :
    Set.PairwiseDisjoint (↑S) (fun x ↦ G.ball x r) := by
  intro x hx y hy hxy
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have ht : (G.distance x y : ℝ) ≤ G.distance x z + (G.distance y z : ℝ) := by
    have := G.connected_graph.dist_triangle (u := x) (v := z) (w := y)
    simpa only [distance, G.graph.dist_comm (u := z) (v := y), Nat.cast_add] using
      (show (G.distance x y : ℝ) ≤ (G.distance x z + G.distance z y : ℕ) by
        exact_mod_cast this)
  linarith [hs x hx y hy hxy, G.mem_ball.mp hz, G.mem_ball.mp hz']

/-- Greedy maximal separation in a finite set gives a cover at the same radius. -/
theorem exists_separated_cover (S : Finset V) {r : ℝ} (hr : 0 ≤ r) :
    ∃ T ⊆ S, G.Separated T r ∧ ∀ x ∈ S, ∃ y ∈ T, x ∈ G.ball y r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [Separated], by simp⟩
  | @insert a S ha ih =>
    obtain ⟨T, hTS, hsep, hcover⟩ := ih
    by_cases hac : ∃ y ∈ T, a ∈ G.ball y r
    · exact ⟨T, hTS.trans (Finset.subset_insert _ _), hsep, fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hac
        · exact hcover x hx⟩
    · refine ⟨insert a T, Finset.insert_subset_insert a hTS, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hx | hx <;>
          rcases Finset.mem_insert.mp hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · subst x
          have hh : ¬ a ∈ G.ball y r := fun hh ↦ hac ⟨y, hy, hh⟩
          simpa only [mem_ball, not_le, distance, G.graph.dist_comm (u := y) (v := a)] using hh
        · subst y
          have hh : ¬ a ∈ G.ball x r := fun hh ↦ hac ⟨x, hx, hh⟩
          simpa only [mem_ball, not_le] using hh
        · exact hsep x hx y hy hxy
      · intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst x
          exact ⟨a, Finset.mem_insert_self _ _, G.mem_ball.mpr (by simpa [distance] using hr)⟩
        · obtain ⟨y, hy, hxy⟩ := hcover x hx
          exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩

namespace Doubling
variable {G} {D : ℝ} (h : G.Doubling D)
include h

/-- Packing bound: compare every disjoint small ball with their common ambient ball. -/
theorem separated_card_le (hD : 0 ≤ D) (hloop : ∀ x, 0 < G.weight x x)
    {x : V} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) {S : Finset V}
    (hS : S ⊆ G.ball x R) (hsep : G.Separated S (2 * r))
    (k : ℕ) (hk : 2 * R + r ≤ 2 ^ k * r) : (S.card : ℝ) ≤ D ^ k := by
  have hsum : (∑ y ∈ S, G.volume y r) ≤ G.volume x (R + r) := by
    simp only [volume]
    rw [← Finset.sum_biUnion (hsep.disjoint_balls G)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z _ _ ↦ G.mass_nonneg z)
    intro z hz
    obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz
    have hz' := G.ball_subset_shift x y r hz
    exact G.ball_mono (by linarith [G.mem_ball.mp (hS hy)]) hz'
  have hcompare : ∀ y ∈ S, G.volume x (R + r) ≤ D ^ k * G.volume y r := by
    intro y hy
    apply h.volume_compare_dyadic hD y x hr k
    have hd := G.mem_ball.mp (hS hy)
    have he : G.distance y x = G.distance x y := G.graph.dist_comm
    rw [he]
    linarith
  have hbound : (S.card : ℝ) * G.volume x (R + r) ≤
      D ^ k * G.volume x (R + r) := by
    calc
      _ = ∑ _y ∈ S, G.volume x (R + r) := by simp
      _ ≤ ∑ y ∈ S, D ^ k * G.volume y r := Finset.sum_le_sum hcompare
      _ = D ^ k * ∑ y ∈ S, G.volume y r := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (pow_nonneg hD _)
  exact (mul_le_mul_iff_of_pos_right (G.volume_pos (by positivity) (hloop x))).mp hbound

/-- A separated family has uniformly bounded overlap, regardless of its size. -/
theorem overlap_le (hD : 0 ≤ D) (hloop : ∀ x, 0 < G.weight x x)
    {S : Finset V} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hsep : G.Separated S r) (k : ℕ) (hk : 4 * L + 1 ≤ (2 : ℝ) ^ k) (z : V) :
    ((S.filter fun y ↦ z ∈ G.ball y (L * r)).card : ℝ) ≤ D ^ k := by
  apply h.separated_card_le hD hloop (x := z) (R := L * r) (r := r / 2)
    (by positivity) (by positivity) (k := k)
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    simpa only [mem_ball, distance, G.graph.dist_comm (u := y) (v := z)] using hy'
  · intro x hx y hy hxy
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
  · nlinarith [mul_le_mul_of_nonneg_right hk hr.le]

/-- A finite ball admits a separated cover with quantitative size and overlap.
The same centers can be used for any enlargement factor in `overlap_le`. -/
theorem exists_ball_cover (hD : 0 ≤ D) (hloop : ∀ x, 0 < G.weight x x)
    (x : V) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (k : ℕ) (hk : 4 * R + r ≤ 2 ^ k * r) :
    ∃ T ⊆ G.ball x R, G.Separated T r ∧
      (∀ y ∈ G.ball x R, ∃ z ∈ T, y ∈ G.ball z r) ∧
      (T.card : ℝ) ≤ D ^ k ∧
      ∀ z, ((T.filter fun y ↦ z ∈ G.ball y r).card : ℝ) ≤ D ^ 3 := by
  obtain ⟨T, hT, hsep, hcover⟩ := G.exists_separated_cover (G.ball x R) hr.le
  refine ⟨T, hT, hsep, hcover, ?_, ?_⟩
  · apply h.separated_card_le hD hloop hR (show 0 < r / 2 by positivity) hT
      (by convert hsep using 1; ring) k
    linarith
  · intro z
    simpa using h.overlap_le hD hloop hr (show (0 : ℝ) ≤ 1 by norm_num)
      hsep 3 (by norm_num) z

/-- Uniform half-radius covering, valid even when the balls are singletons. -/
theorem exists_half_radius_cover (hD : 0 ≤ D) (hloop : ∀ x, 0 < G.weight x x)
    (x : V) {R : ℝ} (hR : 0 < R) :
    ∃ T ⊆ G.ball x R, G.Separated T (R / 2) ∧
      (∀ y ∈ G.ball x R, ∃ z ∈ T, y ∈ G.ball z (R / 2)) ∧
      (T.card : ℝ) ≤ D ^ 4 ∧
      ∀ z, ((T.filter fun y ↦ z ∈ G.ball y (R / 2)).card : ℝ) ≤ D ^ 3 := by
  apply h.exists_ball_cover hD hloop x hR.le (by positivity) 4
  norm_num
  linarith

end Doubling
end DelmotteGraph
end BirkhoffMix
