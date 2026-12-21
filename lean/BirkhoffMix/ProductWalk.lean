module
public import BirkhoffMix.Walk
public import BirkhoffMix.Delmotte
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Finset
open scoped Classical
variable {k n : ℕ}

abbrev LiftVertex (k n : ℕ) := Table k n × ℤ

def L (i j : ℤ) : ℝ :=
  if i = j then 1/2 else if (i-j).natAbs ≤ 1 then 1/4 else 0

def heightRow (i : ℤ) : Finset ℤ := {i-1, i, i+1}

lemma mem_heightRow (i j : ℤ) : j ∈ heightRow i ↔ (i-j).natAbs ≤ 1 := by
  simp only [heightRow, mem_insert, mem_singleton]
  omega

lemma L_sum (i : ℤ) : ∑ j ∈ heightRow i, L i j = 1 := by
  rw [heightRow, sum_insert (by simp; omega), sum_insert (by simp), sum_singleton]
  norm_num [L, show i ≠ i-1 by omega, show i ≠ i+1 by omega]

def liftWeight (x y : LiftVertex k n) := K k n x.1 y.1 * L x.2 y.2

lemma liftWeight_symm (x y : LiftVertex k n) : liftWeight x y = liftWeight y x := by
  unfold liftWeight L
  rw [K_symm, show (x.2-y.2).natAbs = (y.2-x.2).natAbs by omega]
  by_cases e : x.2 = y.2
  · simp [e]
  · simp [e, Ne.symm e]

lemma liftWeight_pos (hk : 2 ≤ k) (x y : LiftVertex k n) :
    0 < liftWeight x y ↔ (x.1 = y.1 ∨ (graph k n).Adj x.1 y.1) ∧
      (x.2-y.2).natAbs ≤ 1 := by
  rw [← K_pos_iff hk]
  unfold liftWeight L
  split_ifs with h g
  · simp [h]
  · simp [g]
  · simp [g]

private def positiveGraph (k n : ℕ) : SimpleGraph (LiftVertex k n) :=
  SimpleGraph.fromRel fun x y => 0 < liftWeight x y

private lemma shorten (m : ℕ) (x y : Table k n) (h : (graph k n).dist x y ≤ m+1) :
    ∃ z, (x = z ∨ (graph k n).Adj x z) ∧ (graph k n).dist z y ≤ m := by
  obtain ⟨w, hw⟩ := (graph_connected k n).exists_walk_length_eq_dist x y
  cases w with
  | nil => exact ⟨x, Or.inl rfl, by simp⟩
  | @cons _ z _ e w =>
    refine ⟨z, Or.inr e, (SimpleGraph.dist_le w).trans ?_⟩
    simp only [SimpleGraph.Walk.length_cons] at hw
    omega

private lemma liftWalk (hk : 2 ≤ k) (m : ℕ) (x y : LiftVertex k n)
    (h : (graph k n).dist x.1 y.1 ≤ m) (g : (x.2-y.2).natAbs ≤ m) :
    ∃ w : (positiveGraph k n).Walk x y, w.length ≤ m := by
  induction m generalizing x with
  | zero =>
    have e := (graph_connected k n).dist_eq_zero_iff.mp (Nat.le_zero.mp h)
    have : x = y := Prod.ext e (by omega)
    subst y
    exact ⟨.nil, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz, hd⟩ := shorten m _ _ h
    let i := if x.2 < y.2 then x.2+1 else if x.2 = y.2 then x.2 else x.2-1
    have hi : (x.2-i).natAbs ≤ 1 ∧ (i-y.2).natAbs ≤ m := by
      unfold i
      split_ifs <;> omega
    obtain ⟨w,hw⟩ := ih (z,i) hd hi.2
    by_cases e : x = (z,i)
    · rw [e]
      exact ⟨w, hw.trans (Nat.le_succ _)⟩
    have a : (positiveGraph k n).Adj x (z,i) :=
      ⟨e, Or.inl ((liftWeight_pos hk _ _).mpr ⟨hz,hi.1⟩)⟩
    exact ⟨w.cons a, by simpa using hw⟩

def liftFamily (hk : 2 ≤ k) (n : ℕ) : DelmotteGraph (LiftVertex k n) where
  weight := liftWeight
  weight_nonneg x y := mul_nonneg (K_nonneg hk _ _) (by unfold L; split_ifs <;> norm_num)
  weight_symm := liftWeight_symm
  finite_row x := by
    apply (univ ×ˢ heightRow x.2 : Finset (LiftVertex k n)).finite_toSet.subset
    intro y hy
    exact mem_product.mpr ⟨mem_univ _, (mem_heightRow _ _).mpr ((liftWeight_pos hk x y).mp hy).2⟩
  connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨(vertex k n,0), fun y => ?_⟩
    obtain ⟨w,_⟩ := liftWalk hk (max ((graph k n).dist (vertex k n) y.1) (0-y.2).natAbs)
      (vertex k n,0) y (le_max_left _ _) (le_max_right _ _)
    exact ⟨w⟩


lemma lift_distance (hk : 2 ≤ k) (x y : LiftVertex k n) :
    (liftFamily hk n).distance x y =
      max ((graph k n).dist x.1 y.1) (x.2-y.2).natAbs := by
  apply le_antisymm
  · obtain ⟨w,hw⟩ := liftWalk hk _ x y (le_max_left _ _) (le_max_right _ _)
    exact (SimpleGraph.dist_le w).trans hw
  obtain ⟨w,hw⟩ := (liftFamily hk n).connected_graph.exists_walk_length_eq_dist x y
  unfold DelmotteGraph.distance
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | @cons x z y e w ih =>
    obtain ⟨a,b⟩ := (liftWeight_pos hk x z).mp (((liftFamily hk n).adj_iff.mp e).2)
    have d : (graph k n).dist x.1 z.1 ≤ 1 := by
      rcases a with a|a
      · simp [a]
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr a).le
    have t := (graph_connected k n).dist_triangle (u := x.1) (v := z.1) (w := y.1)
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma lift_simultaneous (hk : 2 ≤ k) {x y : Table k n} (h : Move x y) (i : ℤ) :
    (liftFamily hk n).distance (x,i) (y,i+1) = 1 := by
  rw [lift_distance]
  have e : (graph k n).dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  simp [e]

def heightBall (i : ℤ) (r : ℝ) := Icc (i - (⌊r⌋₊ : ℤ)) (i + (⌊r⌋₊ : ℤ))

lemma heightBall_card (i : ℤ) (r : ℝ) : (heightBall i r).card = 2 * ⌊r⌋₊ + 1 := by
  rw [heightBall, Int.card_Icc]
  omega

lemma lift_ball (hk : 2 ≤ k) (x : LiftVertex k n) (r : ℝ) :
    (liftFamily hk n).ball x r =
      (univ.filter fun y => ((graph k n).dist x.1 y : ℝ) ≤ r) ×ˢ heightBall x.2 r := by
  ext y
  simp only [DelmotteGraph.mem_ball, lift_distance, Nat.cast_max, max_le_iff,
    mem_product, mem_filter, mem_univ, true_and, heightBall, mem_Icc]
  by_cases hr : 0 ≤ r
  · rw [← Nat.le_floor_iff hr (n := (x.2-y.2).natAbs)]
    exact and_congr_right fun _ => by omega
  · simp [not_le.mpr (lt_of_not_ge hr |>.trans_le (Nat.cast_nonneg ((graph k n).dist x.1 y.1)))]

lemma lift_sum (hk : 2 ≤ k) (x : LiftVertex k n) (f : LiftVertex k n → ℝ) :
    ∑ y ∈ (liftFamily hk n).neighbors x, liftWeight x y * f y =
      ∑ z, ∑ i ∈ heightRow x.2, liftWeight x (z,i) * f (z,i) := by
  rw [← sum_product']
  apply sum_subset
  · intro y hy
    exact mem_product.mpr ⟨mem_univ _, (mem_heightRow _ _).mpr
      ((liftWeight_pos hk x y).mp ((liftFamily hk n).mem_neighbors.mp hy)).2⟩
  intro y _ hy
  have e := le_of_not_gt (mt (liftFamily hk n).mem_neighbors.mpr hy)
  exact mul_eq_zero.mpr (Or.inl (le_antisymm e ((liftFamily hk n).weight_nonneg x y)))

@[simp] lemma lift_mass (hk : 2 ≤ k) (x : LiftVertex k n) : (liftFamily hk n).mass x = 1 := by
  have h := lift_sum hk x (fun _ => 1)
  simp only [mul_one, liftWeight, ← mul_sum, L_sum, K_sum] at h
  exact h

lemma lift_elliptic (hk : 2 ≤ k) (n : ℕ) : (liftFamily hk n).Elliptic (p k / 4) := by
  intro x y h
  obtain ⟨a,b⟩ := (liftWeight_pos hk x y).mp h
  have hp : p k ≤ 1/2 := by
    have hc : 1 ≤ (Fintype.card (Proposal k) : ℝ) := by
      have hn : Fintype.card (Proposal k) ≠ 0 := by
        intro e
        have := proposal_mass hk
        simp [e] at this
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith [proposal_mass hk, p_pos hk]
  have ha : p k ≤ K k n x.1 y.1 := by
    rcases a with a|a
    · rw [a]
      exact hp.trans (K_halfLazy hk n _)
    exact (K_move a).ge
  have hb : 1/4 ≤ L x.2 y.2 := by
    unfold L
    split_ifs <;> norm_num
  rw [lift_mass, mul_one, div_eq_mul_one_div]
  exact mul_le_mul ha hb (by norm_num) (K_nonneg hk _ _)

lemma lift_loops (hk : 2 ≤ k) (n : ℕ) : (liftFamily hk n).LoopLower (p k / 4) := by
  intro x
  have h := (liftWeight_pos hk x x).mpr ⟨Or.inl rfl, by simp⟩
  exact ⟨h, lift_elliptic hk n x x h⟩

lemma lift_degree (hk : 2 ≤ k) (x : LiftVertex k n) :
    ((liftFamily hk n).neighbors x).card ≤ (Fintype.card (Proposal k) + 1) * 3 := by
  have h : (liftFamily hk n).neighbors x ⊆ insert x.1 (neighbors x.1) ×ˢ heightRow x.2 := by
    intro y hy
    obtain ⟨a,b⟩ := (liftWeight_pos hk x y).mp ((liftFamily hk n).mem_neighbors.mp hy)
    refine mem_product.mpr ⟨mem_insert.mpr ?_, (mem_heightRow _ _).mpr b⟩
    exact a.imp Eq.symm (fun e => mem_filter.mpr ⟨mem_univ _,e⟩)
  apply (card_le_card h).trans
  rw [card_product]
  apply Nat.mul_le_mul ((card_insert_le _ _).trans (Nat.add_le_add_right (degree_le _) 1))
  unfold heightRow
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (by simp)) 1)

lemma lift_infinite (k n : ℕ) : Infinite (LiftVertex k n) :=
  Infinite.of_injective (fun i : ℤ => (vertex k n,i)) (fun _ _ h => congrArg Prod.snd h)

lemma lift_countable (k n : ℕ) : Countable (LiftVertex k n) := inferInstance

def LPower : ℕ → ℤ → ℤ → ℝ
  | 0, i, j => if i = j then 1 else 0
  | m+1, i, j => ∑ z ∈ heightRow i, L i z * LPower m z j

lemma LPower_sum (m : ℕ) (i : ℤ) : HasSum (LPower m i) 1 := by
  induction m generalizing i with
  | zero =>
    change HasSum (fun j => if i = j then (1 : ℝ) else 0) 1
    simpa only [eq_comm] using (hasSum_ite_eq i (1 : ℝ))
  | succ m ih =>
    have h : HasSum (fun j => ∑ z ∈ heightRow i, L i z * LPower m z j)
        (∑ z ∈ heightRow i, L i z * 1) :=
      hasSum_sum fun z _ => (ih z).mul_left _
    change HasSum (fun j => ∑ z ∈ heightRow i, L i z * LPower m z j) 1
    simpa only [mul_one, L_sum] using h

lemma lift_power (hk : 2 ≤ k) (m : ℕ) (x y : LiftVertex k n) :
    (liftFamily hk n).power m x y = (K k n ^ m) x.1 y.1 * LPower m x.2 y.2 := by
  induction m generalizing x with
  | zero =>
    simp [DelmotteGraph.power, pow_zero, Matrix.one_apply, LPower, Prod.ext_iff,
      mul_ite, ite_and]
    split_ifs <;> rfl
  | succ m ih =>
    rw [DelmotteGraph.power, pow_succ', Matrix.mul_apply, LPower]
    simp only [DelmotteGraph.transition, lift_mass, div_one]
    change ∑ z ∈ (liftFamily hk n).neighbors x, liftWeight x z *
      (liftFamily hk n).power m z y = _
    rw [lift_sum hk x (fun z => (liftFamily hk n).power m z y), sum_mul]
    apply sum_congr rfl
    intro z _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih]
    exact mul_mul_mul_comm _ _ _ _

lemma lift_marginal (hk : 2 ≤ k) (m : ℕ) (x : LiftVertex k n) (y : Table k n) :
    HasSum (fun j : ℤ => (liftFamily hk n).power m x (y,j)) ((K k n ^ m) x.1 y) := by
  simp only [lift_power]
  simpa only [mul_one] using (LPower_sum m x.2).mul_left ((K k n ^ m) x.1 y)

end BirkhoffMix
