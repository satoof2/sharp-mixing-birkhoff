module
public import BirkhoffMix.Matrix
public import BirkhoffMix.Distance
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Finset
open scoped Classical
variable {k n : ℕ}

@[ext] structure Table (k n : ℕ) where
  entry : Fin k → Fin k → ℤ
  nonneg : ∀ i j, 0 ≤ entry i j
  row : ∀ i, ∑ j, entry i j = n
  col : ∀ j, ∑ i, entry i j = n

lemma Table.le (x : Table k n) (i j : Fin k) : x.entry i j ≤ n :=
  (single_le_sum (f := x.entry i) (fun b _ => x.nonneg i b) (mem_univ j)).trans_eq (x.row i)

instance : Fintype (Table k n) :=
  Fintype.ofInjective (fun x : Table k n => fun i j =>
    (⟨(x.entry i j).toNat, by have := x.le i j; omega⟩ : Fin (n+1))) (by
      intro x y h
      ext i j
      have e := congrArg Fin.val (congrFun (congrFun h i) j)
      change (x.entry i j).toNat = (y.entry i j).toNat at e
      have := x.nonneg i j
      have := y.nonneg i j
      omega)

def vertex (k n : ℕ) : Table k n where
  entry i j := if i = j then n else 0
  nonneg i j := by split <;> simp
  row i := by simp
  col j := by simp

instance : Nonempty (Table k n) := ⟨vertex k n⟩

def embed (x : Table k n) : E k := WithLp.toLp 2 fun p => (x.entry p.1 p.2 : ℝ) / n

lemma embed_row (x : Table k n) (hn : 1 ≤ n) (i : Fin k) : rowSum (embed x) i = 1 := by
  change ∑ j, (x.entry i j : ℝ) / n = 1
  rw [← sum_div, ← Int.cast_sum, x.row, Int.cast_natCast, div_self (by positivity)]

lemma embed_col (x : Table k n) (hn : 1 ≤ n) (j : Fin k) : colSum (embed x) j = 1 := by
  change ∑ i, (x.entry i j : ℝ) / n = 1
  rw [← sum_div, ← Int.cast_sum, x.col, Int.cast_natCast, div_self (by positivity)]

/-- Increasing rows, ordered distinct columns. Swapping columns reverses the sign. -/
abbrev Proposal (k : ℕ) :=
  {r : Cell k // r.1 < r.2} × {c : Cell k // c.1 ≠ c.2}

lemma proposal_count (k : ℕ) : 2 * Fintype.card (Proposal k) = k^2 * (k-1)^2 := by
  have h : #{x : Cell k | x.1 ≠ x.2} = k * (k-1) := by
    rw [show univ.filter (fun x : Cell k => x.1 ≠ x.2) = (univ : Finset (Fin k)).offDiag by
      ext; simp, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub, mul_one]
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype, h,
    Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right,
    ← mul_assoc, Nat.mul_div_cancel' k.even_mul_pred_self.two_dvd]
  ring

def line (i j a : Fin k) : ℤ := (if a = i then 1 else 0) - (if a = j then 1 else 0)
def rect (i j l m a b : Fin k) := line i j a * line l m b
def delta (q : Proposal k) := rect q.1.val.1 q.1.val.2 q.2.val.1 q.2.val.2

lemma rect_swap (i j l m : Fin k) : rect j i m l = rect i j l m := by
  funext a b
  simp only [rect, line]
  ring

lemma delta_injective : Function.Injective (delta (k := k)) := by
  rintro ⟨⟨⟨i,j⟩,h⟩,⟨⟨l,m⟩,g⟩⟩ ⟨⟨⟨u,v⟩,h'⟩,⟨⟨s,t⟩,g'⟩⟩ e
  change i < j at h
  change u < v at h'
  change l ≠ m at g
  change s ≠ t at g'
  change rect i j l m = rect u v s t at e
  have A := congrFun (congrFun e i) l
  have B := congrFun (congrFun e j) m
  simp [rect, line, h.ne, h.ne', g, Ne.symm g] at A B
  have hi : i = u ∨ i = v := by by_contra! z; simp [z.1, z.2] at A
  have hj : j = u ∨ j = v := by by_contra! z; simp [z.1, z.2] at B
  obtain ⟨rfl,rfl⟩ : i = u ∧ j = v := by omega
  simp [h.ne, h.ne'] at A B
  have hl : l = s := by by_contra z; simp [z] at A; split at A <;> omega
  have hm : m = t := by by_contra z; simp [z] at B; split at B <;> omega
  subst s t
  rfl

def Move (x y : Table k n) : Prop := ∃ q : Proposal k, y.entry = x.entry + delta q

lemma Move.symm {x y : Table k n} : Move x y → Move y x := by
  rintro ⟨⟨r,⟨⟨l,m⟩,h⟩⟩,e⟩
  refine ⟨⟨r,⟨(m,l), Ne.symm h⟩⟩, ?_⟩
  rw [e]
  funext a b
  simp only [Pi.add_apply, delta, rect, line]
  ring

lemma no_loop (x : Table k n) : ¬ Move x x := by
  rintro ⟨⟨⟨⟨i,j⟩,h⟩,⟨⟨l,m⟩,g⟩⟩,e⟩
  change i < j at h
  change l ≠ m at g
  simpa [delta, rect, line, h.ne, g] using congrFun (congrFun e i) l

def graph (k n : ℕ) : SimpleGraph (Table k n) where
  Adj := Move
  symm := ⟨fun _ _ => Move.symm⟩
  loopless := ⟨no_loop⟩

lemma move_rect {x y : Table k n} {i j l m : Fin k} (h : i ≠ j) (g : l ≠ m)
    (e : y.entry = x.entry + rect i j l m) : Move x y := by
  rcases lt_or_gt_of_ne h with a | a
  · exact ⟨⟨⟨(i,j),a⟩,⟨(l,m),g⟩⟩, e⟩
  · exact ⟨⟨⟨(j,i),a⟩,⟨(m,l),g.symm⟩⟩, by simpa only [delta, rect_swap i j l m]⟩

lemma rect_legal (x : Table k n) {i j l m : Fin k} (h : i ≠ j) (g : l ≠ m)
    (a : 0 < x.entry i m) (b : 0 < x.entry j l) :
    ∃ y : Table k n, y.entry = x.entry + rect i j l m := by
  refine ⟨⟨_, ?_, ?_, ?_⟩, rfl⟩
  · intro u v
    simp only [Pi.add_apply, rect, line]
    have := x.nonneg u v
    split_ifs <;> simp_all only [sub_zero, zero_sub, mul_one, one_mul, neg_mul,
      mul_neg, neg_neg, zero_mul, mul_zero, add_zero] <;> grind
  · intro u
    simp only [Pi.add_apply, rect, sum_add_distrib, x.row, ← mul_sum]
    simp [line, sum_sub_distrib]
  · intro v
    simp only [Pi.add_apply, rect, sum_add_distrib, x.col, ← sum_mul]
    simp [line, sum_sub_distrib]

def diagSum (x : Table k n) := ∑ i, x.entry i i

private lemma improve (x : Table k n) (hx : x ≠ vertex k n) :
    ∃ y, Move x y ∧ diagSum x < diagSum y := by
  have off : ∃ i m, i ≠ m ∧ 0 < x.entry i m := by
    by_contra! h
    apply hx
    ext i j
    change x.entry i j = if i = j then (n : ℤ) else 0
    split
    · subst j
      have e := x.row i
      rw [sum_eq_single i (fun b _ hb =>
        le_antisymm (h i b hb.symm) (x.nonneg i b)) (by simp)] at e
      exact e
    · exact le_antisymm (h _ _ ‹_›) (x.nonneg _ _)
  obtain ⟨i,m,g,a⟩ := off
  have col : ∃ j, i ≠ j ∧ 0 < x.entry j i := by
    by_contra! h
    have e := x.col i
    rw [sum_eq_single i (fun b _ hb => le_antisymm (h b hb.symm) (x.nonneg b i))
      (by simp)] at e
    have r := x.row i
    rw [← sum_erase_add _ _ (mem_univ i)] at r
    have z := single_le_sum (f := x.entry i) (fun b _ => x.nonneg i b)
      (mem_erase.mpr ⟨g.symm, mem_univ m⟩)
    omega
  obtain ⟨j,h,b⟩ := col
  obtain ⟨y,e⟩ := rect_legal x h g a b
  refine ⟨y, move_rect h g e, ?_⟩
  unfold diagSum
  rw [e]
  apply sum_lt_sum
  · intro u _
    simp only [Pi.add_apply, rect, line]
    by_cases hu : u = i
    · subst u; simp [h,g]
    · simp [hu]; split_ifs <;> norm_num
  · exact ⟨i, mem_univ _, by simp [rect, line, h, g]⟩

theorem graph_connected (k n : ℕ) : (graph k n).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨vertex k n, fun x => ?_⟩
  let s := univ.filter fun y => (graph k n).Reachable x y
  obtain ⟨y,hy,hm⟩ := exists_max_image s diagSum
    ⟨x, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩⟩
  have r := (mem_filter.mp hy).2
  by_cases e : y = vertex k n
  · exact e ▸ r.symm
  obtain ⟨z,hz,lt⟩ := improve y e
  have adj : (graph k n).Adj y z := hz
  exact (lt.not_ge (hm z (mem_filter.mpr ⟨mem_univ _, r.trans adj.reachable⟩))).elim

def neighbors (x : Table k n) := univ.filter (Move x)

lemma degree_le (x : Table k n) : (neighbors x).card ≤ Fintype.card (Proposal k) := by
  have h (y : ↥(neighbors x)) : ∃ q, y.val.entry = x.entry + delta q :=
    (mem_filter.mp y.property).2
  choose f hf using h
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro y z e
  exact Subtype.ext (Table.ext (by rw [hf, hf, e]))

def p (k : ℕ) : ℝ := 1 / (2 * Fintype.card (Proposal k))

lemma p_formula (k : ℕ) : p k = 1 / ((k : ℝ)^2 * ((k-1 : ℕ) : ℝ)^2) := by
  unfold p
  congr 1
  exact_mod_cast proposal_count k

lemma p_three : p 3 = 1/36 := by norm_num [p_formula]

lemma p_pos (hk : 2 ≤ k) : 0 < p k := by
  rw [p_formula]
  have : 0 < k-1 := by omega
  positivity

lemma proposal_mass (hk : 2 ≤ k) : Fintype.card (Proposal k) * p k = 1/2 := by
  have h : 0 < Fintype.card (Proposal k) := by
    have h1 : 0 < k-1 := by omega
    have h2 : 0 < 2 * Fintype.card (Proposal k) := by rw [proposal_count]; positivity
    omega
  unfold p
  field_simp

/-- Each legal proposal has weight p. All remaining mass stays put. -/
def K (k n : ℕ) : Matrix (Table k n) (Table k n) ℝ :=
  Matrix.of fun x y => (if x = y then 1 - (neighbors x).card * p k else 0) +
    if Move x y then p k else 0

lemma K_diag (x : Table k n) : K k n x x = 1 - (neighbors x).card * p k := by
  simp [K, no_loop]

lemma K_reject (hk : 2 ≤ k) (x : Table k n) :
    K k n x x = 1/2 + (Fintype.card (Proposal k) - (neighbors x).card : ℕ) * p k := by
  rw [K_diag, Nat.cast_sub (degree_le x), sub_mul, proposal_mass hk]
  ring

lemma K_move {x y : Table k n} (h : Move x y) : K k n x y = p k := by
  have e : x ≠ y := by rintro rfl; exact no_loop _ h
  simp [K, e, h]

lemma K_sum (x : Table k n) : ∑ y, K k n x y = 1 := by
  simp only [K, Matrix.of_apply, sum_add_distrib, ← sum_filter (p := Move x)]
  simp [neighbors]

lemma K_symm (x y : Table k n) : K k n x y = K k n y x := by
  by_cases e : x = y
  · subst y; rfl
  have h : Move x y ↔ Move y x := ⟨Move.symm, Move.symm⟩
  simp [K, e, Ne.symm e, h]

def HalfLazy {α : Type*} (P : Matrix α α ℝ) := ∀ x, 1/2 ≤ P x x

lemma K_halfLazy (hk : 2 ≤ k) (n : ℕ) : HalfLazy (K k n) := by
  intro x
  rw [K_reject hk]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p_pos hk).le)

lemma K_nonneg (hk : 2 ≤ k) (x y : Table k n) : 0 ≤ K k n x y := by
  by_cases e : x = y
  · subst y; exact le_trans (by norm_num) (K_halfLazy hk n x)
  simp only [K, Matrix.of_apply, ite_eq_right e, zero_add]
  split
  · exact (p_pos hk).le
  · exact le_rfl

def uniformMass (_ : Table k n) : ℝ := (Fintype.card (Table k n) : ℝ)⁻¹

lemma uniform_sum (k n : ℕ) : ∑ x : Table k n, uniformMass x = 1 := by
  simp [uniformMass, Fintype.card_ne_zero]

def Reversible {α : Type*} (π : α → ℝ) (P : Matrix α α ℝ) :=
  ∀ x y, π x * P x y = π y * P y x

lemma K_reversible (k n : ℕ) : Reversible uniformMass (K k n) := by
  intro x y
  rw [K_symm x y]
  rfl

lemma K_stationary (y : Table k n) : ∑ x, uniformMass x * K k n x y = uniformMass y := by
  simp_rw [uniformMass, K_symm _ y, ← mul_sum, K_sum, mul_one]

def discTV (x : Table k n) (m : ℕ) : ℝ :=
  (∑ y, |(K k n ^ m) x y - uniformMass y|) / 2

def hitStep (f : ℕ → ℝ) (a : ℝ) (h : ∃ m, f m ≤ a) : ℕ := Nat.find h

lemma hitStep_spec (f : ℕ → ℝ) (a : ℝ) (h : ∃ m, f m ≤ a) :
    f (hitStep f a h) ≤ a := Nat.find_spec h

lemma hitStep_min (f : ℕ → ℝ) (a : ℝ) (h : ∃ m, f m ≤ a) {m : ℕ} (hm : f m ≤ a) :
    hitStep f a h ≤ m := Nat.find_min' h hm

lemma move_two {x y : Table 2 n} (h : Move x y) :
    y.entry = x.entry + rect 0 1 0 1 ∨ y.entry = x.entry + rect 0 1 1 0 := by
  obtain ⟨⟨⟨⟨i,j⟩,a⟩,⟨⟨l,m⟩,b⟩⟩,e⟩ := h
  change i < j at a
  change l ≠ m at b
  change y.entry = x.entry + rect i j l m at e
  obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by omega
  rcases (show l = 0 ∧ m = 1 ∨ l = 1 ∧ m = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl e
  · exact Or.inr e

/-- Both endpoints of the segment, with arbitrary positive margin. -/
lemma K_two_endpoint (hn : 1 ≤ n) (x : Table 2 n)
    (hx : x.entry 0 0 = 0 ∨ x.entry 0 0 = n) : K 2 n x x = 3/4 := by
  have r := x.row 0
  have s := x.row 1
  have c := x.col 0
  simp only [Fin.sum_univ_two] at r s c
  have deg : (neighbors x).card = 1 := by
    rw [card_eq_one]
    rcases hx with h | h
    · obtain ⟨y,e⟩ := rect_legal x (i := 0) (j := 1) (l := 0) (m := 1)
        (by decide) (by decide) (by omega) (by omega)
      refine ⟨y, ?_⟩
      ext z
      simp only [neighbors, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hz => ?_, by rintro rfl; exact move_rect (by decide) (by decide) e⟩
      rcases move_two hz with ez | ez
      · exact Table.ext (ez.trans e.symm)
      · have u := z.nonneg 0 0
        norm_num [ez, rect, line, h] at u
    · obtain ⟨y,e⟩ := rect_legal x (i := 0) (j := 1) (l := 1) (m := 0)
        (by decide) (by decide) (by omega) (by omega)
      refine ⟨y, ?_⟩
      ext z
      simp only [neighbors, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hz => ?_, by rintro rfl; exact move_rect (by decide) (by decide) e⟩
      rcases move_two hz with ez | ez
      · have u := z.nonneg 0 1
        norm_num [ez, rect, line, show x.entry 0 1 = 0 by omega] at u
      · exact Table.ext (ez.trans e.symm)
  rw [K_diag, deg, p_formula]
  norm_num


/-- Exactly the two cells with negative increments must be occupied. -/
def Legal (x : Table k n) (q : Proposal k) : Prop :=
  0 < x.entry q.1.val.1 q.2.val.2 ∧ 0 < x.entry q.1.val.2 q.2.val.1

lemma legal_iff (x : Table k n) (q : Proposal k) :
    Legal x q ↔ ∃ y : Table k n, y.entry = x.entry + delta q := by
  rcases q with ⟨⟨⟨i,j⟩,h⟩,⟨⟨l,m⟩,g⟩⟩
  change i < j at h
  change l ≠ m at g
  constructor
  · exact fun a => rect_legal x h.ne g a.1 a.2
  · rintro ⟨y,e⟩
    have a := y.nonneg i m
    have b := y.nonneg j l
    simp [e, delta, rect, line, h.ne, h.ne', g, g.symm] at a b
    change 0 < x.entry i m ∧ 0 < x.entry j l
    omega

lemma legal_count (x : Table k n) :
    (univ.filter (Legal x)).card = (neighbors x).card := by
  have h (q : Proposal k) (hq : q ∈ univ.filter (Legal x)) :=
    (legal_iff x q).mp (mem_filter.mp hq).2
  refine card_bij (fun q hq => (h q hq).choose) ?_ ?_ ?_
  · intro q hq
    exact mem_filter.mpr ⟨mem_univ _, q, (h q hq).choose_spec⟩
  · intro q hq r hr e
    apply delta_injective
    apply add_left_cancel (a := x.entry)
    rw [← (h q hq).choose_spec, ← (h r hr).choose_spec, e]
  · intro y hy
    obtain ⟨q,e⟩ := (mem_filter.mp hy).2
    have hq := mem_filter.mpr ⟨mem_univ q, (legal_iff x q).mpr ⟨y,e⟩⟩
    exact ⟨q,hq,Table.ext ((h q hq).choose_spec.trans e.symm)⟩

lemma K_hold (hk : 2 ≤ k) (x : Table k n) :
    K k n x x = 1/2 + (univ.filter fun q => ¬ Legal x q).card * p k := by
  have h := card_filter_add_card_filter_not (s := univ) (Legal x)
  rw [legal_count, card_univ] at h
  rw [K_reject hk, ← h, Nat.add_sub_cancel_left]

lemma K_pos_iff (hk : 2 ≤ k) (x y : Table k n) :
    0 < K k n x y ↔ x = y ∨ (graph k n).Adj x y := by
  change _ ↔ x = y ∨ Move x y
  by_cases e : x = y
  · subst y
    exact iff_of_true (lt_of_lt_of_le (by norm_num) (K_halfLazy hk n x)) (Or.inl rfl)
  by_cases h : Move x y
  · exact iff_of_true ((K_move h).symm ▸ p_pos hk) (Or.inr h)
  simp [K,e,h]

lemma embed_nonneg (x : Table k n) (a : Cell k) : 0 ≤ embed x a :=
  div_nonneg (by exact_mod_cast x.nonneg a.1 a.2) (Nat.cast_nonneg _)

lemma embed_injective (k : ℕ) (hn : 1 ≤ n) :
    Function.Injective (embed (k := k) (n := n)) := by
  intro x y e
  ext i j
  have h : (x.entry i j : ℝ) / n = (y.entry i j : ℝ) / n :=
    congrArg (fun z : E k => z (i,j)) e
  exact Int.cast_injective (α := ℝ) ((div_left_inj₀ (by positivity : (n : ℝ) ≠ 0)).mp h)

theorem walk_spec (hk : 2 ≤ k) (n : ℕ) :
    Reversible uniformMass (K k n) ∧ HalfLazy (K k n) ∧ (graph k n).Connected :=
  ⟨K_reversible k n, K_halfLazy hk n, graph_connected k n⟩

end BirkhoffMix
