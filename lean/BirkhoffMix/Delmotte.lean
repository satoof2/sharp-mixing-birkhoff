module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Discrete Delmotte input for the infinite product

The conventions below follow Delmotte (1999), §§1.1–1.3. The quantitative
analytic implication of Theorems 3.8 and 3.10 is represented by the explicit
input `InfiniteDelmotte` for ticket 45f. Finite-graph transfer belongs to 45d–45f.
-/

@[expose] public section

noncomputable section

namespace BirkhoffMix

open scoped BigOperators Classical

universe u

/-- Locally finite symmetric weights. Positive diagonal weights are represented
in the rows even though the associated simple graph omits loops. -/
structure DelmotteGraph (V : Type*) where
  weight : V → V → ℝ
  weight_nonneg : ∀ x y, 0 ≤ weight x y
  weight_symm : ∀ x y, weight x y = weight y x
  finite_row : ∀ x, {y | 0 < weight x y}.Finite
  connected : (SimpleGraph.fromRel (fun x y ↦ 0 < weight x y)).Connected

namespace DelmotteGraph

variable {V : Type*} (G : DelmotteGraph V)

/-- The graph of positive off-diagonal weights, used to compute distance. -/
def graph : SimpleGraph V := SimpleGraph.fromRel (fun x y ↦ 0 < G.weight x y)

lemma connected_graph : G.graph.Connected := G.connected

lemma adj_iff {x y : V} : G.graph.Adj x y ↔ x ≠ y ∧ 0 < G.weight x y := by
  simp [graph, SimpleGraph.fromRel, G.weight_symm y x]

def neighbors (x : V) : Finset V := (G.finite_row x).toFinset

@[simp]
lemma mem_neighbors {x y : V} : y ∈ G.neighbors x ↔ 0 < G.weight x y := by
  simp [neighbors]

def mass (x : V) : ℝ := ∑ y ∈ G.neighbors x, G.weight x y

lemma mass_nonneg (x : V) : 0 ≤ G.mass x :=
  Finset.sum_nonneg (fun y _ ↦ G.weight_nonneg x y)

lemma mass_pos {x : V} (hloop : 0 < G.weight x x) : 0 < G.mass x :=
  lt_of_lt_of_le hloop <| Finset.single_le_sum
    (fun y _ ↦ G.weight_nonneg x y) (G.mem_neighbors.mpr hloop)

def distance (x y : V) : ℕ := G.graph.dist x y

lemma distance_le_one {x y : V} (h : y ∈ G.neighbors x) : G.distance x y ≤ 1 := by
  by_cases hxy : x = y
  · subst y
    simp [distance]
  · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr
      (G.adj_iff.mpr ⟨hxy, G.mem_neighbors.mp h⟩))

private lemma finite_natBall (n : ℕ) (x : V) :
    {y | G.distance x y ≤ n}.Finite := by
  induction n generalizing x with
  | zero =>
    apply (Set.finite_singleton x).subset
    intro y hy
    exact ((G.connected_graph.dist_eq_zero_iff).mp (Nat.le_zero.mp hy)).symm
  | succ n ih =>
    apply ((Set.finite_singleton x).union <|
      (G.finite_row x).biUnion (t := fun z ↦ {y | G.distance z y ≤ n})
        (fun z _ ↦ ih z)).subset
    intro y hy
    obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist x y
    cases p with
    | nil => exact Or.inl rfl
    | cons hxz q =>
      rename_i z
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨z, (G.adj_iff.mp hxz).2, ?_⟩)
      apply (SimpleGraph.dist_le q).trans
      exact Nat.le_of_succ_le_succ (hp.trans_le hy)

lemma finite_ball (x : V) (r : ℝ) : {y | (G.distance x y : ℝ) ≤ r}.Finite :=
  (G.finite_natBall ⌊r⌋₊ x).subset (fun _ hy ↦ Nat.le_floor hy)

def ball (x : V) (r : ℝ) : Finset V := (G.finite_ball x r).toFinset

@[simp]
lemma mem_ball {x y : V} {r : ℝ} : y ∈ G.ball x r ↔ (G.distance x y : ℝ) ≤ r := by
  simp [ball]

lemma neighbor_mem_ball_add_one {x y z : V} {r : ℝ}
    (hy : y ∈ G.ball x r) (hz : z ∈ G.neighbors y) : z ∈ G.ball x (r + 1) := by
  have htri : G.distance x z ≤ G.distance x y + G.distance y z :=
    G.connected_graph.dist_triangle
  have hdist : (G.distance x z : ℝ) ≤ (G.distance x y : ℝ) + G.distance y z := by
    exact_mod_cast htri
  have hstep : (G.distance y z : ℝ) ≤ 1 := by
    exact_mod_cast G.distance_le_one hz
  exact G.mem_ball.mpr (hdist.trans (add_le_add (G.mem_ball.mp hy) hstep))

/-- A shortest walk between two points of the half-radius ball stays in the
solution ball. This is useful at small radii in the discrete-time comparison. -/
lemma shortest_walk_mem_ball {x y z : V} {r : ℝ} {p : G.graph.Walk y z}
    (hy : y ∈ G.ball x (r / 2)) (hz : z ∈ G.ball x (r / 2))
    (hp : p.length = G.distance y z) {w : V} (hw : w ∈ p.support) :
    w ∈ G.ball x r := by
  obtain ⟨q, q', rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hw
  have hlength : q.length + q'.length = G.distance y z := by
    simpa only [SimpleGraph.Walk.length_append] using hp
  have hyz : G.distance y z ≤ G.distance x y + G.distance x z := by
    unfold distance
    rw [G.graph.dist_comm (u := x) (v := y)]
    exact G.connected_graph.dist_triangle
  have hleft : G.distance x w ≤ G.distance x y + q.length :=
    (G.connected_graph.dist_triangle (u := x) (v := y) (w := w)).trans
      (Nat.add_le_add_left (SimpleGraph.dist_le q) _)
  have hright : G.distance x w ≤ G.distance x z + q'.length := by
    have hdist := SimpleGraph.dist_le q'.reverse
    rw [SimpleGraph.Walk.length_reverse] at hdist
    exact (G.connected_graph.dist_triangle (u := x) (v := z) (w := w)).trans
      (Nat.add_le_add_left hdist _)
  have hsum : G.distance x w + G.distance x w ≤
      (G.distance x y + G.distance x z) + (G.distance x y + G.distance x z) := by omega
  have hsumReal : (G.distance x w : ℝ) + G.distance x w ≤
      ((G.distance x y : ℝ) + G.distance x z) + (G.distance x y + G.distance x z) := by
    exact_mod_cast hsum
  exact G.mem_ball.mpr (by linarith [G.mem_ball.mp hy, G.mem_ball.mp hz])

def volume (x : V) (r : ℝ) : ℝ := ∑ y ∈ G.ball x r, G.mass y

lemma volume_pos {x : V} {r : ℝ} (hr : 0 ≤ r) (hloop : 0 < G.weight x x) :
    0 < G.volume x r := by
  have hx : x ∈ G.ball x r := G.mem_ball.mpr (by simpa [distance] using hr)
  exact (G.mass_pos hloop).trans_le
    (Finset.single_le_sum (fun y _ ↦ G.mass_nonneg y) hx)

def average (x : V) (r : ℝ) (f : V → ℝ) : ℝ :=
  (∑ y ∈ G.ball x r, G.mass y * f y) / G.volume x r

/-- The ordered-pair energy in Delmotte's Definition 1.2. -/
def energy (B : Finset V) (f : V → ℝ) : ℝ :=
  ∑ y ∈ B, ∑ z ∈ B, G.weight y z * (f z - f y) ^ 2

def Doubling (D : ℝ) : Prop :=
  ∀ x r, 0 < r → G.volume x (2 * r) ≤ D * G.volume x r

def Poincare (P : ℝ) : Prop :=
  ∀ (x : V) (r : ℝ) (f : V → ℝ), 0 < r →
    (∑ y ∈ G.ball x r, G.mass y * (f y - G.average x r f) ^ 2) ≤
      P * r ^ 2 * G.energy (G.ball x (2 * r)) f

def Elliptic (α : ℝ) : Prop :=
  ∀ x y, 0 < G.weight x y → α * G.mass x ≤ G.weight x y

def LoopLower (α : ℝ) : Prop :=
  ∀ x, 0 < G.weight x x ∧ α * G.mass x ≤ G.weight x x

def transition (x y : V) : ℝ := G.weight x y / G.mass x

lemma sum_transition (x : V) (hloop : 0 < G.weight x x) :
    (∑ y ∈ G.neighbors x, G.transition x y) = 1 := by
  simp only [transition, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (G.mass_pos hloop).ne'

/-- Transition probabilities, with the source vertex in the first argument. -/
def power : ℕ → V → V → ℝ
  | 0, x, y => if x = y then 1 else 0
  | m + 1, x, y => ∑ z ∈ G.neighbors x, G.transition x z * power m z y

theorem power_eq_zero_of_lt_distance {m : ℕ} {x y : V} (h : m < G.distance x y) :
    G.power m x y = 0 := by
  induction m generalizing x with
  | zero =>
    have hxy : x ≠ y := by
      rintro rfl
      simp [distance] at h
    simp [power, hxy]
  | succ m ih =>
    rw [power]
    apply Finset.sum_eq_zero
    intro z hz
    have htri : G.distance x y ≤ G.distance x z + G.distance z y :=
      G.connected_graph.dist_triangle
    have hstep := G.distance_le_one hz
    rw [ih (by omega : m < G.distance z y), mul_zero]

/-- The equation is imposed for steps within the time interval on the inner
ball. The sign condition covers the one-step spatial extension for all times
of that interval. Values of the total function outside this domain are free. -/
def LocalSolution (x : V) (r s e : ℝ) (u : ℤ → V → ℝ) : Prop :=
  (∀ (t : ℤ) (y : V), s ≤ (t : ℝ) → (t : ℝ) ≤ e → y ∈ G.ball x (r + 1) →
    0 ≤ u t y) ∧
  (∀ (t : ℤ) (y : V), s ≤ (t : ℝ) → ((t + 1 : ℤ) : ℝ) ≤ e →
    y ∈ G.ball x r →
    G.mass y * u (t + 1) y = ∑ z ∈ G.neighbors y, G.weight y z * u t z)

end DelmotteGraph

/-- Numerical hypotheses of §1.1, with one ellipticity constant for all
positive weights, including the holding probability. -/
structure InfiniteGraphHyp {V : Type*} (G : DelmotteGraph V) (D P α : ℝ) : Prop where
  infinite : Infinite V
  doubling : G.Doubling D
  poincare : G.Poincare P
  elliptic : G.Elliptic α
  loops : G.LoopLower α

/-- The local finiteness bound of §1.1, including the loop in the count. -/
theorem InfiniteGraphHyp.card_neighbors_le {V : Type*} {G : DelmotteGraph V}
    {D P α : ℝ} (h : InfiniteGraphHyp G D P α) (hα : 0 < α) (x : V) :
    ((G.neighbors x).card : ℝ) ≤ 1 / α := by
  have hmass := G.mass_pos (h.loops x).1
  have hsum : ((G.neighbors x).card : ℝ) * (α * G.mass x) ≤ G.mass x := by
    calc
      _ = ∑ _y ∈ G.neighbors x, α * G.mass x := by simp
      _ ≤ G.mass x := Finset.sum_le_sum (fun y hy ↦ h.elliptic x y (G.mem_neighbors.mp hy))
  apply (le_div_iff₀ hα).mpr
  apply (mul_le_mul_iff_of_pos_right hmass).mp
  simpa only [mul_assoc, one_mul] using hsum

namespace InfiniteGraphHyp

variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ}
    (h : InfiniteGraphHyp G D P α)

include h

theorem alpha_le_one (y : V) : α ≤ 1 := by
  apply (mul_le_mul_iff_of_pos_right (G.mass_pos (h.loops y).1)).mp
  rw [one_mul]
  exact (h.loops y).2.trans (Finset.single_le_sum (fun w _ ↦ G.weight_nonneg y w)
    (G.mem_neighbors.mpr (h.loops y).1))

/-- One time step propagates a lower bound from any neighbor, including the loop.
Only the outer layer of the local cylinder enters the other summands. -/
theorem local_step {x y z : V} {r s e : ℝ} {u : ℤ → V → ℝ} {t : ℤ}
    (hu : G.LocalSolution x r s e u) (ht : s ≤ (t : ℝ))
    (he : ((t + 1 : ℤ) : ℝ) ≤ e) (hy : y ∈ G.ball x r) (hz : z ∈ G.neighbors y) :
    α * u t z ≤ u (t + 1) y := by
  have hn : ∀ w ∈ G.neighbors y, 0 ≤ u t w := fun w hw ↦
    hu.1 t w ht (by push_cast at he; linarith) (G.neighbor_mem_ball_add_one hy hw)
  apply (mul_le_mul_iff_of_pos_left (G.mass_pos (h.loops y).1)).mp
  rw [hu.2 t y ht he hy, ← mul_assoc, mul_comm (G.mass y)]
  exact (mul_le_mul_of_nonneg_right (h.elliptic y z (G.mem_neighbors.mp hz))
    (hn z hz)).trans (Finset.single_le_sum
      (fun w hw ↦ mul_nonneg (G.weight_nonneg y w) (hn w hw)) hz)

/-- Follow a walk backwards from the later point, padding with holding steps. -/
theorem local_walk (hα : 0 < α) {x y z : V} {r s e : ℝ} {u : ℤ → V → ℝ}
    (hu : G.LocalSolution x r s e u) (p : G.graph.Walk y z)
    (hp : ∀ w ∈ p.support, w ∈ G.ball x r) {t : ℤ} (ht : s ≤ (t : ℝ))
    (n : ℕ) (hlen : p.length ≤ n) (he : ((t + n : ℤ) : ℝ) ≤ e) :
    α ^ n * u t z ≤ u (t + n) y := by
  induction n generalizing y with
  | zero =>
    cases p with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc] at he ⊢
    have hs : s ≤ ((t + n : ℤ) : ℝ) := by push_cast; exact ht.trans (le_add_of_nonneg_right (by positivity))
    have he' : ((t + n : ℤ) : ℝ) ≤ e := by push_cast at he ⊢; linarith
    have hy := hp y p.start_mem_support
    rw [pow_succ', mul_assoc]
    cases p with
    | nil =>
      exact (mul_le_mul_of_nonneg_left (ih .nil hp (Nat.zero_le _) he') hα.le).trans
        (h.local_step hu hs he hy (G.mem_neighbors.mpr (h.loops _).1))
    | cons hadj q =>
      have hq : ∀ w ∈ q.support, w ∈ G.ball x r :=
        fun w hw ↦ hp w (List.mem_cons_of_mem _ hw)
      exact (mul_le_mul_of_nonneg_left (ih q hq (Nat.le_of_succ_le_succ hlen) he') hα.le).trans
        (h.local_step hu hs he hy (G.mem_neighbors.mpr (G.adj_iff.mp hadj).2))

/-- Quantitative local Harnack comparison for time gaps bounded by N. -/
theorem local_harnack (hα : 0 < α) {x y z : V} {r s e : ℝ} {u : ℤ → V → ℝ}
    (hu : G.LocalSolution x r s e u) {t b : ℤ} (ht : s ≤ (t : ℝ)) (hb : (b : ℝ) ≤ e)
    (hy : y ∈ G.ball x (r / 2)) (hz : z ∈ G.ball x (r / 2))
    (hgap : (G.distance y z : ℤ) ≤ b - t) {N : ℕ} (hN : b - t ≤ N) :
    u t z ≤ (α ^ N)⁻¹ * u b y := by
  obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist y z
  change p.length = G.distance y z at hp
  have heq : t + ((b - t).toNat : ℤ) = b := by omega
  have hlower := h.local_walk hα hu p (fun _ hw ↦ G.shortest_walk_mem_ball hy hz hp hw)
    ht (b - t).toNat (by omega) (by rw [heq]; exact hb)
  rw [heq] at hlower
  have ha := h.alpha_le_one y
  have hn : 0 ≤ u t z := by
    apply hu.1 t z ht
    · exact (Int.cast_le.mpr (by omega : t ≤ b)).trans hb
    · rw [G.mem_ball] at hz ⊢
      linarith [Nat.cast_nonneg (α := ℝ) (G.distance x z)]
  rw [le_inv_mul_iff₀ (pow_pos hα N)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα.le ha
    (by omega : (b - t).toNat ≤ N)) hn).trans hlower

omit h in
lemma power_nonneg (G : DelmotteGraph V) (n : ℕ) (x y : V) :
    0 ≤ G.power n x y := by
  induction n generalizing x with
  | zero => simp [DelmotteGraph.power]; split <;> norm_num
  | succ n ih =>
    rw [DelmotteGraph.power]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
      (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x)) (ih z)

/-- The heat kernel with fixed destination solves the local equation. -/
theorem power_solution (x y : V) (r e : ℝ) :
    G.LocalSolution x r 0 e (fun t z ↦ G.power t.toNat z y) := by
  refine ⟨fun t z _ _ _ ↦ power_nonneg G _ z y, ?_⟩
  intro t z ht _ _
  have ht' : 0 ≤ t := by exact_mod_cast ht
  dsimp only
  rw [show (t + 1).toNat = t.toNat + 1 by omega, DelmotteGraph.power, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← mul_assoc, DelmotteGraph.transition, mul_div_cancel₀ _ (G.mass_pos (h.loops z).1).ne']

/-- The short-time lower estimate, including the edge of the reachable region. -/
theorem power_lower (hα : 0 < α) {x y : V} {n : ℕ} (hn : G.distance x y ≤ n) :
    α ^ n ≤ G.power n x y := by
  obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist x y
  change p.length = G.distance x y at hp
  have hx : x ∈ G.ball x (2 * (n : ℝ) / 2) := by simp [DelmotteGraph.distance]
  have hy : y ∈ G.ball x (2 * (n : ℝ) / 2) := by
    rw [G.mem_ball, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact_mod_cast hn
  have hbound := h.local_walk hα (h.power_solution x y (2 * n) n) p
    (fun _ hw ↦ G.shortest_walk_mem_ball hx hy hp hw) (t := 0) (by simp)
    n (hp.trans_le hn) (by simp)
  simpa [DelmotteGraph.power] using hbound

/-- Along each edge the endpoint mass can grow by at most the reciprocal
of the ellipticity constant. Holding steps account for excess time. -/
theorem mass_along_walk (hα : 0 < α) {x y : V} (p : G.graph.Walk x y)
    (n : ℕ) (hlen : p.length ≤ n) : α ^ n * G.mass y ≤ G.mass x := by
  have step : ∀ a b, 0 < G.weight a b → α * G.mass b ≤ G.mass a := by
    intro a b hab
    have hba := h.elliptic b a (by rwa [G.weight_symm])
    rw [G.weight_symm b a] at hba
    exact hba.trans (Finset.single_le_sum (fun w _ ↦ G.weight_nonneg a w)
      (G.mem_neighbors.mpr hab))
  induction n generalizing x with
  | zero =>
    cases p with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    cases p with
    | nil =>
      exact (mul_le_mul_of_nonneg_left (ih .nil (Nat.zero_le _)) hα.le).trans
        (step _ _ (h.loops _).1)
    | cons hadj q =>
      exact (mul_le_mul_of_nonneg_left (ih q (Nat.le_of_succ_le_succ hlen)) hα.le).trans
        (step _ _ (G.adj_iff.mp hadj).2)

omit h in
private lemma exp_neg_inv_le (hα : 0 < α) : Real.exp (-(1 / α)) ≤ α := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hb : 1 / α ≤ Real.exp (1 / α) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  simpa only [mul_comm] using (div_le_iff₀ hα).mp hb

/-- Gaussian lower bound in the region m/A ≤ d ≤ m. The second factor
of α^m pays for the destination mass in Definition 1.4. -/
theorem gaussian_lower_far (hα : 0 < α) {x y : V} {m : ℕ} (hm : 0 < m)
    (hreach : G.distance x y ≤ m) {A : ℝ}
    (hfar : (m : ℝ) ≤ A * G.distance x y) :
    G.mass y / G.volume x (Real.sqrt m) *
      Real.exp (-(2 * A ^ 2 / α) * ((G.distance x y : ℝ) ^ 2 / m)) ≤ G.power m x y := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : (m : ℝ) ^ 2 ≤ A ^ 2 * (G.distance x y : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hm'.le hfar 2
  have hexp : Real.exp (-(2 * A ^ 2 / α) * ((G.distance x y : ℝ) ^ 2 / m)) ≤
      α ^ m * α ^ m := by
    have hb := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_inv_le hα) m
    refine le_trans ?_ (mul_self_le_mul_self (by positivity) hb)
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    field_simp
    linarith
  have hv := G.volume_pos (Real.sqrt_nonneg (m : ℝ)) (h.loops x).1
  obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist x y
  have hmass : α ^ m * G.mass y ≤ G.volume x (Real.sqrt m) :=
    (h.mass_along_walk hα p m (hp.trans_le hreach)).trans
      (Finset.single_le_sum (fun w _ ↦ G.mass_nonneg w)
        (G.mem_ball.mpr (by simp [DelmotteGraph.distance])))
  refine (mul_le_mul_of_nonneg_left hexp (div_nonneg (G.mass_nonneg y) hv.le)).trans ?_
  apply le_trans _ (h.power_lower hα hreach)
  rw [← mul_assoc, div_mul_eq_mul_div, mul_comm (G.mass y)]
  exact mul_le_of_le_one_left (pow_nonneg hα.le _) ((div_le_one hv).mpr hmass)

theorem power_le_one (m : ℕ) (x y : V) : G.power m x y ≤ 1 := by
  induction m generalizing x with
  | zero => simp [DelmotteGraph.power]; split <;> norm_num
  | succ m ih =>
    rw [DelmotteGraph.power]
    apply le_trans _ (G.sum_transition x (h.loops x).1).le
    exact Finset.sum_le_sum fun z _ ↦ mul_le_of_le_one_right
      (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x)) (ih z)

/-- Iterated volume doubling starting from the singleton at radius 1/2. -/
theorem volume_dyadic (hD : 0 < D) (x : V) (k : ℕ) :
    G.volume x (2 ^ k / 2) ≤ D ^ k * G.mass x := by
  induction k with
  | zero =>
    have hb : G.ball x (1 / 2) = {x} := by
      ext y
      rw [G.mem_ball, Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hne
        have hd : 1 ≤ G.distance x y := G.connected_graph.pos_dist_of_ne (Ne.symm hne)
        have : (1 : ℝ) ≤ G.distance x y := by exact_mod_cast hd
        linarith
      · rintro rfl
        simp [DelmotteGraph.distance]
    rw [pow_zero, pow_zero, one_mul, DelmotteGraph.volume, hb, Finset.sum_singleton]
  | succ k ih =>
    rw [pow_succ', mul_div_assoc, pow_succ' D, mul_assoc]
    exact (h.doubling x _ (by positivity)).trans (mul_le_mul_of_nonneg_left ih hD.le)

/-- For bounded times, a dyadic ball about the destination controls the
volume in the Gaussian denominator even when the destination lies outside it. -/
theorem gaussian_upper_bounded (hD : 0 < D) {x y : V} {m k : ℕ} (hm : 0 < m)
    (hreach : G.distance x y ≤ m) (hk : 2 * (m : ℝ) ≤ 2 ^ k / 2) :
    G.power m x y ≤ (D ^ k * Real.exp (2 ^ k / 2)) * G.mass y /
      G.volume x (Real.sqrt m) * Real.exp (-1 * ((G.distance x y : ℝ) ^ 2 / m)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (G.distance x y : ℝ) ≤ m := by exact_mod_cast hreach
  have hs : Real.sqrt m ≤ (m : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hsub : G.ball x (Real.sqrt m) ⊆ G.ball y (2 ^ k / 2) := by
    intro z hz
    have ht : G.distance y z ≤ G.distance x y + G.distance x z := by
      unfold DelmotteGraph.distance
      rw [G.graph.dist_comm (u := x) (v := y)]
      exact G.connected_graph.dist_triangle
    have ht' : (G.distance y z : ℝ) ≤ (G.distance x y : ℝ) + G.distance x z := by
      exact_mod_cast ht
    exact G.mem_ball.mpr (by linarith [G.mem_ball.mp hz])
  have hv : G.volume x (Real.sqrt m) ≤ D ^ k * G.mass y :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ ↦ G.mass_nonneg z)).trans
      (h.volume_dyadic hD y k)
  have hq : (G.distance x y : ℝ) ^ 2 / m ≤ m := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < m), ← sq]
    exact pow_le_pow_left₀ (by positivity) hd 2
  apply (h.power_le_one m x y).trans
  rw [mul_right_comm (D ^ k), mul_div_right_comm, mul_assoc, ← Real.exp_add]
  exact one_le_mul_of_one_le_of_one_le
    ((one_le_div (G.volume_pos (Real.sqrt_nonneg _) (h.loops x).1)).mpr hv)
    (Real.one_le_exp_iff.mpr (by linarith))

/-- The bounded-time lower bound has a common coefficient for all m ≤ N. -/
theorem gaussian_lower_bounded (hα : 0 < α) {x y : V} {m N : ℕ}
    (hreach : G.distance x y ≤ m) (hN : m ≤ N) :
    (α ^ N * α ^ N) * G.mass y / G.volume x (Real.sqrt m) *
      Real.exp (-1 * ((G.distance x y : ℝ) ^ 2 / m)) ≤ G.power m x y := by
  have hv := G.volume_pos (Real.sqrt_nonneg (m : ℝ)) (h.loops x).1
  obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist x y
  have hmass : α ^ N * G.mass y ≤ G.volume x (Real.sqrt m) :=
    (h.mass_along_walk hα p N (hp.trans_le (hreach.trans hN))).trans
      (Finset.single_le_sum (fun w _ ↦ G.mass_nonneg w)
        (G.mem_ball.mpr (by simp [DelmotteGraph.distance])))
  have ha := h.alpha_le_one y
  have hn := G.mass_nonneg y
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
  · rw [neg_one_mul]
    exact neg_nonpos.mpr (by positivity)
  rw [mul_assoc, mul_div_assoc]
  exact (mul_le_of_le_one_right (pow_nonneg hα.le N) ((div_le_one hv).mpr hmass)).trans
    ((pow_le_pow_of_le_one hα.le ha hN).trans (h.power_lower hα hreach))


omit h in
/-- A finite terminal sum can be interchanged with the first step. -/
private lemma split_step (G : DelmotteGraph V) (x : V) (n : ℕ)
    (S : Finset V) (f : V → ℝ) :
    (∑ y ∈ S, G.power (n + 1) x y * f y) =
      ∑ z ∈ G.neighbors x, G.transition x z * ∑ y ∈ S, G.power n z y * f y := by
  simp only [DelmotteGraph.power, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

omit h in
private lemma next_ball {x z : V} {n : ℕ} {S : Finset V}
    (hs : G.ball x (n + 1 : ℕ) ⊆ S) (hz : z ∈ G.neighbors x) :
    G.ball z n ⊆ S := by
  intro y hy
  have ht : G.distance x y ≤ G.distance x z + G.distance z y :=
    G.connected_graph.dist_triangle
  have hd : G.distance z y ≤ n := by exact_mod_cast G.mem_ball.mp hy
  have hstep := G.distance_le_one hz
  apply hs
  rw [G.mem_ball]
  exact_mod_cast (by omega : G.distance x y ≤ n + 1)

theorem sum_power {S : Finset V} (n : ℕ) (x : V) (hs : G.ball x n ⊆ S) :
    ∑ y ∈ S, G.power n x y = 1 := by
  induction n generalizing x with
  | zero =>
    have hx := hs (show x ∈ G.ball x (↑(0 : ℕ)) by simp [DelmotteGraph.distance])
    simp [DelmotteGraph.power, hx]
  | succ n ih =>
    have he := split_step G x n S (fun _ ↦ 1)
    simp only [mul_one] at he
    rw [he]
    apply Eq.trans _ (G.sum_transition x (h.loops x).1)
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [ih z (next_ball hs hz), mul_one]

omit h in
theorem power_add {S : Finset V} (n m : ℕ) (x y : V) (hs : G.ball x n ⊆ S) :
    G.power (n + m) x y = ∑ z ∈ S, G.power n x z * G.power m z y := by
  induction n generalizing x with
  | zero =>
    have hx := hs (show x ∈ G.ball x (↑(0 : ℕ)) by simp [DelmotteGraph.distance])
    simp [DelmotteGraph.power, hx]
  | succ n ih =>
    rw [Nat.succ_add, DelmotteGraph.power, split_step G x n S (fun z ↦ G.power m z y)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [ih z (next_ball hs hz)]

omit h in
/-- Decompose at the last step, using symmetry of the support. -/
theorem power_last (G : DelmotteGraph V) (n : ℕ) (x y : V) :
    G.power (n + 1) x y = ∑ z ∈ G.neighbors y, G.power n x z * G.transition z y := by
  induction n generalizing x with
  | zero =>
    simp only [DelmotteGraph.power, ite_mul, mul_ite, zero_mul, mul_zero, mul_one, one_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', DelmotteGraph.mem_neighbors]
    rw [G.weight_symm y x]
  | succ n ih =>
    rw [DelmotteGraph.power, split_step G x n (G.neighbors y) (fun z ↦ G.transition z y)]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [ih]

theorem detailed_balance (n : ℕ) (x y : V) :
    G.mass x * G.power n x y = G.mass y * G.power n y x := by
  induction n generalizing x with
  | zero =>
    by_cases he : x = y
    · subst x; rfl
    simp [DelmotteGraph.power, he, Ne.symm he]
  | succ n ih =>
    rw [DelmotteGraph.power, power_last G n y x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← ih z, DelmotteGraph.transition,
      DelmotteGraph.transition, G.weight_symm z x,
      mul_div_cancel₀ _ (G.mass_pos (h.loops x).1).ne']
    rw [mul_right_comm, mul_div_cancel₀ _ (G.mass_pos (h.loops z).1).ne']

/-- Return probability controls the squared mass retained in any finite region. -/
theorem return_lower (n : ℕ) (x : V) (S : Finset V) :
    (∑ y ∈ S, G.power n x y) ^ 2 / (∑ y ∈ S, G.mass y) * G.mass x ≤
      G.power (n + n) x x := by
  rw [power_add n n x x (Finset.subset_union_left (s₂ := S))]
  have hc := Finset.sq_sum_div_le_sum_sq_div S (G.power n x) (g := G.mass)
    (fun y _ ↦ G.mass_pos (h.loops y).1)
  refine (mul_le_mul_of_nonneg_right hc (G.mass_nonneg x)).trans ?_
  rw [Finset.sum_mul]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun y _ _ ↦ mul_nonneg (power_nonneg G _ _ _) (power_nonneg G _ _ _)))
  refine Finset.sum_le_sum fun y _ ↦ le_of_eq ?_
  have he := h.detailed_balance n x y
  have hy := G.mass_pos (h.loops y).1
  rw [div_mul_eq_mul_div, div_eq_iff hy.ne', sq]
  linear_combination G.power n x y * he


/-- Finite propagation gives a return bound at every even time. -/
theorem return_lower_even (n : ℕ) (x : V) :
    G.mass x / G.volume x n ≤ G.power (n + n) x x := by
  have hb := h.return_lower n x (G.ball x n)
  rw [h.sum_power n x (Finset.Subset.refl _), one_pow, one_div, inv_mul_eq_div] at hb
  exact hb

/-- Holding once transfers any even-time return estimate to the next step. -/
theorem hold_lower (n : ℕ) (x y : V) :
    α * G.power n x y ≤ G.power (n + 1) x y := by
  have hxx : α ≤ G.transition x x :=
    (le_div_iff₀ (G.mass_pos (h.loops x).1)).mpr (h.loops x).2
  rw [DelmotteGraph.power]
  exact (mul_le_mul_of_nonneg_right hxx (power_nonneg G n x y)).trans
    (Finset.single_le_sum (fun z _ ↦ mul_nonneg
      (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x)) (power_nonneg G n z y))
      (G.mem_neighbors.mpr (h.loops x).1))

theorem return_lower_odd (hα : 0 < α) (n : ℕ) (x : V) :
    α * (G.mass x / G.volume x n) ≤ G.power (n + n + 1) x x :=
  (mul_le_mul_of_nonneg_left (h.return_lower_even n x) hα.le).trans (h.hold_lower _ x x)

end InfiniteGraphHyp

/-- Definition 1.4, expressed for the transition probability. -/
def Gaussian {V : Type*} (G : DelmotteGraph V) (cl Cl Cr cr : ℝ) : Prop :=
  ∀ (m : ℕ) (x y : V), 0 < m → G.distance x y ≤ m →
    let v := G.volume x (Real.sqrt (m : ℝ))
    let q := (G.distance x y : ℝ) ^ 2 / (m : ℝ)
    cl * G.mass y / v * Real.exp (-Cl * q) ≤ G.power m x y ∧
      G.power m x y ≤ Cr * G.mass y / v * Real.exp (-cr * q)

structure CylinderRatios where
  θ : ℝ
  t₁ : ℝ
  t₂ : ℝ
  t₃ : ℝ
  t₄ : ℝ

/-- The time bands of §1.3 and the interior comparison radii used here.
At these radii a shortest path between comparison points stays in the
solution ball, including when the time gap is just the graph distance. -/
def CylinderRatios.Valid (a : CylinderRatios) : Prop :=
  0 < a.θ ∧ a.θ ≤ 1 / 2 ∧ 0 < a.t₁ ∧ a.t₁ < a.t₂ ∧ a.t₂ < a.t₃ ∧ a.t₃ < a.t₄

/-- The proportions used for oscillation decay in Chapter 22. -/
def CylinderRatios.lattice : CylinderRatios := ⟨1 / 2, 1 / 4, 1 / 2, 3 / 4, 1⟩

theorem CylinderRatios.lattice_valid : CylinderRatios.lattice.Valid := by
  norm_num [CylinderRatios.lattice, CylinderRatios.Valid]

/-- Discrete PHI, in the pairwise form of §1.3. Both time bands have
closed endpoints, and integer time separation gates the comparison. -/
def PHI {V : Type*} (G : DelmotteGraph V) (a : CylinderRatios) (C : ℝ) : Prop :=
  ∀ (x : V) (r s : ℝ) (u : ℤ → V → ℝ), 0 < r →
    G.LocalSolution x r s (s + a.t₄ * r ^ 2) u →
    ∀ (tEarly tLate : ℤ) (xEarly xLate : V),
      s + a.t₁ * r ^ 2 ≤ (tEarly : ℝ) → (tEarly : ℝ) ≤ s + a.t₂ * r ^ 2 →
      s + a.t₃ * r ^ 2 ≤ (tLate : ℝ) → (tLate : ℝ) ≤ s + a.t₄ * r ^ 2 →
      xEarly ∈ G.ball x (a.θ * r) → xLate ∈ G.ball x (a.θ * r) →
      (G.distance xEarly xLate : ℤ) ≤ tLate - tEarly →
      u tEarly xEarly ≤ C * u tLate xLate

/-- Quantitative forward implications used by 45f. The constants are fixed
before the vertex type and graph, so they apply uniformly to the product family.
Theorem 3.8 provides the Gaussian constants from `D, P, α`; Theorem 3.10 and
the change of proportions in §1.3 provide the Harnack constant. -/
def InfiniteDelmotte : Prop :=
  ∀ (D P α : ℝ), 0 < D → 0 < P → 0 < α →
    (∃ cl Cl Cr cr : ℝ, 0 < cl ∧ 0 < Cl ∧ 0 < Cr ∧ 0 < cr ∧
      ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
        Gaussian G cl Cl Cr cr) ∧
    (∀ a : CylinderRatios, a.Valid →
      ∃ C : ℝ, 0 < C ∧
        ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α → PHI G a C)

/-- A family with common geometric constants has common Gaussian and Harnack
constants. This specializes the explicit input for the use in 45f. -/
theorem InfiniteDelmotte.for_family (h : InfiniteDelmotte.{u})
    {ι : Type*} {V : ι → Type u} {G : ∀ i, DelmotteGraph (V i)} {D P α : ℝ}
    (hD : 0 < D) (hP : 0 < P) (hα : 0 < α) (hG : ∀ i, InfiniteGraphHyp (G i) D P α)
    {a : CylinderRatios} (ha : a.Valid) :
    ∃ cl Cl Cr cr C : ℝ, 0 < cl ∧ 0 < Cl ∧ 0 < Cr ∧ 0 < cr ∧ 0 < C ∧
      ∀ i, Gaussian (G i) cl Cl Cr cr ∧ PHI (G i) a C := by
  obtain ⟨⟨cl, Cl, Cr, cr, hcl, hCl, hCr, hcr, hGaussian⟩, hPHI⟩ := h D P α hD hP hα
  obtain ⟨C, hC, hPHI⟩ := hPHI a ha
  exact ⟨cl, Cl, Cr, cr, C, hcl, hCl, hCr, hcr, hC,
    fun i ↦ ⟨hGaussian (V i) (G i) (hG i), hPHI (V i) (G i) (hG i)⟩⟩

end BirkhoffMix
