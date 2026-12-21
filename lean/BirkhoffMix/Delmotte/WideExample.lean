module
public import BirkhoffMix.Delmotte.PathSupport
public import BirkhoffMix.Delmotte.WeightedProof
import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
namespace BirkhoffMix.WideExample

open scoped Classical

/-! Number the 11-cycle 0, …, 10 and continue along a ray from 10.
The comparison points are 6 and 3. All edges and loops have weight one. -/

def linked (x y : ℕ) : Prop :=
  (x ≤ y+1 ∧ y ≤ x+1) ∨ (x = 0 ∧ y = 10) ∨ (x = 10 ∧ y = 0)

def w (x y : ℕ) : ℝ := if linked x y then 1 else 0

theorem weight_pos (x y : ℕ) : 0 < w x y ↔ linked x y := by
  by_cases h : linked x y <;> simp [w, h]

private theorem weight_eq (x y : ℕ) (h : linked x y) : w x y = 1 := ite_eq_left h

/-- An infinite graph with one shortcut and a loop at each vertex. -/
def graph : DelmotteGraph ℕ where
  weight := w
  weight_nonneg := by intro x y; unfold w; split <;> norm_num
  weight_symm := by
    intro x y
    have hh : linked x y ↔ linked y x := by unfold linked; omega
    simp only [w, hh]
  finite_row := by
    intro x
    apply (Set.finite_Iic (x+10)).subset
    intro y hy
    have h := (weight_pos x y).mp hy
    unfold linked at h
    change y ≤ x+10
    omega
  connected := by
    let g := SimpleGraph.fromRel (fun x y ↦ 0 < w x y)
    have step (x : ℕ) : g.Adj x (x+1) := by
      simp only [g, SimpleGraph.fromRel, weight_pos]
      exact ⟨by omega, Or.inl (Or.inl ⟨by omega, le_rfl⟩)⟩
    have reach (x : ℕ) : g.Reachable 0 x := by
      induction x with
      | zero => exact ⟨.nil⟩
      | succ i ih => exact ih.trans (step i).reachable
    exact ⟨fun x y ↦ (reach x).symm.trans (reach y)⟩

private theorem mem {x y : ℕ} : y ∈ graph.neighbors x ↔ linked x y :=
  graph.mem_neighbors.trans (weight_pos _ _)

private theorem loop (x : ℕ) : graph.weight x x = 1 :=
  weight_eq x x (Or.inl ⟨by omega, by omega⟩)

private theorem step {x y : ℕ} (h : graph.graph.Adj x y) : linked x y :=
  (weight_pos x y).mp (graph.adj_iff.mp h).2

private theorem short {x y : ℕ} (h : x ≤ y) : graph.distance x y ≤ y-x := by
  induction y, h using Nat.le_induction with
  | base => simp [DelmotteGraph.distance]
  | succ y _ ih =>
    have hs : graph.distance y (y+1) ≤ 1 :=
      graph.distance_le_one (mem.mpr (Or.inl ⟨by omega, le_rfl⟩))
    have ht : graph.distance x (y+1) ≤ graph.distance x y + graph.distance y (y+1) :=
      graph.connected_graph.dist_triangle
    omega

private theorem displacement {x y : ℕ} (p : graph.graph.Walk x y) :
    y ≤ x+10*p.length ∧ x ≤ y+10*p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have ht := step h
    unfold linked at ht
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem mass_bounds (x : ℕ) : 1 ≤ graph.mass x ∧ graph.mass x ≤ 21 := by
  constructor
  · rw [← loop x]
    exact Finset.single_le_sum (fun z _ ↦ graph.weight_nonneg x z)
      (graph.mem_neighbors.mpr (by rw [loop]; norm_num))
  · have hs : graph.neighbors x ⊆ Finset.Icc (x-10) (x+10) := by
      intro y hy
      have hh := mem.mp hy
      unfold linked at hh
      rw [Finset.mem_Icc]
      omega
    have hc := Finset.card_le_card hs
    rw [Nat.card_Icc] at hc
    calc
      graph.mass x = ∑ _y ∈ graph.neighbors x, (1:ℝ) :=
        Finset.sum_congr rfl fun y hy ↦ weight_eq _ _ (mem.mp hy)
      _ = (graph.neighbors x).card := by simp
      _ ≤ 21 := by exact_mod_cast (show (graph.neighbors x).card ≤ 21 by omega)

private theorem volume_bounds (x : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ graph.volume x r ∧ 1 ≤ graph.volume x r ∧ graph.volume x r ≤ 21*(20*r+1) := by
  let n := ⌊r⌋₊
  have hn : (n:ℝ) ≤ r := Nat.floor_le hr
  have hr' : r < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : Finset.Icc x (x+n) ⊆ graph.ball x r := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    exact graph.mem_ball.mpr ((Nat.cast_le.mpr ((short hy.1).trans (by omega : y-x ≤ n))).trans hn)
  have hl : (n:ℝ)+1 ≤ graph.volume x r := by
    calc
      _ = ∑ _y ∈ Finset.Icc x (x+n), (1:ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, show x+n+1-x = n+1 by omega]
        simp
      _ ≤ ∑ y ∈ Finset.Icc x (x+n), graph.mass y := Finset.sum_le_sum fun y _ ↦ (mass_bounds y).1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun y _ _ ↦ graph.mass_nonneg y)
  refine ⟨hr'.le.trans hl, (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans hl, ?_⟩
  have hu : graph.ball x r ⊆ Finset.Icc (x-10*n) (x+10*n) := by
    intro y hy
    obtain ⟨p, hp⟩ := graph.connected_graph.exists_walk_length_eq_dist x y
    have hh := displacement p
    have hd : p.length ≤ n := hp.le.trans (Nat.le_floor (graph.mem_ball.mp hy))
    rw [Finset.mem_Icc]
    omega
  have hc := Finset.card_le_card hu
  rw [Nat.card_Icc] at hc
  have hc' : ((graph.ball x r).card : ℝ) ≤ 20*(n:ℝ)+1 := by
    exact_mod_cast (show (graph.ball x r).card ≤ 20*n+1 by omega)
  calc
    _ ≤ ∑ _y ∈ graph.ball x r, (21:ℝ) := Finset.sum_le_sum fun y _ ↦ (mass_bounds y).2
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; linarith

theorem doubling : graph.Doubling 861 := by
  intro x r hr
  obtain ⟨h₁, h₂, _⟩ := volume_bounds x hr.le
  linarith only [h₁, h₂, (volume_bounds x (by positivity : 0 ≤ 2*r)).2.2]

/-- A shortest path pays for each initial vertex at most once. -/
private theorem path_cost (o : ℕ) {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ)
    {x : ℕ} (hx : x ∈ graph.ball o r) :
    (f x - f o)^2 ≤ r * graph.energy (graph.ball o (2*r)) f := by
  obtain ⟨p, hp⟩ := graph.connected_graph.exists_walk_length_eq_dist o x
  let B := graph.ball o (2*r)
  let E (y : ℕ) := ∑ z ∈ B, graph.weight y z * (f z - f y)^2
  have he (y : ℕ) : 0 ≤ E y := Finset.sum_nonneg fun z _ ↦
    mul_nonneg (graph.weight_nonneg y z) (sq_nonneg _)
  have hl : (p.length : ℝ) ≤ r := by rw [hp]; exact graph.mem_ball.mp hx
  have hm (i : ℕ) : p.getVert i ∈ B := by
    have hh : graph.distance o (p.getVert i) ≤ p.length :=
      (SimpleGraph.dist_le (p.take i)).trans (by simp)
    exact graph.mem_ball.mpr ((Nat.cast_le.mpr hh).trans (by linarith))
  let T := Finset.range p.length
  have hinj : Set.InjOn p.getVert (T : Set ℕ) := by
    intro i hi j hj heq
    exact (p.isPath_of_length_eq_dist hp).getVert_injOn
      (Finset.mem_range.mp hi).le (Finset.mem_range.mp hj).le heq
  have hi : T.image p.getVert ⊆ B := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hm i
  have hs : (∑ i ∈ T, (f (p.getVert i) - f (p.getVert (i+1)))^2) ≤ graph.energy B f := by
    calc
      _ ≤ ∑ i ∈ T, E (p.getVert i) := by
        refine Finset.sum_le_sum fun i hti ↦ ?_
        have hw : graph.weight (p.getVert i) (p.getVert (i+1)) = 1 :=
          weight_eq _ _ (step (p.adj_getVert_succ (Finset.mem_range.mp hti)))
        apply le_trans _ (Finset.single_le_sum
          (f := fun z ↦ graph.weight (p.getVert i) z * (f z - f (p.getVert i))^2)
          (fun z _ ↦ mul_nonneg (graph.weight_nonneg _ _) (sq_nonneg _)) (hm (i+1)))
        rw [hw, one_mul, sub_sq_comm]
      _ = ∑ y ∈ T.image p.getVert, E y := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hi (fun y _ _ ↦ he y)
  have ht := sq_sum_le_card_mul_sum_sq (s := Finset.range p.length)
    (f := fun i ↦ f (p.getVert i) - f (p.getVert (i+1)))
  rw [Finset.sum_range_sub' (fun i ↦ f (p.getVert i)), Finset.card_range,
    p.getVert_of_length_le le_rfl, show p.getVert 0 = o by simp, sub_sq_comm] at ht
  exact ht.trans (mul_le_mul hl hs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hr.le)

private theorem center_variance (o : ℕ) {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ) :
    (∑ x ∈ graph.ball o r, graph.mass x * (f x - graph.average o r f)^2) ≤
    ∑ x ∈ graph.ball o r, graph.mass x * (f x - f o)^2 := by
  let m := graph.average o r f
  have hv := graph.volume_pos hr.le (show 0 < graph.weight o o by rw [loop]; norm_num)
  have hz : ∑ x ∈ graph.ball o r, graph.mass x * (f x - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hv.ne').symm
  calc
    _ = ∑ x ∈ graph.ball o r, (graph.mass x * (f x - m)^2 +
          2*(m - f o) * (graph.mass x * (f x - m))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]
    _ ≤ _ := Finset.sum_le_sum fun x _ ↦ by
      linarith only [mul_nonneg (graph.mass_nonneg x) (sq_nonneg (m - f o))]

theorem poincare : graph.Poincare 441 := by
  intro o r f hr
  have he : 0 ≤ graph.energy (graph.ball o (2*r)) f :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (graph.weight_nonneg x y) (sq_nonneg _)
  apply (center_variance o hr f).trans
  by_cases hsmall : r < 1
  · apply le_trans (b := 0) _ (by positivity)
    refine Finset.sum_nonpos fun x hx ↦ ?_
    have hh : graph.distance o x < 1 := by exact_mod_cast (graph.mem_ball.mp hx).trans_lt hsmall
    have hxo := graph.connected_graph.dist_eq_zero_iff.mp (show graph.distance o x = 0 by omega)
    simp [hxo]
  have hv : graph.volume o r ≤ 441*r := by linarith [(volume_bounds o hr.le).2.2]
  calc
    _ ≤ ∑ x ∈ graph.ball o r, graph.mass x * (r * graph.energy (graph.ball o (2*r)) f) :=
      Finset.sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_left (path_cost o hr f hx) (graph.mass_nonneg x)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hv (mul_nonneg hr.le he)).trans_eq (by ring)

theorem hypotheses : InfiniteGraphHyp graph 861 441 (1/21) := by
  refine ⟨inferInstance, doubling, poincare, ?_, ?_⟩
  · intro x y hy
    have hh : graph.weight x y = 1 := weight_eq x y ((weight_pos x y).mp hy)
    linarith [(mass_bounds x).2]
  · intro x
    rw [loop]
    exact ⟨by norm_num, by linarith [(mass_bounds x).2]⟩

private theorem potential (A : ℕ → Prop) (f : ℕ → ℕ)
    (hf : ∀ i j, A i → linked i j → f j ≤ f i + 1) {x y : ℕ}
    (p : graph.graph.Walk x y) (hp : ∀ z ∈ p.support, A z) :
    f y ≤ f x + p.length := by
  induction p with
  | nil => simp
  | @cons i j y h p ih =>
    have hh := hf i j (hp i (by simp)) (step h)
    have ht := ih (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem base_bound (x y : ℕ) (hx : x ≤ 10) :
    min (x-y) (y+1) ≤ graph.distance x y := by
  obtain ⟨p, hp⟩ := graph.connected_graph.exists_walk_length_eq_dist x y
  have hh := potential (fun _ ↦ True) (fun z ↦ min (x-z) (z+1))
    (by intro i j _ hij; unfold linked at hij; omega) p (by simp)
  simpa [hp, DelmotteGraph.distance] using hh

theorem distances : graph.distance 10 6 = 4 ∧ graph.distance 10 3 = 4 ∧
    graph.distance 6 3 = 3 := by
  have h₁ : graph.distance 10 6 ≤ 4 := by
    rw [show graph.distance 10 6 = graph.distance 6 10 from SimpleGraph.dist_comm]
    exact short (by decide : 6 ≤ 10)
  have h₂ : graph.distance 10 3 ≤ 4 := by
    have h₀ : graph.distance 10 0 ≤ 1 :=
      graph.distance_le_one (mem.mpr (by unfold linked; omega))
    have ht : graph.distance 10 3 ≤ graph.distance 10 0 + graph.distance 0 3 :=
      graph.connected_graph.dist_triangle
    exact ht.trans (Nat.add_le_add h₀ (short (by decide : 0 ≤ 3)))
  have h₃ : graph.distance 6 3 ≤ 3 := by
    rw [show graph.distance 6 3 = graph.distance 3 6 from SimpleGraph.dist_comm]
    exact short (by decide : 3 ≤ 6)
  exact ⟨le_antisymm h₁ (base_bound 10 6 le_rfl),
    le_antisymm h₂ (base_bound 10 3 le_rfl),
    le_antisymm h₃ (base_bound 6 3 (by decide))⟩

/-- A length-three route through 5 and 4 exists in the full graph.
A potential that jumps only across the missing edge rules out any such
route inside the solution ball. -/
theorem no_path : ¬ graph.InteriorPath 10 (9/2) 6 3 3 := by
  rintro ⟨p, hp, hm⟩
  have h₄ : 4 ∉ graph.ball 10 (9/2) := by
    intro h
    have hb : 5 ≤ graph.distance 10 4 := base_bound 10 4 le_rfl
    have hc : (5:ℝ) ≤ graph.distance 10 4 := by exact_mod_cast hb
    linarith [graph.mem_ball.mp h]
  have hf (i j : ℕ) (hi : i ∈ graph.ball 10 (9/2)) (hij : linked i j) :
      (if j ≤ 4 then 0 else 10-j) ≤ (if i ≤ 4 then 0 else 10-i) + 1 := by
    have hh : i ≠ 4 := fun he ↦ h₄ (he ▸ hi)
    unfold linked at hij
    split_ifs <;> omega
  have hh := potential (fun i ↦ i ∈ graph.ball 10 (9/2))
    (fun i ↦ if i ≤ 4 then 0 else 10-i) hf p hm
  norm_num at hh
  omega

/-- The unrestricted ambient-distance version fails even under all the
infinite graph hypotheses. The discrete solution starts at integer time zero. -/
theorem not_phi (C : ℝ) : ¬ PHI graph CylinderRatios.wide C := by
  let u (t : ℤ) (z : ℕ) := graph.killed (graph.ball 10 (9/2)) t.toNat z 6
  have hx : 6 ∈ graph.ball 10 (9/2) := graph.mem_ball.mpr (by rw [distances.1]; norm_num)
  have hh := hypotheses.killed_pos_iff_path (y := 3) (by norm_num) hx 3
  have hz : u 3 3 = 0 :=
    le_antisymm (not_lt.mp fun hp ↦ no_path (hh.mp hp)) (graph.killed_nonneg _ _ _ _)
  exact wide_obstruction graph 10 6 3 u distances.1 distances.2.1 distances.2.2
    (graph.killed_local (fun z ↦ (hypotheses.loops z).1) 10 6 (9/2)
      (by norm_num : (-1:ℝ) < -1/4) _) (by simp [u]) hz C

end BirkhoffMix.WideExample
