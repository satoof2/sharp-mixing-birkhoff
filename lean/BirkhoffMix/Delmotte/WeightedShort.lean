module
public import BirkhoffMix.Delmotte.WeightedStep
public import BirkhoffMix.Delmotte.Sobolev

@[expose] public section
noncomputable section
namespace BirkhoffMix.InfiniteGraphHyp
open scoped Classical
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
include h

/-- A short path ending eight layers deeper (or at the center) stays
inside the initial depth and the radius-eight ball around its endpoint. -/
theorem short_path (hD : 0 ≤ D) (ha : 0 < α) {o x c : V} {R : ℕ}
    (hR : 0 < R) (hx : x ∈ G.ball o R) (hc : G.distance x c ≤ 8)
    (hd : G.distance o c ≤ G.distance o x - 8) (f : V → ℝ) :
    G.volume c 1 * G.cutoffSq o R x * (f x - f c)^2 ≤
      64 * (D^5 / α) * G.cutoffEnergyOn o R (G.ball c 8 ∩ G.ball o R) f := by
  classical
  obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist x c
  change p.length = G.distance x c at hp
  let v := p.getVert
  let S := G.ball c 8 ∩ G.ball o R
  let E := G.cutoffEnergyOn o R S f
  have hlen : p.length + G.distance o c ≤ G.distance o x := by
    by_cases hh : 8 ≤ G.distance o x
    · omega
    have he : c = o := ((G.connected_graph.dist_eq_zero_iff).mp
      (show G.distance o c = 0 by omega)).symm
    rw [hp, he, show G.distance x o = G.distance o x from SimpleGraph.dist_comm]
    simp [DelmotteGraph.distance]
  have hmem (i : ℕ) : v i ∈ S ∧ G.cutoffSq o R x ≤ G.cutoffSq o R (v i) := by
    have hh : G.distance c (v i) ≤ p.length := by
      rw [show G.distance c (v i) = G.distance (v i) c from SimpleGraph.dist_comm]
      exact (SimpleGraph.dist_le (p.drop i)).trans (by simp)
    have ht : G.distance o (v i) ≤ G.distance o c + G.distance c (v i) :=
      G.connected_graph.dist_triangle
    have hu : (G.distance o (v i) : ℝ) ≤ G.distance o x := by
      exact_mod_cast (show G.distance o (v i) ≤ G.distance o x by omega)
    have hr : (0 : ℝ) < R := by positivity
    exact ⟨Finset.mem_inter.mpr ⟨G.mem_ball.mpr (by exact_mod_cast hh.trans (hp.le.trans hc)),
      G.mem_ball.mpr (hu.trans (G.mem_ball.mp hx))⟩,
      pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hr).mpr (G.mem_ball.mp hx)))
        (sub_le_sub_left (div_le_div_of_nonneg_right hu hr.le) 1) 2⟩
  have step (i : ℕ) :
      G.volume c 1 * G.cutoffSq o R x * (f (v i) - f (v (i+1)))^2 ≤ D^5 / α * E := by
    let y := v i
    let z := v (i+1)
    have hw : 0 < G.weight y z := by
      by_cases he : y = z
      · rw [he]; exact (h.loops z).1
      have hu : G.distance y z ≤ 1 := by
        have ht := SimpleGraph.dist_le (((p.drop i).take 1))
        have ht' := ht.trans (show ((p.drop i).take 1).length ≤ 1 by simp)
        simpa [DelmotteGraph.distance, y, z, v] using ht'
      exact (G.adj_iff.mp (SimpleGraph.dist_eq_one_iff_adj.mp
        (le_antisymm hu (G.connected_graph.pos_dist_of_ne he)))).2
    have hm : G.volume c 1 ≤ D^5 / α * G.weight y z := by
      have hb := (G.volume_mono (by norm_num : (1:ℝ) ≤ 8)).trans
        (h.doubling.atom_bound hD (by norm_num : 4*(8:ℝ) ≤ 2^5)
          (Finset.mem_inter.mp (hmem i).1).1)
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith only [mul_le_mul_of_nonneg_right hb ha.le,
        mul_le_mul_of_nonneg_left (h.elliptic y z hw) (by positivity : 0 ≤ D^5)]
    let e (a b : V) := G.weight a b * min (G.cutoffSq o R a) (G.cutoffSq o R b) *
      (f b - f a)^2
    have hn (a b : V) : 0 ≤ e a b := mul_nonneg (mul_nonneg (G.weight_nonneg a b)
      (le_min (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
    have he : e y z ≤ E :=
      (Finset.single_le_sum (f := e y) (fun b _ ↦ hn y b) (hmem (i+1)).1).trans
        (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ S, e a b)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hn a b) (hmem i).1)
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ D^5 / α))
    unfold e
    rw [← mul_assoc, ← mul_assoc, sub_sq_comm (f z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hm (le_min (hmem i).2 (hmem (i+1)).2)
      (sq_nonneg _) (mul_nonneg (by positivity) hw.le)) (sq_nonneg _)
  have hh := sq_sum_le_card_mul_sum_sq (s := Finset.range 8) (f :=
    fun i ↦ f (v i) - f (v (i+1)))
  rw [Finset.sum_range_sub' (fun i ↦ f (v i)), Finset.card_range,
    show v 0 = x by simp [v], show v 8 = c from p.getVert_of_length_le (hp.le.trans hc)] at hh
  apply (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (G.volume_nonneg c 1) (sq_nonneg (1 - (G.distance o x : ℝ)/R)))).trans
  rw [mul_left_comm, Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ step i))
    (Nat.cast_nonneg _))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, E, S]
  apply le_of_eq; ring

theorem small_variance (hD : 0 ≤ D) (ha : 0 < α) (o : V) {R : ℕ}
    (hR : 0 < R) (hs : R ≤ 8) (f : V → ℝ) :
    (∑ x ∈ G.ball o R, G.mass x * G.cutoffSq o R x * (f x - f o)^2) ≤
      D^3 * (64 * (D^5 / α)) * G.cutoffEnergy o R f := by
  have hp := G.volume_pos (by norm_num : (0:ℝ) ≤ 1) (h.loops o).1
  have hr : (R : ℝ) ≤ 8 := by exact_mod_cast hs
  have hv : G.volume o R ≤ D^3 * G.volume o 1 :=
    (G.volume_mono (show (R : ℝ) ≤ 2^3 * 1 by linarith)).trans
      (h.doubling.volume_iterate hD o (by norm_num) 3)
  have he : 0 ≤ G.cutoffEnergy o R f := G.cutoffEnergyOn_nonneg o R _ f
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ G.ball o R, G.mass x * (64 * (D^5 / α) * G.cutoffEnergy o R f) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hd : G.distance o x ≤ R := by exact_mod_cast G.mem_ball.mp hx
      have hu := h.short_path hD ha hR hx
        (show G.distance x o ≤ 8 by
          rw [show G.distance x o = G.distance o x from SimpleGraph.dist_comm]
          exact hd.trans hs) (by simp [DelmotteGraph.distance]) f
      have hw := hu.trans (mul_le_mul_of_nonneg_left
        (G.cutoffEnergyOn_mono o R Finset.inter_subset_right f) (by positivity))
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hw (G.mass_nonneg x))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hv
        (by positivity : 0 ≤ 64 * (D^5 / α) * G.cutoffEnergy o R f)).trans_eq (by ring)

theorem initial_comparison (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < α)
    (o : V) {R : ℕ} (hR : 8 ≤ R) (f : V → ℝ) (c : V → V)
    (hc : ∀ x, G.distance x (c x) ≤ 8)
    (hd : ∀ x, G.distance o (c x) ≤ G.distance o x - 8) :
    (∑ x ∈ G.ball o R, G.mass x * G.cutoffSq o R x *
      (f x - G.cutoffMeanOn o R (G.ball (c x) 2) f)^2) ≤
      (2*(64*(D^5/α) + D^2*(9*P*2^2))) * (D^6 * G.cutoffEnergy o R f) := by
  have hr : 0 < R := by omega
  have room (x : V) (hx : x ∈ G.ball o R) : (8:ℝ) ≤ (R : ℝ) - G.distance o (c x) := by
    have hu : G.distance o x ≤ R := by exact_mod_cast G.mem_ball.mp hx
    have ht := hd x
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 8 + G.distance o (c x) ≤ R by omega)
  have sub (x : V) (hx : x ∈ G.ball o R) : G.ball (c x) 8 ⊆ G.ball o R := by
    intro y hy
    have ht : (G.distance o y : ℝ) ≤ G.distance o (c x) + (G.distance (c x) y : ℝ) := by
      exact_mod_cast G.connected_graph.dist_triangle (u := o) (v := c x) (w := y)
    exact G.mem_ball.mpr (by linarith [room x hx, G.mem_ball.mp hy])
  have hm := h.doubling.moving_energy hD (fun x ↦ (h.loops x).1) (G.ball o R) c
    (by norm_num : (0:ℝ) < 2) (fun x _ ↦ by
      have : (G.distance x (c x) : ℝ) ≤ 8 := by exact_mod_cast hc x
      linarith) o R f (by rw [show (4:ℝ)*2 = 8 by norm_num]; exact sub)
  norm_num at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  let y := c x
  let a := G.cutoffMeanOn o R (G.ball y 2) f
  let E := G.cutoffEnergyOn o R (G.ball y 8) f
  have hu := h.short_path hD ha hr hx (hc x) (hd x) f
  rw [Finset.inter_eq_left.mpr (sub x hx)] at hu
  have hy : y ∈ G.ball y 2 := G.mem_ball.mpr (by simp [DelmotteGraph.distance])
  have hv : G.volume y 1 ≤ D^2 * G.mass y :=
    h.doubling.atom_bound hD (by norm_num : 4*(1:ℝ) ≤ 2^2)
      (G.mem_ball.mpr (by simp [DelmotteGraph.distance]))
  have hw : G.cutoffSq o R x ≤ G.cutoffSq o R y := by
    have ht : (G.distance o y : ℝ) ≤ G.distance o x := by
      exact_mod_cast (hd x).trans (Nat.sub_le _ _)
    have hp : (0:ℝ) < R := by positivity
    exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hp).mpr (G.mem_ball.mp hx)))
      (sub_le_sub_left (div_le_div_of_nonneg_right ht hp.le) 1) 2
  have hvar : G.mass y * G.cutoffSq o R y * (f y - a)^2 ≤ 9*P*2^2 * E := by
    apply le_trans _ ((h.weighted_local_poincare hP hr (by norm_num : (0:ℝ) < 2)
      (show 4*2 ≤ (R : ℝ) - G.distance o y by change 4*2 ≤ (R : ℝ) - G.distance o (c x); linarith [room x hx]) f).trans
      (mul_le_mul_of_nonneg_left (G.cutoffEnergyOn_mono o R
        (G.ball_mono (by norm_num : (2:ℝ)*2 ≤ 8)) f) (by positivity)))
    exact Finset.single_le_sum (f := fun z ↦ G.mass z * G.cutoffSq o R z * (f z - a)^2)
      (fun z _ ↦ mul_nonneg (mul_nonneg (G.mass_nonneg z) (sq_nonneg _)) (sq_nonneg _)) hy
  have hb : G.volume y 1 * G.cutoffSq o R x * (f y - a)^2 ≤ D^2 * (9*P*2^2 * E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hvar (sq_nonneg D))
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hv hw (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (G.mass_nonneg y))) (sq_nonneg _)
  have ht : (f x - a)^2 ≤ 2*((f x - f y)^2 + (f y - a)^2) := by
    nlinarith [sq_nonneg (f x - 2*f y + a)]
  have hp := G.volume_pos (by norm_num : (0:ℝ) ≤ 1) (h.loops y).1
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hp]
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg hp.le
    (show 0 ≤ G.cutoffSq o R x from sq_nonneg _))
  have hn := G.mass_nonneg x
  unfold E a y at *
  linarith only [mul_le_mul_of_nonneg_left hh hn, mul_le_mul_of_nonneg_left hu hn,
    mul_le_mul_of_nonneg_left hb hn]

omit h in
def weightedConstant (D P α : ℝ) : ℝ :=
  D^3 * (64 * (D^5 / α)) +
    2 * ((2*(64*(D^5/α) + D^2*(9*P*2^2))) * D^6 + 234*P*D^6 * (18/4)^2)

omit h in
theorem weightedConstant_pos (hD : 0 < D) (hP : 0 < P) (ha : 0 < α) :
    0 < weightedConstant D P α := by
  unfold weightedConstant
  positivity

/-- Weighted Poincaré on the original ball, with a uniform constant. -/
theorem weightedPI (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < α) :
    G.WeightedPI (weightedConstant D P α) := by
  intro o R hR f
  let A := D^3 * (64 * (D^5 / α))
  let B := (2*(64*(D^5/α) + D^2*(9*P*2^2))) * D^6
  let C := 234*P*D^6 * (18/4)^2
  let E := G.cutoffEnergy o R f
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hE : 0 ≤ E := G.cutoffEnergyOn_nonneg o R _ f
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr' : (1:ℝ) ≤ (R:ℝ)^2 := by nlinarith
  have hg (t : ℝ) (ht : 0 ≤ t) : t * E ≤ t * (R:ℝ)^2 * E :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht hr') hE
  change _ ≤ (A + 2*(B+C)) * (R:ℝ)^2 * E
  rcases le_total R 8 with hs | hs
  · apply (G.cutoffMean_minimizes o R f (h.loops o).1 (f o)).trans
    apply (h.small_variance hD ha o hR hs f).trans
    exact (hg A hA).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)) hE)
  obtain ⟨c, hc, hd, hu⟩ := h.inward_comparison hD hP o hs f
  have hv := h.initial_comparison hD hP ha o hs f c hc hd
  let b := G.cutoffMeanOn o R (G.ball o ((R:ℝ)/4)) f
  let a (x : V) := G.cutoffMeanOn o R (G.ball (c x) 2) f
  let w (x : V) := G.mass x * G.cutoffSq o R x
  apply (G.cutoffMean_minimizes o R f (h.loops o).1 b).trans
  calc
    _ ≤ ∑ x ∈ G.ball o R, 2 * (w x * (f x - a x)^2 + w x * (a x - b)^2) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hw : 0 ≤ w x := mul_nonneg (G.mass_nonneg x) (sq_nonneg _)
      change w x * _ ≤ _
      linarith only [mul_nonneg hw (sq_nonneg (f x - 2*a x + b))]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      refine (mul_le_mul_of_nonneg_left (add_le_add hv hu) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      have ht := hg B hB
      have hn := mul_nonneg (mul_nonneg hA (sq_nonneg (R:ℝ))) hE
      unfold A B C E at *
      linarith only [ht, hn]

end BirkhoffMix.InfiniteGraphHyp
