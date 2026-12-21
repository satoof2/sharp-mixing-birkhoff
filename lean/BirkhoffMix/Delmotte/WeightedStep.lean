module
public import BirkhoffMix.Delmotte.WeightedOverlap

@[expose] public section
noncomputable section
namespace BirkhoffMix
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ}

theorem DelmotteGraph.overlap_mass (G : DelmotteGraph V)
    {o x c : V} {R : ℕ} (hR : 0 < R) {r : ℝ} (hr : 0 < r)
    (hroom : 4*r ≤ (R : ℝ) - G.distance o c)
    (hx : G.distance o c ≤ G.distance o x) (hxR : x ∈ G.ball o R)
    {S : Finset V} (hs : G.ball c (r/2) ⊆ S) :
    G.volume c (r/2) * G.cutoffSq o R x ≤ 4 * G.cutoffMassOn o R S := by
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  have ht : (G.distance o c : ℝ) ≤ G.distance o x := by exact_mod_cast hx
  have hn := G.mem_ball.mp hxR
  have hb : 1 - (G.distance o x : ℝ)/R ≤ 2 * (((R : ℝ)-G.distance o c)/(2*R)) := by
    field_simp
    linarith
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hp).mpr hn)) hb 2
  rw [volume, Finset.sum_mul, cutoffMassOn]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun y _ _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have h := (G.cutoffSq_local_comparison hR hr hroom
    (G.ball_mono (by linarith : r/2 ≤ 2*r) hy)).2.1
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (G.mass_nonneg y)
  unfold cutoffSq at *
  linarith

namespace InfiniteGraphHyp
variable (h : InfiniteGraphHyp G D P α)
include h

/-- One comparison between overlapping balls along an inward path. -/
theorem inward_step (hP : 0 ≤ P) {o x c d : V} {R : ℕ} (hR : 0 < R)
    {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) (hs' : s ≤ 3*r/2)
    (hroom : 4*r ≤ (R : ℝ) - G.distance o c)
    (hroom' : 4*s ≤ (R : ℝ) - G.distance o d)
    (hx : G.distance o c ≤ G.distance o x) (hxR : x ∈ G.ball o R)
    (hd : (G.distance c d : ℝ) + r/2 ≤ s) (f : V → ℝ) :
    G.mass x * G.cutoffSq o R x *
      (G.cutoffMeanOn o R (G.ball c r) f - G.cutoffMeanOn o R (G.ball d s) f)^2 ≤
      (234*P*r^2) * (G.mass x / G.volume c (r/2) *
        G.cutoffEnergyOn o R (G.ball c (4*r)) f) := by
  classical
  have hsub : G.ball c (r/2) ⊆ G.ball c r ∩ G.ball d s := by
    intro y hy
    refine Finset.mem_inter.mpr ⟨G.ball_mono (by linarith) hy, G.mem_ball.mpr ?_⟩
    have ht : (G.distance d y : ℝ) ≤ G.distance d c + (G.distance c y : ℝ) := by
      exact_mod_cast G.connected_graph.dist_triangle (u := d) (v := c) (w := y)
    rw [show G.distance d c = G.distance c d from SimpleGraph.dist_comm] at ht
    linarith [G.mem_ball.mp hy]
  have hsub' : G.ball d (2*s) ⊆ G.ball c (4*r) := by
    intro y hy
    have ht : (G.distance c y : ℝ) ≤ G.distance c d + (G.distance d y : ℝ) := by
      exact_mod_cast G.connected_graph.dist_triangle (u := c) (v := d) (w := y)
    exact G.mem_ball.mpr (by linarith [G.mem_ball.mp hy])
  have ha := G.overlap_mass hR hr hroom hx hxR hsub
  have hb := G.cutoffMeanOn_difference o R (G.ball c r) (G.ball d s) f
  have hu := (h.weighted_local_poincare hP hR hr hroom f).trans
    (mul_le_mul_of_nonneg_left (G.cutoffEnergyOn_mono o R
      (G.ball_mono (by linarith : 2*r ≤ 4*r)) f) (by positivity))
  have hv := (h.weighted_local_poincare hP hR (hr.trans_le hs) hroom' f).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.le.trans hs) hs' 2)
      (by positivity : 0 ≤ 9*P)) (G.cutoffEnergyOn_mono o R hsub' f)
      (G.cutoffEnergyOn_nonneg _ _ _ _) (by positivity))
  have hp := G.volume_pos (show 0 ≤ r/2 by positivity) (h.loops c).1
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hp]
  have hw := mul_le_mul_of_nonneg_right ha (sq_nonneg
    (G.cutoffMeanOn o R (G.ball c r) f - G.cutoffMeanOn o R (G.ball d s) f))
  have hm := G.mass_nonneg x
  linarith only [mul_le_mul_of_nonneg_left hw hm, mul_le_mul_of_nonneg_left hb hm,
    mul_le_mul_of_nonneg_left hu hm, mul_le_mul_of_nonneg_left hv hm]

/-- One level of the scale chain, with constants independent of depth. -/
theorem inward_level (hD : 0 ≤ D) (hP : 0 ≤ P) {o : V} {R : ℕ} (hR : 0 < R)
    {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) (hs' : s ≤ 3*r/2)
    (c d : V → V)
    (hc : ∀ x ∈ G.ball o R, (G.distance x (c x) : ℝ) ≤ 16*r)
    (hroom : ∀ x ∈ G.ball o R, 4*r ≤ (R : ℝ) - G.distance o (c x))
    (hroom' : ∀ x ∈ G.ball o R, 4*s ≤ (R : ℝ) - G.distance o (d x))
    (hx : ∀ x ∈ G.ball o R, G.distance o (c x) ≤ G.distance o x)
    (hd : ∀ x ∈ G.ball o R, (G.distance (c x) (d x) : ℝ) + r/2 ≤ s)
    (f : V → ℝ) :
    (∑ x ∈ G.ball o R, G.mass x * G.cutoffSq o R x *
      (G.cutoffMeanOn o R (G.ball (c x) r) f - G.cutoffMeanOn o R (G.ball (d x) s) f)^2) ≤
      (234*P*D^6) * G.cutoffEnergy o R f * r^2 := by
  have hsub (x : V) (hy : x ∈ G.ball o R) : G.ball (c x) (4*r) ⊆ G.ball o R := by
    intro y hz
    have ht : (G.distance o y : ℝ) ≤ G.distance o (c x) + (G.distance (c x) y : ℝ) := by
      exact_mod_cast G.connected_graph.dist_triangle (u := o) (v := c x) (w := y)
    exact G.mem_ball.mpr (by linarith [G.mem_ball.mp hz, hroom x hy])
  have he := h.doubling.moving_energy hD (fun x ↦ (h.loops x).1) _ c hr hc o R f hsub
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 234*P*r^2)).trans_eq (by ring))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x hy ↦ h.inward_step hP hR hr hs hs'
    (hroom x hy) (hroom' x hy) (hx x hy) hy (hd x hy) f

omit h in
theorem inward_centers (G : DelmotteGraph V) (o : V) :
    ∃ c : ℕ → V → V, (∀ x, c 0 x = x) ∧
      (∀ j x, G.distance o x ≤ j → c j x = o) ∧
      (∀ j x, G.distance o (c j x) ≤ G.distance o x - j) ∧
      (∀ j k x, j ≤ k → G.distance (c j x) (c k x) ≤ k-j) := by
  choose p hp using fun x ↦ G.connected_graph.exists_walk_length_eq_dist x o
  refine ⟨fun j x ↦ (p x).getVert j, fun x ↦ by simp, ?_, ?_, ?_⟩
  · intro j x hx
    apply (p x).getVert_of_length_le
    rw [hp, SimpleGraph.dist_comm]
    exact hx
  · intro j x
    have he := SimpleGraph.dist_le ((p x).drop j)
    rw [SimpleGraph.Walk.drop_length, hp, SimpleGraph.dist_comm (u := x) (v := o)] at he
    unfold DelmotteGraph.distance
    rw [SimpleGraph.dist_comm]
    exact he
  · intro j k x hj
    have he := SimpleGraph.dist_le (((p x).drop j).take (k-j))
    have he' := he.trans (show (((p x).drop j).take (k-j)).length ≤ k-j by simp)
    simpa [DelmotteGraph.distance, Nat.add_sub_of_le hj, Nat.sub_add_cancel hj] using he'

omit h in
theorem inward_schedule (R : ℕ) (hR : 8 ≤ R) :
    ∃ (n : ℕ) (j : ℕ → ℕ), j 0 = 8 ∧ j n = R ∧
      (∀ i < n, 8 ≤ j i ∧ j i ≤ j (i+1) ∧ j (i+1) ≤ R ∧ 8*(j (i+1)-j i) ≤ j i) ∧
      (∑ i ∈ Finset.range n, j i) ≤ 18*R := by
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    by_cases he : R = 8
    · exact ⟨0, fun _ ↦ 8, rfl, he.symm, by simp, by simp⟩
    let k := R - R / 9
    have hk : 8 ≤ k := by unfold k; omega
    have hlt : k < R := by unfold k; omega
    obtain ⟨n, j, h₀, hn, hs, ht⟩ := ih k hlt hk
    let J (i : ℕ) := if i ≤ n then j i else R
    refine ⟨n+1, J, by simp [J, h₀], by simp [J], ?_, ?_⟩
    · intro i hi
      by_cases hi' : i = n
      · subst i
        rw [show J n = k by simp [J, hn], show J (n+1) = R by simp [J]]
        unfold k
        omega
      · have h1 : i < n := by omega
        have h2 := hs i h1
        rw [show J i = j i by simp [J, h1.le], show J (i+1) = j (i+1) by simp [J, h1]]
        omega
    · rw [Finset.sum_range_succ, show J n = k by simp [J, hn]]
      have hh : (∑ i ∈ Finset.range n, J i) = ∑ i ∈ Finset.range n, j i :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi).le
      rw [hh]
      unfold k at *
      omega

omit h in
/-- The same sequence of scales works for the weighted Poincaré inequality
and for inward averages stopped at any prescribed depth N. -/
theorem inward_chain (S : Finset V) (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (a : ℕ → V → ℝ) {N : ℕ} (hN : 8 ≤ N) {K : ℝ} (hk : 0 ≤ K)
    (step : ∀ j l : ℕ, 8 ≤ j → j ≤ l → l ≤ N → 8 * (l-j) ≤ j →
      (∑ x ∈ S, w x * (a j x - a l x)^2) ≤ K * ((j : ℝ)/4)^2) :
    (∑ x ∈ S, w x * (a 8 x - a N x)^2) ≤ K * (18*(N : ℝ)/4)^2 := by
  obtain ⟨n, j, hj, hlast, hs, hsum⟩ := inward_schedule N hN
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) :
      (∑ x ∈ S, w x * (a (j i) x - a (j (i+1)) x)^2) ≤ K * ((j i : ℝ)/4)^2 := by
    obtain ⟨hp, hl, hu, hm⟩ := hs i (Finset.mem_range.mp hi)
    exact step _ _ hp hl hu hm
  have hb : (∑ x ∈ S, w x * (a (j 0) x - a (j n) x)^2) ≤ K * (18*(N : ℝ)/4)^2 := by
    by_cases hn : n = 0
    · simp only [hn, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
      positivity
    have hr (i : ℕ) (hi : i ∈ Finset.range n) : 0 < (j i : ℝ)/4 := by
      have hp := (hs i (Finset.mem_range.mp hi)).1
      have : 0 < j i := by omega
      positivity
    apply (DelmotteGraph.scale_chain_variance S w hw (fun i ↦ a (j i)) (Nat.pos_of_ne_zero hn) (fun i ↦ (j i : ℝ)/4) hr hstep).trans
    apply mul_le_mul_of_nonneg_left _ hk
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun i hi ↦ (hr i hi).le)
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact_mod_cast hsum
  rwa [hj, hlast] at hb

theorem inward_comparison (hD : 0 ≤ D) (hP : 0 ≤ P) (o : V)
    {R : ℕ} (hR : 8 ≤ R) (f : V → ℝ) :
    ∃ c : V → V, (∀ x, G.distance x (c x) ≤ 8) ∧
      (∀ x, G.distance o (c x) ≤ G.distance o x - 8) ∧
      (∑ x ∈ G.ball o R, G.mass x * G.cutoffSq o R x *
        (G.cutoffMeanOn o R (G.ball (c x) 2) f -
          G.cutoffMeanOn o R (G.ball o ((R : ℝ)/4)) f)^2) ≤
        234*P*D^6 * G.cutoffEnergy o R f * (18*(R : ℝ)/4)^2 := by
  obtain ⟨c, h₀, hend, hdepth, hdist⟩ := inward_centers G o
  have hc (k : ℕ) (x : V) : G.distance x (c k x) ≤ k := by
    simpa [h₀] using hdist 0 k x (Nat.zero_le k)
  refine ⟨c 8, hc 8, hdepth 8, ?_⟩
  let a (i : ℕ) (x : V) := G.cutoffMeanOn o R (G.ball (c i x) ((i : ℝ)/4)) f
  let w (x : V) := G.mass x * G.cutoffSq o R x
  let K := 234*P*D^6 * G.cutoffEnergy o R f
  have he : 0 ≤ G.cutoffEnergy o R f := G.cutoffEnergyOn_nonneg o R _ f
  have hk : 0 ≤ K := by unfold K; positivity
  have room (k : ℕ) (hle : k ≤ R) (x : V) (hx : x ∈ G.ball o R) :
      4*((k : ℝ)/4) ≤ (R : ℝ) - G.distance o (c k x) := by
    have hd : G.distance o x ≤ R := by exact_mod_cast G.mem_ball.mp hx
    have ht := hdepth k x
    have hu : (k : ℝ) + G.distance o (c k x) ≤ R := by
      exact_mod_cast (show k + G.distance o (c k x) ≤ R by omega)
    linarith
  have hb : (∑ x ∈ G.ball o R, w x * (a 8 x - a R x)^2) ≤ K * (18*(R : ℝ)/4)^2 := by
    refine inward_chain _ w (fun x _ ↦ mul_nonneg (G.mass_nonneg x) (sq_nonneg _))
      a hR hk ?_
    intro i j hp hl hu hm
    have hp' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hl' : (i : ℝ) ≤ j := by exact_mod_cast hl
    have hm' : 8 * (j : ℝ) ≤ 9 * i := by
      exact_mod_cast (show 8 * j ≤ 9 * i by omega)
    refine h.inward_level hD hP (by omega) (by positivity) (by linarith) (by linarith)
      (c i) (c j) ?_ (room _ (hl.trans hu)) (room _ hu) ?_ ?_ f
    · intro x _
      have hh : (G.distance x (c i x) : ℝ) ≤ i := by exact_mod_cast hc i x
      linarith
    · exact fun x _ ↦ (hdepth _ x).trans (Nat.sub_le _ _)
    · intro x _
      have hh := hdist _ _ x hl
      have ht : 8 * (G.distance (c i x) (c j x) : ℝ) ≤ i := by
        exact_mod_cast (show 8 * G.distance (c i x) (c j x) ≤ i by omega)
      linarith
  refine le_trans (Finset.sum_le_sum fun x hx ↦ ?_) hb
  have hd : G.distance o x ≤ R := by exact_mod_cast G.mem_ball.mp hx
  norm_num [a, w, hend R x hd]

end InfiniteGraphHyp
end BirkhoffMix
