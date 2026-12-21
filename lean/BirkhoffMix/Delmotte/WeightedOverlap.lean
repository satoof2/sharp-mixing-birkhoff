module
public import BirkhoffMix.Delmotte.WeightedProof

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph
open scoped Classical
variable {V : Type*} {G : DelmotteGraph V} {D : ℝ}

/-- At one scale, the centers may coincide. Weighting each contribution
by the mass of its starting vertex avoids counting the paths separately. -/
theorem Doubling.moving_overlap (h : G.Doubling D) (hD : 0 ≤ D)
    (hl : ∀ x, 0 < G.weight x x) (S : Finset V) (c : V → V)
    {r : ℝ} (hr : 0 < r) (hc : ∀ x ∈ S, (G.distance x (c x) : ℝ) ≤ 16*r)
    (y : V) :
    (∑ x ∈ S, if y ∈ G.ball (c x) (4*r) then
      G.mass x / G.volume (c x) (r/2) else 0) ≤ D^6 := by
  let T := S.filter (fun x ↦ y ∈ G.ball (c x) (4*r))
  have hs : T ⊆ G.ball y (20*r) := by
    intro x hx
    obtain ⟨hxs, hy⟩ := Finset.mem_filter.mp hx
    have ht : (G.distance x y : ℝ) ≤ G.distance x (c x) + (G.distance (c x) y : ℝ) := by
      exact_mod_cast G.connected_graph.dist_triangle (u := x) (v := c x) (w := y)
    apply G.mem_ball.mpr
    rw [show G.distance y x = G.distance x y from SimpleGraph.dist_comm]
    linarith [hc x hxs, G.mem_ball.mp hy]
  rw [← Finset.sum_filter]
  have hv := G.volume_pos (show 0 ≤ 20*r by positivity) (hl y)
  apply (mul_le_mul_iff_left₀ hv).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ T, D^6 * G.mass x := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hy := G.mem_ball.mp (Finset.mem_filter.mp hx).2
      have hv' := G.volume_pos (show 0 ≤ r/2 by positivity) (hl (c x))
      have hh := h.volume_compare_dyadic hD (c x) y (R := 20*r)
        (show 0 < r/2 by positivity) 6 (by norm_num; linarith)
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hv').mpr
      linarith only [mul_le_mul_of_nonneg_left hh (G.mass_nonneg x)]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun x _ _ ↦ G.mass_nonneg x)) (by positivity)

/-- Summing the local energies costs a uniform factor at each scale. -/
theorem Doubling.moving_energy (h : G.Doubling D) (hD : 0 ≤ D)
    (hl : ∀ x, 0 < G.weight x x) (S : Finset V) (c : V → V)
    {r : ℝ} (hr : 0 < r) (hc : ∀ x ∈ S, (G.distance x (c x) : ℝ) ≤ 16*r)
    (o : V) (R : ℕ) (f : V → ℝ)
    (hs : ∀ x ∈ S, G.ball (c x) (4*r) ⊆ G.ball o R) :
    (∑ x ∈ S, G.mass x / G.volume (c x) (r/2) *
      G.cutoffEnergyOn o R (G.ball (c x) (4*r)) f) ≤
      D^6 * G.cutoffEnergy o R f := by
  let B := G.ball o R
  let A (x : V) := G.ball (c x) (4*r)
  let w (x : V) := G.mass x / G.volume (c x) (r/2)
  let e (y z : V) := G.weight y z * min (G.cutoffSq o R y) (G.cutoffSq o R z) *
    (f z - f y)^2
  let E (y : V) := ∑ z ∈ B, e y z
  have hn (y z : V) : 0 ≤ e y z := mul_nonneg (mul_nonneg (G.weight_nonneg y z)
    (le_min (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ B, (if y ∈ A x then w x else 0) * E y := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
      have hf : B.filter (fun y ↦ y ∈ A x) = A x := by
        ext y
        exact Finset.mem_filter.trans ⟨And.right, fun hy ↦ ⟨hs x hx hy, hy⟩⟩
      rw [hf, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (G.mass_nonneg x) (G.volume_nonneg _ _))
      exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (hs x hx) (fun z _ _ ↦ hn y z)
    _ ≤ _ := by
      rw [Finset.sum_comm, cutoffEnergy, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h.moving_overlap hD hl S c hr hc y)
        (Finset.sum_nonneg fun z _ ↦ hn y z)

/-- Weight the telescoping differences by the scale, so a chain of total
length L gives L² without a factor counting its levels. -/
theorem scale_chain_variance (S : Finset V) (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (a : ℕ → V → ℝ) {n : ℕ} (hn : 0 < n) (r : ℕ → ℝ)
    (hr : ∀ i ∈ Finset.range n, 0 < r i) {K : ℝ}
    (hstep : ∀ i ∈ Finset.range n,
      (∑ x ∈ S, w x * (a i x - a (i+1) x)^2) ≤ K * (r i)^2) :
    (∑ x ∈ S, w x * (a 0 x - a n x)^2) ≤ K * (∑ i ∈ Finset.range n, r i)^2 := by
  let L := ∑ i ∈ Finset.range n, r i
  have hL : 0 < L := Finset.sum_pos hr ⟨0, Finset.mem_range.mpr hn⟩
  calc
    _ ≤ ∑ x ∈ S, ∑ i ∈ Finset.range n, w x * (a i x - a (i+1) x)^2 / r i * L := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have he := Finset.sq_sum_div_le_sum_sq_div (Finset.range n)
        (fun i ↦ a i x - a (i+1) x) hr
      rw [Finset.sum_range_sub' (fun i ↦ a i x)] at he
      have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp he) (hw x hx)
      simpa only [Finset.sum_mul, Finset.mul_sum, mul_div_assoc, mul_assoc] using hh
    _ ≤ ∑ i ∈ Finset.range n, K * r i * L := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hL.le
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← div_eq_mul_inv, div_le_iff₀ (hr i hi), mul_assoc, ← sq]
      exact hstep i hi
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold L; ring

/-- Reduction to one estimate per scale. The final common value need
not be the cutoff mean, since the latter minimizes the variance. -/
theorem weightedPI_of_scale_chain {K L : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x, 0 < G.weight x x)
    (chains : ∀ (o : V) (R : ℕ), 0 < R → ∀ f : V → ℝ,
      ∃ (n : ℕ) (r : ℕ → ℝ) (a : ℕ → V → ℝ) (b : ℝ),
        0 < n ∧ (∀ i ∈ Finset.range n, 0 < r i) ∧
        (∑ i ∈ Finset.range n, r i) ≤ L * R ∧ a 0 = f ∧
        (∀ x ∈ G.ball o R, G.cutoffSq o R x ≠ 0 → a n x = b) ∧
        ∀ i ∈ Finset.range n,
          (∑ x ∈ G.ball o R, G.mass x * G.cutoffSq o R x * (a i x - a (i+1) x)^2) ≤
            K * G.cutoffEnergy o R f * (r i)^2) :
    G.WeightedPI (K * L^2) := by
  intro o R hR f
  obtain ⟨n, r, a, b, hn, hr, hs, h₀, hb, hstep⟩ := chains o R hR f
  have he : 0 ≤ G.cutoffEnergy o R f := G.cutoffEnergyOn_nonneg o R _ f
  apply (G.cutoffMean_minimizes o R f (hl o) b).trans
  have hc := scale_chain_variance (G.ball o R) (fun x ↦ G.mass x * G.cutoffSq o R x)
    (fun x _ ↦ mul_nonneg (G.mass_nonneg x) (sq_nonneg _)) a hn r hr hstep
  refine le_trans ?_ (hc.trans ?_)
  · refine Finset.sum_le_sum fun x hx ↦ ?_
    by_cases hz : G.cutoffSq o R x = 0
    · simp [hz]
    · rw [h₀, hb x hx hz]
  · have hp := pow_le_pow_left₀ (Finset.sum_nonneg fun i hi ↦ (hr i hi).le) hs 2
    exact (mul_le_mul_of_nonneg_left hp (mul_nonneg hK he)).trans_eq (by ring)

end BirkhoffMix.DelmotteGraph
