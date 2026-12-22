module
public import BirkhoffMix.Iterated
public import BirkhoffMix.Obstruction
import BirkhoffMix.Delmotte.Handoff

/-!
# First passage on every finite table space

A lower bound on the transition density after k n steps suffices at any
positive margin. The bound may depend on both parameters. This permits
using the actual first passage times when the dimension and margin grow
together, without interchanging the limits in the profile theorem.
-/
public section
namespace BirkhoffMix.Iterated

open Filter Finset
open scoped Classical Topology
variable {k n : ℕ}

private theorem positive_block (hk : 2 ≤ k) (hn : 0 < n) :
    ∃ l ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : Table k n, l ≤ walkDensity (k*n) x y := by
  obtain ⟨c, C, hc, _, hg⟩ := (uniformFiniteGaussianAndPHI k hk).gaussian_bounds
  have hm : 0 < k*n := Nat.mul_pos (by omega) hn
  have pos (x y : Table k n) : 0 < walkDensity (k*n) x y := by
    have hd : (graph k n).dist x y ≤ k*n :=
      (SimpleGraph.dist_le_diam
        (SimpleGraph.connected_iff_ediam_ne_top.mp (graph_connected k n))).trans (graph_diam_le k n)
    have hv : 0 < graphVolume x (Real.sqrt (k*n : ℕ)) :=
      lt_of_lt_of_le zero_lt_one (graphVolume_one_le _ (Real.sqrt_nonneg _))
    have hb := (hg n hn (k*n) hm x y).1 hd
    unfold walkDensity
    exact mul_pos (by positivity) (lt_of_lt_of_le
      (mul_pos (div_pos hc hv) (Real.exp_pos _)) hb.1)
  obtain ⟨p, _, hp⟩ := univ.exists_min_image
    (fun p : Table k n × Table k n => walkDensity (k*n) p.1 p.2) univ_nonempty
  exact ⟨min (walkDensity (k*n) p.1 p.2) 1, ⟨lt_min (pos _ _) one_pos, min_le_right _ _⟩,
    fun x y => (min_le_left _ _).trans (hp (x, y) (mem_univ _))⟩

/-- A common time at which all starts have reached any positive level. -/
theorem exists_uniform_hit (hk : 2 ≤ k) (hn : 0 < n) {α : ℝ} (ha : 0 < α) :
    ∃ m, ∀ x : Table k n, discTV x m ≤ α := by
  obtain ⟨l, ⟨hl, hl'⟩, hb⟩ := positive_block hk hn
  have hq : 0 ≤ 1-l := sub_nonneg.mpr hl'
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq
    (sub_lt_self 1 hl)).eventually (gt_mem_nhds ha)).exists
  refine ⟨k*n*j, fun x => le_trans ?_ hj.le⟩
  suffices ∀ i : ℕ, discTV x (k*n*i) ≤ (1-l)^i from this j
  intro i
  induction i with
  | zero => rw [pow_zero]; exact (Profile.tv_bounds hk _ _).2
  | succ i ih =>
    rw [Nat.mul_succ, pow_succ']
    exact (Crossing.doeblin x _ _ hb).trans (mul_le_mul_of_nonneg_left ih hq)

/-- The discrete time used in the iterated theorem is attained, for every n > 0. -/
theorem first_passage (hk : 2 ≤ k) (hn : 0 < n) {α : ℝ} (ha : 0 < α) (σ : MixStart) :
    IsLeast {m : ℕ | distance σ k n m ≤ α} (steps σ k n α) := by
  obtain ⟨m, hm⟩ := exists_uniform_hit hk hn ha
  have hf (x : Table k n) : ∃ i, discTV x i ≤ α := ⟨m, hm x⟩
  exact ⟨(steps_le_iff hk hf σ _).mp le_rfl, fun i hi => (steps_le_iff hk hf σ i).mpr hi⟩

/-- The diagonal n = k diverges for the very same steps used in IteratedTime. -/
theorem diagonal_diverges (σ : MixStart) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (steps σ k k α : ℝ) / (k : ℝ)^3) atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  filter_upwards [(obstruction (1/2) (by constructor <;> norm_num)).2 α ha C,
    eventually_ge_atTop 2] with k bound hk
  have hit : distance σ k k (steps σ k k α) ≤ α :=
    (first_passage hk (by omega : 0 < k) ha.1 σ).1
  apply (bound _ ?_).le
  cases σ with
  | vertex => exact Or.inl hit
  | worst =>
    right
    simp only [distance, statistic, sup'_le_iff, mem_univ, true_implies] at hit
    exact hit

end BirkhoffMix.Iterated
