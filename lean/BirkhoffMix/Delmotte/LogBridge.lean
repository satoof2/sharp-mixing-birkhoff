module
public import BirkhoffMix.Delmotte.Moser
public import BirkhoffMix.Delmotte.WeightedShort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph

private theorem log_ordered {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hab : a ≤ b) :
    min (s^2) (t^2) * (Real.log b - Real.log a)^2 ≤
      8 * ((b-a) * (s^2/a - t^2/b) + 2*(s-t)^2) := by
  let r := Real.sqrt (b/a)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr ((le_div_iff₀ ha).mpr (by simpa))
  have hp : 0 < r := by linarith
  have hsq : r^2 = b/a := Real.sq_sqrt (by positivity)
  have hl := Real.log_le_sub_one_of_pos hp
  change Real.log (Real.sqrt (b/a)) ≤ r - 1 at hl
  rw [Real.log_sqrt (by positivity), Real.log_div hb.ne' ha.ne'] at hl
  have ht' : t/r ≤ t := div_le_self ht hr
  have hu : s * ((Real.log b - Real.log a)/2) ≤ (s*r - t/r) + (t-s) := by
    linarith [mul_le_mul_of_nonneg_left hl hs]
  have hn := Real.log_le_log ha hab
  have hpow := pow_le_pow_left₀ (mul_nonneg hs (div_nonneg (sub_nonneg.mpr hn)
    (by norm_num : (0:ℝ) ≤ 2))) hu 2
  have he : (s*r - t/r)^2 = (b-a) * (s^2/a - t^2/b) + (s-t)^2 := by
    rw [sub_sq, mul_pow, div_pow, hsq]
    field_simp
    ring
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  linarith only [hpow, he, sq_nonneg ((s*r - t/r) - (t-s))]

theorem log_edge {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min (s^2) (t^2) * (Real.log b - Real.log a)^2 ≤
      8 * ((b-a) * (s^2/a - t^2/b) + 2*(s-t)^2) := by
  rcases le_total a b with h | h
  · exact log_ordered ha hb hs ht h
  have he := log_ordered hb ha ht hs h
  rw [min_comm, ← neg_sub (Real.log b), neg_sq, ← neg_sub s, neg_sq,
    ← neg_sub b, ← neg_sub (s^2/a), neg_mul_neg] at he
  exact he

/-- Logarithmic dissipation with the same minimum weight as WeightedPI. -/
theorem log_balance {V : Type*} (G : DelmotteGraph V) (S : Finset V) (u φ : V → ℝ)
    (hu : ∀ x ∈ S, 0 < u x) (hn : ∀ x ∈ S, 0 ≤ φ x)
    (hφ : ∀ x ∈ S, φ x ≠ 0 → G.neighbors x ⊆ S) :
    (∑ x ∈ S, ∑ y ∈ S, G.weight x y * min (φ x ^ 2) (φ y ^ 2) *
      (Real.log (u y) - Real.log (u x))^2) ≤
    16 * ((∑ x ∈ S, (φ x ^ 2 / u x) *
      ∑ y ∈ G.neighbors x, G.weight x y * (u y - u x)) +
      ∑ x ∈ S, ∑ y ∈ S, G.weight x y * (φ x - φ y)^2) := by
  have he := G.local_green S u (fun x ↦ φ x ^ 2 / u x)
    (fun x hx h ↦ hφ x hx fun hz ↦ h (by simp [hz]))
  rw [show (16 : ℝ) = 8 * 2 by norm_num, mul_assoc, mul_add 2, he]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
  linarith only [mul_le_mul_of_nonneg_left (log_edge (hu x hx) (hu y hy)
    (hn x hx) (hn y hy)) (G.weight_nonneg x y)]

/-- The rate of the unnormalized log mean controls its spatial energy. -/
theorem log_deriv {V : Type*} (G : DelmotteGraph V) {c : V} {r s e t : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution c r s e u) (ht : t ∈ Set.Icc s e)
    (hm : ∀ x ∈ G.ball c r, 0 < G.mass x) (hp : ∀ x ∈ G.ball c r, 0 < u t x)
    (φ : V → ℝ) (hn : ∀ x ∈ G.ball c r, 0 ≤ φ x)
    (hφ : ∀ x ∈ G.ball c r, φ x ≠ 0 → G.neighbors x ⊆ G.ball c r) :
    ∃ d : ℝ, HasDerivWithinAt
      (fun b ↦ ∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * Real.log (u b x)) d (Set.Icc s e) t ∧
      (∑ x ∈ G.ball c r, ∑ y ∈ G.ball c r, G.weight x y * min (φ x ^ 2) (φ y ^ 2) *
        (Real.log (u t y) - Real.log (u t x))^2) ≤
      16 * (d + ∑ x ∈ G.ball c r, ∑ y ∈ G.ball c r, G.weight x y * (φ x - φ y)^2) := by
  refine ⟨_, ?_, G.log_balance _ (u t) φ hp hn hφ⟩
  apply HasDerivWithinAt.fun_sum
  intro x hx
  have hd := ((hu.2 t ht x hx).log (hp x hx).ne').const_mul (G.mass x * φ x ^ 2)
  convert hd using 1
  have hm' := (hm x hx).ne'
  field_simp

variable {V : Type*} (G : DelmotteGraph V)

def radial (c : V) (R : ℕ) (x : V) : ℝ := 1 - (G.distance c x : ℝ) / R

theorem radial_support (c : V) {R : ℕ} (hR : 0 < R) (x : V)
    (hx : x ∈ G.ball c R) (hn : G.radial c R x ≠ 0) : G.neighbors x ⊆ G.ball c R := by
  have hl : G.distance c x ≤ R := by exact_mod_cast G.mem_ball.mp hx
  have hne : G.distance c x ≠ R := by
    intro he
    exact hn (by simp [radial, he, div_self (Nat.cast_ne_zero.mpr hR.ne' : (R : ℝ) ≠ 0)])
  intro y hy
  have ht : G.distance c y ≤ G.distance c x + G.distance x y :=
    G.connected_graph.dist_triangle
  have hd := G.distance_le_one hy
  exact G.mem_ball.mpr (by exact_mod_cast (show G.distance c y ≤ R by omega))

theorem radial_cost (c : V) (R : ℕ) :
    (∑ x ∈ G.ball c R, ∑ y ∈ G.ball c R, G.weight x y *
      (G.radial c R x - G.radial c R y)^2) ≤ G.volume c R / (R : ℝ)^2 := by
  classical
  rw [volume, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let S := G.ball c R ∪ G.neighbors x
  have hw : (∑ y ∈ S, G.weight x y) = G.mass x := by
    symm
    apply Finset.sum_subset (Finset.subset_union_right (s₁ := G.ball c R))
    intro y _ hy
    exact le_antisymm (not_lt.mp (mt G.mem_neighbors.mpr hy)) (G.weight_nonneg x y)
  rw [← hw, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  refine le_trans (b := ∑ y ∈ G.ball c R, G.weight x y / (R : ℝ)^2)
    (Finset.sum_le_sum fun y _ ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left fun y _ _ ↦ div_nonneg (G.weight_nonneg x y) (sq_nonneg _))
  by_cases hy : y ∈ G.neighbors x
  · have h₁ : G.distance c y ≤ G.distance c x + G.distance x y :=
      G.connected_graph.dist_triangle
    have h₂ : G.distance c x ≤ G.distance c y + G.distance y x :=
      G.connected_graph.dist_triangle
    have he : G.distance y x = G.distance x y := SimpleGraph.dist_comm
    have hd := G.distance_le_one hy
    have hl : (G.distance c y : ℝ) ≤ G.distance c x + (1 : ℝ) := by exact_mod_cast
      (show G.distance c y ≤ G.distance c x + 1 by omega)
    have hr : (G.distance c x : ℝ) ≤ G.distance c y + (1 : ℝ) := by exact_mod_cast
      (show G.distance c x ≤ G.distance c y + 1 by omega)
    rw [show G.radial c R x - G.radial c R y =
      ((G.distance c y : ℝ) - G.distance c x) / R by unfold radial; ring,
      div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_of_le_one_right (G.weight_nonneg x y)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · have hz := le_antisymm (not_lt.mp (mt G.mem_neighbors.mpr hy)) (G.weight_nonneg x y)
    simp [hz]

/-- The drift correction is the volume of the ball divided by R². -/
theorem log_variance {C : ℝ} (hC : 0 ≤ C) (hPI : G.WeightedPI C)
    {c : V} {R : ℕ} (hR : 0 < R) {s e t : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution c R s e u) (ht : t ∈ Set.Icc s e)
    (hm : ∀ x ∈ G.ball c R, 0 < G.mass x) (hp : ∀ x ∈ G.ball c R, 0 < u t x) :
    ∃ d : ℝ, HasDerivWithinAt
      (fun b ↦ ∑ x ∈ G.ball c R, G.mass x * G.cutoffSq c R x * Real.log (u b x))
      d (Set.Icc s e) t ∧
      (∑ x ∈ G.ball c R, G.mass x * G.cutoffSq c R x *
        (Real.log (u t x) - G.cutoffMean c R (fun y ↦ Real.log (u t y)))^2) ≤
      C * (R : ℝ)^2 * (16 * (d + G.volume c R / (R : ℝ)^2)) := by
  have hn (x : V) (hx : x ∈ G.ball c R) : 0 ≤ G.radial c R x :=
    sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < R)).mpr (G.mem_ball.mp hx))
  obtain ⟨d, hd, he⟩ := G.log_deriv hu ht hm hp _ hn (G.radial_support c hR)
  refine ⟨d, hd, (hPI c R hR (fun y ↦ Real.log (u t y))).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (G.radial_cost c R) d) (by norm_num))

/-- The corrected log mean is monotone even before applying Poincaré. -/
theorem corrected_log_monotone {c : V} {R : ℕ} (hR : 0 < R)
    {s e : ℝ} {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution c R s e u)
    (hm : ∀ x ∈ G.ball c R, 0 < G.mass x)
    (hp : ∀ t ∈ Set.Icc s e, ∀ x ∈ G.ball c R, 0 < u t x) :
    MonotoneOn (fun t ↦ (∑ x ∈ G.ball c R, G.mass x * G.cutoffSq c R x *
      Real.log (u t x)) + t * (G.volume c R / (R : ℝ)^2)) (Set.Icc s e) := by
  let F (t : ℝ) := (∑ x ∈ G.ball c R, G.mass x * G.cutoffSq c R x *
    Real.log (u t x)) + t * (G.volume c R / (R : ℝ)^2)
  have H (t : ℝ) (ht : t ∈ Set.Icc s e) :
      ∃ d : ℝ, HasDerivWithinAt F d (Set.Icc s e) t ∧ 0 ≤ d := by
    have hn (x : V) (hx : x ∈ G.ball c R) : 0 ≤ G.radial c R x :=
      sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < R)).mpr (G.mem_ball.mp hx))
    obtain ⟨d, hd, he⟩ := G.log_deriv hu ht hm (hp t ht) _ hn (G.radial_support c hR)
    have hpos := le_trans (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (G.weight_nonneg x y)
        (le_min (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)) he
    refine ⟨_, hd.add (((hasDerivAt_id' t).mul_const
      (G.volume c R / (R : ℝ)^2)).hasDerivWithinAt), ?_⟩
    rw [one_mul]
    linarith only [hpos, G.radial_cost c R]
  change MonotoneOn F _
  apply monotoneOn_of_deriv_nonneg (convex_Icc s e)
  · exact fun t ht ↦ (H t ht).choose_spec.1.continuousWithinAt
  · exact fun t ht ↦ ((H t (interior_subset ht)).choose_spec.1.mono
      interior_subset).differentiableWithinAt
  · intro t ht
    obtain ⟨d, hd, hn⟩ := H t (interior_subset ht)
    rwa [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]

end BirkhoffMix.DelmotteGraph

namespace BirkhoffMix.InfiniteGraphHyp

/-- The variance bound for a positive solution uses only the graph hypotheses. -/
theorem log_variance {V : Type*} {G : DelmotteGraph V} {D P α : ℝ}
    (h : InfiniteGraphHyp G D P α) (hD : 0 < D) (hP : 0 < P) (ha : 0 < α)
    {c : V} {R : ℕ} (hR : 0 < R) {s e t : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution c R s e u) (ht : t ∈ Set.Icc s e)
    (hp : ∀ x ∈ G.ball c R, 0 < u t x) :
    ∃ d : ℝ, HasDerivWithinAt
      (fun b ↦ ∑ x ∈ G.ball c R, G.mass x * G.cutoffSq c R x * Real.log (u b x))
      d (Set.Icc s e) t ∧
      (∑ x ∈ G.ball c R, G.mass x * G.cutoffSq c R x *
        (Real.log (u t x) - G.cutoffMean c R (fun y ↦ Real.log (u t y)))^2) ≤
      weightedConstant D P α * (R : ℝ)^2 * (16 * (d + G.volume c R / (R : ℝ)^2)) :=
  G.log_variance (weightedConstant_pos hD hP ha).le (h.weightedPI hD.le hP.le ha)
    hR hu ht (fun x _ ↦ G.mass_pos (h.loops x).1) hp

end BirkhoffMix.InfiniteGraphHyp
