module
public import BirkhoffMix.Delmotte.CylinderStep
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace BirkhoffMix

namespace DelmotteGraph
open MeasureTheory Set
variable {V : Type*} {G : DelmotteGraph V}

/-- A fundamental theorem inequality on closed subintervals. -/
theorem integrate_lower {s e a b : ℝ} {F g : ℝ → ℝ}
    (hsub : Icc a b ⊆ Icc s e) (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, ∃ d : ℝ, HasDerivWithinAt F d (Icc s e) t ∧ g t ≤ d) :
    (∫ z in a..b, g z) ≤ F b - F a := by
  choose! d he hl using hd
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := d) hab
    (fun t ht ↦ ((he t ht).mono hsub).continuousWithinAt)
    (fun t ht ↦ (((he t (Ioo_subset_Icc_self ht)).mono hsub).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    hg.integrableOn_Icc (fun t ht ↦ hl t (Ioo_subset_Icc_self ht))

/-- Restrict a local solution while retaining the outer layer. -/
theorem ContinuousLocalSolution.restrict {o y : V} {R r a b s e : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R s e u)
    (hr : r + G.distance o y ≤ R) (ha : s ≤ a) (hb : b ≤ e) :
    G.ContinuousLocalSolution y r a b u := by
  have hi := Icc_subset_Icc ha hb
  exact ⟨fun t ht x hx ↦ hu.1 t (hi ht) x
    (G.ball_mono (by linarith : r + 1 + G.distance o y ≤ R+1)
      (G.ball_subset_shift o y _ hx)),
    fun t ht x hx ↦ (hu.2 t (hi ht) x (G.ball_mono hr
      (G.ball_subset_shift o y _ hx))).mono hi⟩

theorem ContinuousLocalSolution.add_const {o : V} {R s e k : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R s e u) (hk : 0 ≤ k) :
    G.ContinuousLocalSolution o R s e (fun t x ↦ u t x + k) := by
  refine ⟨fun t ht x hx ↦ add_nonneg (hu.1 t ht x hx) hk, ?_⟩
  intro t ht x hx
  simpa only [add_sub_add_right_eq_sub] using (hu.2 t ht x hx).add_const k

theorem ContinuousLocalSolution.cont {o : V} {R s e : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution o R s e u) {x : V} (hx : x ∈ G.ball o R) :
    ContinuousOn (fun t ↦ u t x) (Icc s e) :=
  fun t ht ↦ (hu.2 t ht x hx).continuousWithinAt

/-- The exponential integrating factor cancels the negative diagonal term. -/
theorem ContinuousLocalSolution.exp_deriv {o : V} {R s e t : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R s e u)
    (ht : t ∈ Icc s e) {x : V} (hx : x ∈ G.ball o R) (hm : 0 < G.mass x) :
    HasDerivWithinAt (fun z ↦ Real.exp z * u z x)
      (Real.exp t * ((∑ y ∈ G.neighbors x, G.weight x y * u t y) / G.mass x))
      (Icc s e) t := by
  have he := (Real.hasDerivAt_exp t).hasDerivWithinAt.fun_mul (hu.2 t ht x hx)
  have hf : (∑ y ∈ G.neighbors x, G.weight x y * (u t y - u t x)) =
      (∑ y ∈ G.neighbors x, G.weight x y * u t y) - G.mass x * u t x := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass]
  rw [hf, sub_div, mul_div_cancel_left₀ _ hm.ne'] at he
  convert he using 1
  ring

theorem ContinuousLocalSolution.exp_mono {o : V} {R s e : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R s e u)
    {x : V} (hx : x ∈ G.ball o R) (hm : 0 < G.mass x) :
    MonotoneOn (fun t ↦ Real.exp t * u t x) (Icc s e) := by
  intro a ha b hb hab
  have he : (∫ _z in a..b, (0:ℝ)) ≤ Real.exp b * u b x - Real.exp a * u a x := by
    refine integrate_lower (F := fun z ↦ Real.exp z * u z x)
      (Icc_subset_Icc ha.1 hb.2) hab continuousOn_const fun t ht ↦
        ⟨_, hu.exp_deriv (Icc_subset_Icc ha.1 hb.2 ht) hx hm, ?_⟩
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Finset.sum_nonneg fun y hy ↦
      mul_nonneg (G.weight_nonneg _ _) (hu.1 t (Icc_subset_Icc ha.1 hb.2 ht) y
        (G.neighbor_mem_ball_add_one hx hy))) hm.le)
  simpa only [intervalIntegral.integral_zero, sub_nonneg] using he

theorem ContinuousLocalSolution.log_time {o : V} {R s e a b : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R s e u)
    {x : V} (hx : x ∈ G.ball o R) (hm : 0 < G.mass x)
    (ha : a ∈ Icc s e) (hb : b ∈ Icc s e) (hab : a ≤ b)
    (hpa : 0 < u a x) (hpb : 0 < u b x) :
    a + Real.log (u a x) ≤ b + Real.log (u b x) := by
  have ht := Real.log_le_log (mul_pos (Real.exp_pos _) hpa) (hu.exp_mono hx hm ha hb hab)
  simpa only [Real.log_mul (Real.exp_pos _).ne' hpa.ne',
    Real.log_mul (Real.exp_pos _).ne' hpb.ne', Real.log_exp] using ht

end DelmotteGraph
namespace InfiniteGraphHyp
open Set
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ}
    (h : InfiniteGraphHyp G D P α)
include h

/-- A single continuous-time step, with a freely chosen time interval. -/
theorem continuous_neighbor (hα : 0 < α) {o x y : V} {R s e a b : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R s e u)
    (hx : x ∈ G.ball o R) (hy : y ∈ G.ball o R) (hw : 0 < G.weight y x)
    (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ e) :
    (b-a) * (α * (Real.exp a * u a x)) ≤ Real.exp b * u b y := by
  have hsub := Icc_subset_Icc ha hb
  have hm := G.mass_pos (h.loops y).1
  have hlo : ∀ t ∈ Icc a b, α * (Real.exp a * u a x) ≤
      Real.exp t * ((∑ z ∈ G.neighbors y, G.weight y z * u t z) / G.mass y) := by
    intro t ht
    have ht' := hsub ht
    have hn (z : V) (hz : z ∈ G.neighbors y) := hu.1 t ht' z
      (G.neighbor_mem_ball_add_one hy hz)
    have he := hu.exp_mono hx (G.mass_pos (h.loops x).1)
      ⟨ha,hab.trans hb⟩ ht' ht.1
    have hh : α * u t x ≤ (∑ z ∈ G.neighbors y, G.weight y z * u t z) / G.mass y := by
      rw [le_div_iff₀ hm]
      have hw' := mul_le_mul_of_nonneg_right (h.elliptic y x hw) (hn x (G.mem_neighbors.mpr hw))
      rw [mul_right_comm]
      exact hw'.trans (Finset.single_le_sum (fun z hz ↦ mul_nonneg
        (G.weight_nonneg y z) (hn z hz)) (G.mem_neighbors.mpr hw))
    exact (mul_le_mul_of_nonneg_left he hα.le).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  have hi : (∫ _t in a..b, α * (Real.exp a * u a x)) ≤
      Real.exp b * u b y - Real.exp a * u a y :=
    DelmotteGraph.integrate_lower (F := fun t ↦ Real.exp t * u t y)
      hsub hab continuousOn_const (fun t ht ↦
        ⟨_, hu.exp_deriv (hsub ht) hy hm, hlo t ht⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  exact hi.trans (sub_le_self _ (mul_nonneg (Real.exp_pos _).le
    (hu.1 a ⟨ha,hab.trans hb⟩ y (G.ball_mono (by linarith : R ≤ R+1) hy))))

theorem continuous_walk (hα : 0 < α) {o x y : V} {R s e a δ : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R s e u)
    (w : G.graph.Walk y x) (hw : ∀ z ∈ w.support, z ∈ G.ball o R)
    (ha : s ≤ a) (hδ : 0 < δ) (he : a + w.length * δ ≤ e) :
    (δ*α)^w.length * (Real.exp a * u a x) ≤
      Real.exp (a+w.length*δ) * u (a+w.length*δ) y := by
  induction w with
  | nil => simp
  | @cons y z x hadj w ih =>
    have hs : ∀ v ∈ w.support, v ∈ G.ball o R :=
      fun v hv ↦ hw v (List.mem_cons_of_mem _ hv)
    rw [SimpleGraph.Walk.length_cons, Nat.cast_succ] at he ⊢
    have h₁ : a + w.length*δ ≤ a + (w.length+1:ℝ)*δ := by linarith
    have hh := ih hs (h₁.trans he)
    have hstep := h.continuous_neighbor hα hu (hs z w.start_mem_support) (hw y (by simp))
      (G.adj_iff.mp hadj).2 (ha.trans (le_add_of_nonneg_right (by positivity)))
      h₁ he
    rw [pow_succ', mul_assoc (δ*α)]
    have eq : a + ((w.length:ℝ)+1)*δ - (a+w.length*δ) = δ := by ring
    rw [eq, ← mul_assoc] at hstep
    exact (mul_le_mul_of_nonneg_left hh (mul_pos hδ hα).le).trans hstep

theorem continuous_bounded_distance (hα : 0 < α) {o x y : V} {R s e a b δ L : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R s e u)
    (hx : x ∈ G.ball o (R/2)) (hy : y ∈ G.ball o (R/2))
    (hR : 0 < R) (ha : s ≤ a) (hb : b ≤ e) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hgap : δ*R^2 ≤ b-a) (hl : b-a ≤ L) {N : ℕ} (hn : R ≤ N) :
    u a x ≤ ((δ*α)^N)⁻¹ * Real.exp L * u b y := by
  obtain ⟨w, hw⟩ := G.connected_graph.exists_walk_length_eq_dist y x
  change w.length = G.distance y x at hw
  have hs := fun v hv ↦ G.shortest_walk_mem_ball hy hx hw (w := v) hv
  have ht : (w.length : ℝ) ≤ R := by
    have hh : G.distance y x ≤ G.distance o y + G.distance o x := by
      unfold DelmotteGraph.distance
      rw [G.graph.dist_comm (u := o) (v := y)]
      exact G.connected_graph.dist_triangle
    have hh' : (G.distance y x : ℝ) ≤ G.distance o y + (G.distance o x : ℝ) :=
      by exact_mod_cast hh
    rw [hw]; linarith [G.mem_ball.mp hx, G.mem_ball.mp hy]
  have hw' : (w.length : ℝ) ≤ R^2 := by
    by_cases h0 : w.length = 0
    · simp [h0, sq_nonneg]
    have hl' : (1:ℝ) ≤ w.length := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    nlinarith
  have hb' : a+w.length*δ ≤ b := by nlinarith
  have hab : a ≤ b := by nlinarith
  have hpath := h.continuous_walk hα hu w hs ha hδ (hb'.trans hb)
  have hmon := hu.exp_mono (hs y w.start_mem_support) (G.mass_pos (h.loops y).1)
    ⟨ha.trans (le_add_of_nonneg_right (by positivity)), hb'.trans hb⟩ ⟨ha.trans hab,hb⟩ hb'
  have hn' : w.length ≤ N := by exact_mod_cast ht.trans hn
  have hx' := hu.1 a ⟨ha,hab.trans hb⟩ x (G.ball_mono (by linarith : R/2 ≤ R+1) hx)
  have hy' := hu.1 b ⟨ha.trans hab,hb⟩ y (G.ball_mono (by linarith : R/2 ≤ R+1) hy)
  have hδα := mul_pos hδ hα
  have hle : δ*α ≤ 1 := (mul_le_of_le_one_left hα.le hd).trans (h.alpha_le_one x)
  have hf := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδα.le hle hn')
    (mul_nonneg (Real.exp_pos _).le hx')).trans (hpath.trans hmon)
  rw [mul_assoc, le_inv_mul_iff₀ (pow_pos hδα N)]
  apply (mul_le_mul_iff_right₀ (Real.exp_pos a)).mp
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show Real.exp b ≤ Real.exp a * Real.exp L by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)) hy' |>.trans_eq
        (mul_assoc _ _ _))
  rwa [mul_left_comm]

end InfiniteGraphHyp

end BirkhoffMix
