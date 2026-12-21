module
public import BirkhoffMix.Delmotte.IntegratedMax
public import BirkhoffMix.Delmotte.Volume

@[expose] public section
noncomputable section
namespace BirkhoffMix

def CylinderRatios.kernel : CylinderRatios := ⟨1/2, 1/8, 1/4, 1/2, 1⟩

def CylinderRatios.retention : CylinderRatios := ⟨1/2, 1/16, 1/8, 3/16, 1/4⟩

def CylinderRatios.near : CylinderRatios := ⟨1/2, 1/144, 1/72, 1/48, 1/36⟩

theorem CylinderRatios.lower_valid :
    CylinderRatios.retention.Valid ∧ CylinderRatios.near.Valid := by
  norm_num [CylinderRatios.retention, CylinderRatios.near, CylinderRatios.Valid]

theorem CylinderRatios.kernel_valid : CylinderRatios.kernel.Valid := by
  norm_num [CylinderRatios.kernel, CylinderRatios.Valid]

/-- Distance between the two averaging balls. -/
theorem DelmotteGraph.diffusion_separation {V : Type*} (G : DelmotteGraph V)
    (x y : V) (r : ℝ) : ∀ w ∈ G.ball y r, ∀ z ∈ G.ball x r,
    max 0 ((G.distance x y : ℝ) - 2*r) ≤ (G.distance w z : ℝ) := by
  intro w hw z hz
  have htri : G.distance x y ≤ G.distance x z + (G.distance w z + G.distance y w) := by
    unfold DelmotteGraph.distance
    rw [G.graph.dist_comm (u := w) (v := z), G.graph.dist_comm (u := y) (v := w)]
    exact G.connected_graph.dist_triangle.trans
      (Nat.add_le_add_left G.connected_graph.dist_triangle _)
  have hb : (G.distance x y : ℝ) ≤ (G.distance x z : ℝ) + (G.distance w z + (G.distance y w : ℝ)) := by
    exact_mod_cast htri
  exact max_le (by positivity) (by linarith [G.mem_ball.mp hw, G.mem_ball.mp hz])

namespace InfiniteGraphHyp
variable {V : Type*} {G : DelmotteGraph V} {D P α H t : ℝ}
    (h : InfiniteGraphHyp G D P α)
include h

/-- The early time is in [t/2,t] and the late time is in [2t,4t]. -/
theorem kernel_compare (hp : ContinuousPHI G CylinderRatios.kernel H)
    (ht : 0 < t) {x z : V} (hz : z ∈ G.ball x (Real.sqrt t)) (y : V)
    {a b : ℝ} (ha : a ∈ Set.Icc (t/2) t) (hb : b ∈ Set.Icc (2*t) (4*t)) :
    G.poisson a x y ≤ H * G.poisson b z y := by
  have he : (2 * Real.sqrt t)^2 = 4*t := by rw [mul_pow, Real.sq_sqrt ht.le]; ring
  refine hp x (2 * Real.sqrt t) 0 _ (by positivity)
    (h.poisson_local x y _ _ _ le_rfl) a ?_ b ?_ x ?_ z ?_
  · rw [he]; norm_num [CylinderRatios.kernel, Set.mem_Icc] at ha ⊢
    constructor <;> linarith [ha.1, ha.2]
  · rw [he]; norm_num [CylinderRatios.kernel, Set.mem_Icc] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  · simp [CylinderRatios.kernel, DelmotteGraph.distance]
  · simpa [CylinderRatios.kernel, ← mul_assoc] using hz

theorem poisson_volume_upper (hp : ContinuousPHI G CylinderRatios.kernel H)
    (hH : 0 < H) (ht : 0 < t) (x y : V) :
    G.poisson t x y ≤ H * G.mass y / G.volume x (Real.sqrt t) := by
  have hv := G.volume_pos (Real.sqrt_nonneg t) (h.loops x).1
  apply (le_div_iff₀ hv).mpr
  unfold DelmotteGraph.volume
  rw [Finset.mul_sum]
  have hs := (h.poisson_hasSum (by positivity : 0 ≤ 2*t) y)
  have hb := (hs.summable.sum_le_tsum (G.ball x (Real.sqrt t))
    (fun z _ ↦ poisson_nonneg G (by positivity) y z)).trans_eq hs.tsum_eq
  refine le_trans ?_ (mul_le_of_le_one_right (mul_nonneg hH.le (G.mass_nonneg y)) hb)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hc := h.kernel_compare hp ht hz y (a := t) (b := 2*t)
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  calc
    _ ≤ H * G.poisson (2*t) z y * G.mass z :=
      mul_le_mul_of_nonneg_right hc (G.mass_nonneg z)
    _ = _ := by rw [mul_assoc, mul_comm (G.poisson _ _ _), h.poisson_balance, mul_assoc]

/-- Two Harnack comparisons turn the transition to a ball into a pointwise
estimate. The initial and final balls have the same radius. -/
theorem poisson_ball_compare (hp : ContinuousPHI G CylinderRatios.kernel H)
    (hH : 0 < H) (ht : 0 < t) (x y z : V) (hz : z ∈ G.ball x (Real.sqrt t)) :
    G.poisson t x y * G.volume y (Real.sqrt t) ≤
      H^2 * G.mass y * ∑ w ∈ G.ball y (Real.sqrt t), G.poisson (4*t) z w := by
  have hc := h.kernel_compare hp ht hz y (a := t) (b := 2*t)
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  have ht' : 0 < 2*t := by positivity
  unfold DelmotteGraph.volume
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  have hw' := G.ball_mono (Real.sqrt_le_sqrt (show t ≤ 2*t by linarith)) hw
  have hc' := h.kernel_compare hp ht' hw' z (a := 2*t) (b := 4*t)
    ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
  apply (mul_le_mul_iff_of_pos_left (G.mass_pos (h.loops z).1)).mp
  calc
    _ ≤ G.mass z * (H * G.poisson (2*t) z y * G.mass w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (G.mass_nonneg w))
        (G.mass_nonneg z)
    _ = H * G.mass y * G.mass w * G.poisson (2*t) y z := by
      linear_combination H * G.mass w * h.poisson_balance (2*t) z y
    _ ≤ H * G.mass y * G.mass w * (H * G.poisson (4*t) w z) :=
      mul_le_mul_of_nonneg_left hc' (mul_nonneg (mul_nonneg hH.le (G.mass_nonneg y))
        (G.mass_nonneg w))
    _ = _ := by linear_combination H^2 * G.mass y * h.poisson_balance (4*t) w z

theorem poisson_squared_rate (hp : ContinuousPHI G CylinderRatios.kernel H)
    (hH : 0 < H) (ht : 0 < t) (x y : V) {R q c : ℝ} (hr : 0 ≤ R)
    (hq : 0 ≤ q) (hc : DelmotteGraph.TiltRate q c)
    (hd : ∀ w ∈ G.ball y (Real.sqrt t), ∀ z ∈ G.ball x (Real.sqrt t),
      R ≤ (G.distance w z : ℝ)) :
    G.volume x (Real.sqrt t) * (G.poisson t x y * G.volume y (Real.sqrt t))^2 ≤
      (H^2 * G.mass y)^2 * (G.volume y (Real.sqrt t) * Real.exp (-(q*R - c*(4*t)))) := by
  have he := h.poisson_separated_rate (by positivity : 0 < 4*t) hr hq hc
    (G.ball y (Real.sqrt t)) (G.ball x (Real.sqrt t)) (fun _ ↦ 1) hd
  simp only [one_mul, one_pow, mul_one] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [DelmotteGraph.volume, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hu := pow_le_pow_left₀ (mul_nonneg (poisson_nonneg G ht.le x y)
    (G.volume_nonneg y _)) (h.poisson_ball_compare hp hH ht x y z hz) 2
  rw [mul_pow (H^2 * G.mass y)] at hu
  rw [mul_left_comm ((H^2 * G.mass y)^2)]
  exact mul_le_mul_of_nonneg_left hu (G.mass_nonneg z)

theorem poisson_squared_upper (hp : ContinuousPHI G CylinderRatios.kernel H)
    (hH : 0 < H) (ht : 0 < t) (x y : V) {R : ℝ} (hr : 0 ≤ R) (hrt : R ≤ 8*t)
    (hd : ∀ w ∈ G.ball y (Real.sqrt t), ∀ z ∈ G.ball x (Real.sqrt t),
      R ≤ (G.distance w z : ℝ)) :
    G.volume x (Real.sqrt t) * (G.poisson t x y * G.volume y (Real.sqrt t))^2 ≤
      (H^2 * G.mass y)^2 * (G.volume y (Real.sqrt t) * Real.exp (-(R^2 / (16*t)))) := by
  let q := R / (8*t)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq₁ : q ≤ 1 := (div_le_one (by positivity)).mpr hrt
  have heq : q*R - q^2*(4*t) = R^2/(16*t) := by unfold q; field_simp; ring
  rw [← heq]
  exact h.poisson_squared_rate hp hH ht x y hr hq (DelmotteGraph.quadratic_rate (by nlinarith)) hd

omit h in
private theorem absorb_volume {n : ℕ} {d r R : ℝ} (hr : 0 < r)
    (hd : 0 ≤ d) (hg : d ≤ R + 2*r) :
    (2 : ℝ)^n * (1 + (r+d)/r)^n * Real.exp (-(R^2 / (16*r^2))) ≤
      Real.exp (4*n + 64*(n : ℝ)^2 + 1) * Real.exp (-(d^2 / (128*r^2))) := by
  have ha : 2 * (1 + (r+d)/r) ≤ Real.exp (4 + 2*d/r) := by
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith
  rw [← mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha n)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hsq : d^2 ≤ 2*R^2 + 8*r^2 := by
    nlinarith [sq_nonneg (R-2*r), mul_self_le_mul_self hd hg]
  field_simp
  nlinarith [sq_nonneg (d - 64*(n : ℝ)*r)]

theorem continuous_upper (hp : ContinuousPHI G CylinderRatios.kernel H)
    (hH : 0 < H) (hD : 0 ≤ D) {n : ℕ} (hn : D ≤ (2 : ℝ)^n) :
    ContinuousGaussianUpper G G.poisson
      (H^2 * Real.exp ((4*n + 64*(n : ℝ)^2 + 1)/2)) (1/256) := by
  intro t x y ht hd
  let r := Real.sqrt t
  let d : ℝ := G.distance x y
  let R := max 0 (d - 2*r)
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hrt : r^2 = t := Real.sq_sqrt ht.le
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hg : d ≤ R + 2*r := by linarith [le_max_right (0:ℝ) (d - 2*r)]
  change d ≤ t at hd
  have hs := h.poisson_squared_upper hp hH ht x y (le_max_left 0 (d - 2*r))
    (max_le (by positivity) (by linarith)) (G.diffusion_separation x y r)
  have hx := G.volume_pos hr.le (h.loops x).1
  have hy := G.volume_pos hr.le (h.loops y).1
  have hv := h.doubling.volume_compare hD hn y x hr hr.le
  rw [DelmotteGraph.distance, G.graph.dist_comm (u := y) (v := x)] at hv
  have hb := absorb_volume (n := n) hr hd0 hg
  rw [hrt] at hb
  let E := Real.exp ((4*n + 64*(n : ℝ)^2 + 1)/2)
  let F := Real.exp (-(1/256) * (d^2/t))
  have he : G.volume x r * Real.exp (-(R^2/(16*t))) ≤ G.volume y r * (E*F)^2 := by
    refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans ?_
    rw [mul_comm _ (G.volume y r), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hy.le
    refine hb.trans_eq ?_
    unfold E F
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast
    congr 2 <;> ring
  let p := G.poisson t x y
  let M := H^2 * G.mass y
  change G.volume x r * (p * G.volume y r)^2 ≤ M^2 * (G.volume y r * Real.exp (-(R^2/(16*t)))) at hs
  have hsq : (p * G.volume x r)^2 ≤ (M * E * F)^2 := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hy 2)).mp
    calc
      _ = G.volume x r * (p * G.volume y r)^2 * G.volume x r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hx.le
      _ = M^2 * G.volume y r * (G.volume x r * Real.exp (-(R^2/(16*t)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg _) hy.le)
      _ = _ := by ring
  have hm := G.mass_nonneg y
  have hl : p * G.volume x r ≤ M * E * F :=
    le_of_sq_le_sq hsq (by unfold M E F; positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hx]
  exact hl.trans_eq (by unfold M E F d; ring)

open Filter Topology

omit h in
private lemma clamp_deriv (f : ℝ → ℝ) (v : ℝ → ℝ) (hd : ∀ s, HasDerivAt f (v s) s)
    (hz : v 0 = 0) (s : ℝ) :
    HasDerivAt (fun b ↦ f (max b 0)) (v (max s 0)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le, hz]
    apply (hasDerivAt_const s (f 0)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hs] with b hb
    rw [max_eq_right (le_of_lt hb)]
  · rw [max_self, hz, ← hasDerivWithinAt_univ,
      ← (Set.Iic_union_Ici : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ)]
    apply HasDerivWithinAt.union
    · exact (hasDerivAt_const 0 (f 0)).hasDerivWithinAt.congr_of_mem
        (fun b hb ↦ by rw [max_eq_right hb]) le_rfl
    · have hd0 := hd 0
      rw [hz] at hd0
      exact hd0.hasDerivWithinAt.congr_of_mem
        (fun b hb ↦ by rw [max_eq_left hb]) le_rfl
  · rw [max_eq_left hs.le]
    apply (hd s).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with b hb
    rw [max_eq_left (le_of_lt hb)]

omit h in
private lemma initial_indicator (A : Finset V) {z : V} (hz : z ∈ A) :
    (∑ w ∈ A, G.poisson 0 z w) = 1 := by
  rw [Finset.sum_eq_single_of_mem z hz (fun w _ hw ↦ by simp [poisson_zero, Ne.symm hw])]
  simp [poisson_zero]

/-- Starting the heat flow from an indicator at time zero gives a local
solution across zero if the indicator covers the extra spatial layer. -/
theorem indicator_solution (x : V) (r s e : ℝ) (A : Finset V)
    (ha : G.ball x (r+1) ⊆ A) :
    G.ContinuousLocalSolution x r s e
      (fun b z ↦ ∑ w ∈ A, G.poisson (max b 0) z w) := by
  refine ⟨fun b _ z _ ↦ Finset.sum_nonneg (fun w _ ↦
    poisson_nonneg G (le_max_right _ _) z w), ?_⟩
  intro b _ z hz
  let u (t : ℝ) (y : V) := ∑ w ∈ A, G.poisson t y w
  have hd (t : ℝ) : HasDerivAt (fun a ↦ u a z) (G.heatRate (u t) z) t := by
    unfold DelmotteGraph.heatRate u
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact HasDerivAt.fun_sum fun w _ ↦ h.poisson_deriv t z w
  have he (t : ℝ) : G.heatRate (u t) z =
      (∑ y ∈ G.neighbors z, G.weight z y * (u t y - u t z)) / G.mass z := by
    unfold DelmotteGraph.heatRate
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div,
      DelmotteGraph.transition, div_mul_eq_mul_div]
    rw [show (∑ w ∈ G.neighbors z, G.weight z w) = G.mass z from rfl,
      mul_div_cancel_left₀ _ (G.mass_pos (h.loops z).1).ne']
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have h0 : G.heatRate (u 0) z = 0 := by
    have hza := ha (G.ball_mono (by linarith : r ≤ r+1) hz)
    rw [he, Finset.sum_eq_zero, zero_div]
    intro y hy
    have hya := ha (G.neighbor_mem_ball_add_one hz hy)
    unfold u
    rw [initial_indicator A hya, initial_indicator A hza, sub_self, mul_zero]
  exact ((clamp_deriv _ (fun t ↦ G.heatRate (u t) z) hd h0 b).hasDerivWithinAt).congr_deriv
    (he _)

theorem retention (hp : ContinuousPHI G CylinderRatios.retention H)
    (ht : 1 ≤ t) (x : V) {y : V} (hy : y ∈ G.ball x (Real.sqrt t)) :
    1 ≤ H * ∑ w ∈ G.ball x (3 * Real.sqrt t), G.poisson (t/2) y w := by
  have ht0 : 0 < t := by linarith
  have hr : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
  have he : (2 * Real.sqrt t)^2 = 4*t := by rw [mul_pow, Real.sq_sqrt ht0.le]; ring
  have ha : G.ball x (2 * Real.sqrt t + 1) ⊆ G.ball x (3 * Real.sqrt t) :=
    G.ball_mono (by linarith)
  have hx : x ∈ G.ball x (3 * Real.sqrt t) := by simp [DelmotteGraph.distance]
  have hb := hp x (2 * Real.sqrt t) (-t/2) _ (by positivity)
    (h.indicator_solution x _ _ _ _ ha) 0
    (by rw [he]; norm_num [CylinderRatios.retention, Set.mem_Icc]; constructor <;> linarith)
    (t/2) (by rw [he]; norm_num [CylinderRatios.retention, Set.mem_Icc]; constructor <;> linarith)
    x (by simp [CylinderRatios.retention, DelmotteGraph.distance])
    y (by simpa [CylinderRatios.retention, ← mul_assoc] using hy)
  simpa only [max_self, max_eq_left (by positivity : 0 ≤ t/2),
    initial_indicator _ hx] using hb

theorem near_large {J : ℝ} (hp : ContinuousPHI G CylinderRatios.retention H)
    (hj : ContinuousPHI G CylinderRatios.near J) (hH : 0 < H) (hJ : 0 < J)
    (hD : 0 < D) (ht : 1 ≤ t) (x y : V) (hd : (G.distance x y : ℝ)^2 ≤ t) :
    (H * J * D^2)⁻¹ * G.mass y / G.volume x (Real.sqrt t) ≤ G.poisson t x y := by
  have ht0 : 0 < t := by linarith
  have hn := poisson_nonneg G ht0.le x y
  have hy := G.mem_ball.mpr (Real.le_sqrt (by positivity) ht0.le |>.mpr hd)
  have ht' := h.retention hp ht x hy
  have he : (6 * Real.sqrt t)^2 = 36*t := by rw [mul_pow, Real.sq_sqrt ht0.le]; ring
  have hc (w : V) (hw : w ∈ G.ball x (3 * Real.sqrt t)) :
      G.poisson (t/2) w y ≤ J * G.poisson t x y := by
    refine hj x (6 * Real.sqrt t) 0 _ (by positivity) (h.poisson_local x y _ _ _ le_rfl)
      (t/2) ?_ t ?_ w ?_ x ?_
    · rw [he]; norm_num [CylinderRatios.near, Set.mem_Icc]; constructor <;> linarith
    · rw [he]; norm_num [CylinderRatios.near, Set.mem_Icc]; constructor <;> linarith
    · norm_num [CylinderRatios.near, ← mul_assoc] at hw ⊢
      exact hw
    · simp [CylinderRatios.near, DelmotteGraph.distance]
  have hb : G.mass y ≤ H * (G.volume x (3 * Real.sqrt t) * (J * G.poisson t x y)) := by
    apply (le_mul_of_one_le_right (G.mass_nonneg y) ht').trans
    rw [mul_left_comm, Finset.mul_sum, DelmotteGraph.volume, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ hH.le
    exact Finset.sum_le_sum fun w hw ↦ (h.poisson_balance _ y w).trans_le
      (mul_le_mul_of_nonneg_left (hc w hw) (G.mass_nonneg w))
  have hv := (G.volume_mono (x := x) (by linarith [Real.sqrt_nonneg t] :
    3 * Real.sqrt t ≤ 2^2 * Real.sqrt t)).trans
      (h.doubling.volume_iterate hD.le x (Real.sqrt_pos.mpr ht0) 2)
  rw [div_le_iff₀ (G.volume_pos (Real.sqrt_nonneg t) (h.loops x).1),
    inv_mul_le_iff₀ (by positivity : 0 < H*J*D^2)]
  exact hb.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv (mul_nonneg hJ.le hn)) hH.le).trans_eq (by ring))

theorem continuous_near_lower {J : ℝ} (hp : ContinuousPHI G CylinderRatios.retention H)
    (hj : ContinuousPHI G CylinderRatios.near J) (hH : 0 < H) (hJ : 0 < J)
    (hD : 0 < D) :
    ContinuousNearLower G G.poisson (min (Real.exp (-1)) (H * J * D^2)⁻¹) := by
  intro t x y ht hd
  have hv := G.volume_pos (Real.sqrt_nonneg t) (h.loops x).1
  rcases le_or_gt 1 t with ht1 | ht1
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (G.mass_nonneg y)) hv.le).trans
        (h.near_large hp hj hH hJ hD ht1 x y hd)
  have hxy : x = y := by
    by_contra hne
    have hdist : (1 : ℝ) ≤ G.distance x y := by
      exact_mod_cast (G.connected_graph.pos_dist_of_ne hne : 1 ≤ G.distance x y)
    nlinarith
  subst y
  have hm : G.mass x ≤ G.volume x (Real.sqrt t) :=
    Finset.single_le_sum (fun z _ ↦ G.mass_nonneg z)
      (show x ∈ G.ball x (Real.sqrt t) by simp [DelmotteGraph.distance])
  have hs : Summable (fun n ↦ poissonWeight t n * G.power n x x) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (poissonWeight_nonneg ht.le n) (power_nonneg G n x x))
      (fun n ↦ mul_le_of_le_one_right (poissonWeight_nonneg ht.le n) (h.power_le_one n x x))
      (poissonWeight_sum t).summable
  have hb := hs.le_tsum 0 (fun n _ ↦
    mul_nonneg (poissonWeight_nonneg ht.le n) (power_nonneg G n x x))
  simp only [poissonWeight, DelmotteGraph.power, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one, ite_true] at hb
  apply le_trans _ hb
  rw [div_le_iff₀ hv]
  exact mul_le_mul ((min_le_left _ _).trans (Real.exp_le_exp.mpr (by linarith))) hm
    (G.mass_nonneg x) (Real.exp_pos _).le

end InfiniteGraphHyp
end BirkhoffMix
