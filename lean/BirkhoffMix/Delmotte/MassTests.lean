module
public import BirkhoffMix.Delmotte.MomentBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph

open Set MeasureTheory
variable {V : Type*} {G : DelmotteGraph V}

/-- Strict positivity includes the outer layer. It is removed after comparison. -/
structure PositiveHeat (G : DelmotteGraph V) (o : V) (R a e : ℝ) (u : ℝ → V → ℝ) : Prop where
  sol : G.ContinuousLocalSolution o R a e u
  pos : ∀ t ∈ Icc a e, ∀ x ∈ G.ball o (R+1), 0 < u t x

theorem PositiveHeat.restrict {o y : V} {R r a b s e : ℝ}
    {u : ℝ → V → ℝ} (h : G.PositiveHeat o R s e u)
    (hr : r + G.distance o y ≤ R) (ha : s ≤ a) (hb : b ≤ e) :
    G.PositiveHeat y r a b u :=
  ⟨h.sol.restrict hr ha hb, fun t ht x hx ↦ h.pos t (Icc_subset_Icc ha hb ht) x
    (G.ball_mono (by linarith : r + 1 + G.distance o y ≤ R+1)
      (G.ball_subset_shift o y _ hx))⟩

theorem PositiveHeat.inner {o x : V} {R a e t : ℝ} {u : ℝ → V → ℝ}
    (h : G.PositiveHeat o R a e u) (ht : t ∈ Icc a e) (hx : x ∈ G.ball o R) :
    0 < u t x := h.pos t ht x (G.ball_mono (by linarith : R ≤ R+1) hx)

/-- Continuous tests avoid time regularity assumptions on level-set indicators.
The spatial domain has radius 2r, and the reference mass has radius r. -/
structure MassTest (G : DelmotteGraph V) (x : V) (r a b B : ℝ) (v : ℝ → V → ℝ) : Prop where
  cont : ∀ y ∈ G.ball x (2*r), ContinuousOn (fun t ↦ v t y) (Icc a b)
  bound : ∀ t ∈ Icc a b, ∀ y ∈ G.ball x (2*r), (v t y)^2 ≤ 1
  lower : r^2 * G.volume x r ≤ B * ∫ t in a..b, ∑ y ∈ G.ball x (2*r), G.mass y * (v t y)^2

/-- A high-value portion of the earlier box, witnessed on a subinterval. -/
def HighPortion (G : DelmotteGraph V) (u : ℝ → V → ℝ) (x : V) (t r k B : ℝ) : Prop :=
  ∃ a b : ℝ, t-2*r^2 ≤ a ∧ a ≤ b ∧ b ≤ t+2*r^2 ∧ ∃ v : ℝ → V → ℝ,
    G.MassTest x r a b B v ∧
    ∀ z ∈ Icc a b, ∀ y ∈ G.ball x (2*r), k * (v z y)^2 ≤ u z y

theorem HighPortion.of_lower {u : ℝ → V → ℝ} {x : V} {t r k B : ℝ} (hr : 0 < r)
    (hb : 1 ≤ B) (hu : ∀ z ∈ Icc (t-2*r^2) (t+2*r^2),
      ∀ y ∈ G.ball x (2*r), k ≤ u z y) : G.HighPortion u x t r k B := by
  refine ⟨t,t+r^2, by nlinarith, by nlinarith, by nlinarith, fun _ _ ↦ 1, ⟨?_,?_,?_⟩, ?_⟩
  · exact fun _ _ ↦ continuousOn_const
  · simp
  · simp only [one_pow, mul_one, intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left]
    have hh := G.volume_mono (x := x) (show r ≤ 2*r by linarith)
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg r)).trans
      (le_mul_of_one_le_left (mul_nonneg (sq_nonneg r) (G.volume_nonneg x _)) hb)
  · intro z hz y hy
    simpa using hu z ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩ y hy

/-- At a capped high point the L² mean estimate supplies the earlier test. -/
theorem MeanValue.high {C : ℝ} (h : G.MeanValue C) (hc : 0 < C)
    {u : ℝ → V → ℝ} {x : V} {r t K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (hu : G.PositiveHeat x (2*r) (t-2*r^2) (t+2*r^2) u)
    (hcap : ∀ z ∈ Icc (t-2*r^2) (t+2*r^2), ∀ y ∈ G.ball x (2*r), u z y ≤ K * u t x) :
    G.HighPortion u x t r (u t x) (C * Real.exp 16 ^ 2 * K^2) := by
  have hx : x ∈ G.ball x r := G.mem_ball.mpr (by simpa [distance] using hr.le)
  have hp : 0 < u t x := hu.inner ⟨by nlinarith, by nlinarith⟩ (G.ball_mono (by linarith) hx)
  have hK' : 0 < K := by linarith
  let m := K * u t x
  have hm : 0 < m := mul_pos hK' hp
  let v (z : ℝ) (y : V) := u z y / m
  have hb (z hz y hy) : 0 ≤ v z y ∧ v z y ≤ 1 :=
    ⟨(div_pos (hu.inner hz hy) hm).le, (div_le_one hm).mpr (hcap z hz y hy)⟩
  refine ⟨_, _, le_rfl, by nlinarith, le_rfl, v, ⟨?_,?_,?_⟩, ?_⟩
  · exact fun y hy ↦ (hu.sol.cont hy).div_const m
  · intro z hz y hy
    exact (pow_le_pow_left₀ (hb z hz y hy).1 (hb z hz y hy).2 2).trans (by norm_num)
  · have hh := h (p := 1) hr (by ring) hu.sol hu.pos (Or.inr le_rfl) hx
      (t := t) (by nlinarith) (by nlinarith) (by intro; nlinarith)
    simp only [cylinderMoment, Real.rpow_one, abs_one, mul_one] at hh
    have he : (∫ z in t-2*r^2..t+2*r^2, ∑ y ∈ G.ball x (2*r), G.mass y * (v z y)^2) =
        (m^2)⁻¹ * ∫ z in t-2*r^2..t+2*r^2, ∑ y ∈ G.ball x (2*r), G.mass y * (u z y)^2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro z _
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by unfold v; ring
    rw [he, show C * Real.exp 16 ^ 2 * K^2 * ((m^2)⁻¹ *
      (∫ z in t-2*r^2..t+2*r^2, ∑ y ∈ G.ball x (2*r), G.mass y * (u z y)^2)) =
      C * Real.exp 16 ^ 2 * (∫ z in t-2*r^2..t+2*r^2, ∑ y ∈ G.ball x (2*r),
        G.mass y * (u z y)^2) / (u t x)^2 by
        generalize (∫ z in t-2*r^2..t+2*r^2, ∑ y ∈ G.ball x (2*r),
          G.mass y * (u z y)^2) = I
        unfold m; field_simp]
    exact (le_div_iff₀ (by positivity)).mpr hh
  · intro z hz y hy
    obtain ⟨hn,hl⟩ := hb z hz y hy
    calc
      _ ≤ u t x * v z y := mul_le_mul_of_nonneg_left (by nlinarith) hp.le
      _ ≤ m * v z y := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le hK) hn
      _ = _ := mul_div_cancel₀ _ hm.ne'

/-- At a low point use the reciprocal of the shifted solution. This test
is bounded even if the original solution has much smaller values elsewhere. -/
theorem MeanValue.low {C : ℝ} (h : G.MeanValue C)
    {u : ℝ → V → ℝ} {x : V} {r t : ℝ} (hr : 0 < r)
    (hu : G.PositiveHeat x (2*r) (t-4*r^2) t u) :
    ∃ v : ℝ → V → ℝ, G.MassTest x r (t-4*r^2) t (4*C*Real.exp 16 ^ 2) v ∧
      ∀ z ∈ Icc (t-4*r^2) t, ∀ y ∈ G.ball x (2*r), u z y * (v z y)^2 ≤ u t x := by
  have hx : x ∈ G.ball x r := G.mem_ball.mpr (by simpa [distance] using hr.le)
  have hp : 0 < u t x := hu.inner ⟨by nlinarith, le_rfl⟩ (G.ball_mono (by linarith) hx)
  let v (z : ℝ) (y : V) := u t x * (u z y + u t x)⁻¹
  have hb (z : ℝ) (hz : z ∈ Icc (t-4*r^2) t) (y : V) (hy : y ∈ G.ball x (2*r)) :
      0 ≤ v z y ∧ v z y ≤ 1 := by
    have hzy := hu.inner hz hy
    unfold v
    rw [← div_eq_mul_inv]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨v, ⟨?_,?_,?_⟩, ?_⟩
  · intro y hy
    exact continuousOn_const.mul (((hu.sol.cont hy).add continuousOn_const).inv₀
      (fun z hz ↦ (add_pos (hu.inner hz hy) hp).ne'))
  · intro z hz y hy
    exact (pow_le_pow_left₀ (hb z hz y hy).1 (hb z hz y hy).2 2).trans (by norm_num)
  · have hh := h (p := -1) hr (by ring) (hu.sol.add_const hp.le)
      (fun z hz y hy ↦ add_pos (hu.pos z hz y hy) hp) (Or.inl (by norm_num)) hx
      (t := t) (by nlinarith) le_rfl (by norm_num)
    simp only [cylinderMoment, Real.rpow_neg_one, abs_neg, abs_one, mul_one,
      ← two_mul] at hh
    have he : (∫ z in t-4*r^2..t, ∑ y ∈ G.ball x (2*r), G.mass y * (v z y)^2) =
        (u t x)^2 * ∫ z in t-4*r^2..t, ∑ y ∈ G.ball x (2*r),
          G.mass y * ((u z y + u t x)⁻¹)^2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro z _
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by unfold v; ring
    rw [he]
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hh
    linarith only [hh]
  · intro z hz y hy
    obtain ⟨hn,hl⟩ := hb z hz y hy
    have hzy := hu.inner hz hy
    calc
      _ ≤ u z y * v z y := mul_le_mul_of_nonneg_left (by nlinarith) hzy.le
      _ ≤ (u z y + u t x) * v z y := mul_le_mul_of_nonneg_right (by linarith) hn
      _ = _ := by unfold v; field_simp

/-- Below a fixed absolute radius the future time slab at a single
vertex already has a uniform fraction of the local mass. -/
theorem Doubling.small_high {D : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hl : ∀ x, 0 < G.weight x x) {u : ℝ → V → ℝ} {x : V} {r t : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2)
    (hu : G.PositiveHeat x (2*r) (t-2*r^2) (t+2*r^2) u) :
    G.HighPortion u x t r (u t x) (D^3 * Real.exp 2 ^ 2) := by
  classical
  have hx : x ∈ G.ball x r := G.mem_ball.mpr (by simpa [distance] using hr.le)
  have hx' := G.ball_mono (by linarith : r ≤ 2*r) hx
  have hi : t ∈ Icc (t-2*r^2) (t+2*r^2) := ⟨by nlinarith, by nlinarith⟩
  let v (y : V) : ℝ := if y = x then (Real.exp 2)⁻¹ else 0
  refine ⟨t,t+r^2, by nlinarith, by nlinarith, by nlinarith, fun _ ↦ v, ⟨?_,?_,?_⟩, ?_⟩
  · exact fun _ _ ↦ continuousOn_const
  · intro z hz y hy
    unfold v
    split
    · rw [← Real.exp_neg, sq, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    · norm_num
  · rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      Finset.sum_eq_single_of_mem x hx' (fun y _ hy ↦ by simp [v, hy])]
    have hv := h.atom_bound hD (k := 3) (by linarith : 4*r ≤ 2^3) hx
    simp only [v, ite_true, inv_pow]
    field_simp
    exact hv
  · intro z hz y hy
    have hz' : z ∈ Icc (t-2*r^2) (t+2*r^2) := ⟨by nlinarith [hz.1],by nlinarith [hz.2]⟩
    by_cases he : y = x
    · subst y
      have hh := hu.sol.exp_mono hx' (G.mass_pos (hl x)) hi hz' hz.1
      simp only [v, ite_true, inv_pow, ← div_eq_mul_inv]
      rw [div_le_iff₀ (by positivity)]
      apply (mul_le_mul_iff_right₀ (Real.exp_pos t)).mp
      refine hh.trans ?_
      have hd : Real.exp z ≤ Real.exp t * Real.exp 2 ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hz.2])
      exact (mul_le_mul_of_nonneg_right hd (hu.inner hz' hx').le).trans_eq (by ring)
    · simpa [v, he] using (hu.inner hz' hy).le

end BirkhoffMix.DelmotteGraph
