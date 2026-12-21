module
public import BirkhoffMix.Delmotte.Growth

@[expose] public section
noncomputable section
namespace BirkhoffMix

open Set DelmotteGraph
variable {V : Type*} {G : DelmotteGraph V}

/-- Remove a uniform strictly positive perturbation without changing the
cylinder or its endpoint convention. -/
theorem continuousPHI_of_positive {a : CylinderRatios} {C : ℝ} (hC : 0 < C)
    (hp : ∀ (o : V) (R s : ℝ) (u : ℝ → V → ℝ), 0 < R →
      G.PositiveHeat o R s (s + a.t₄ * R ^ 2) u →
      ∀ t ∈ Icc (s + a.t₁ * R^2) (s + a.t₂ * R^2),
      ∀ b ∈ Icc (s + a.t₃ * R^2) (s + a.t₄ * R^2),
      ∀ x ∈ G.ball o (a.θ * R), ∀ y ∈ G.ball o (a.θ * R), u t x ≤ C * u b y) :
    ContinuousPHI G a C := by
  intro o R s u hR hu t ht b hb x hx y hy
  apply le_of_forall_pos_le_add
  intro ε hε
  have hδ := div_pos hε hC
  have hh := hp o R s (fun z w ↦ u z w + ε / C) hR
    ⟨hu.add_const hδ.le, fun z hz w hw ↦ add_pos_of_nonneg_of_pos (hu.1 z hz w hw) hδ⟩
    t ht b hb x hx y hy
  rw [mul_add, mul_div_cancel₀ _ hC.ne'] at hh
  exact (le_add_of_nonneg_right hδ.le).trans hh

namespace InfiniteGraphHyp
variable {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
include h

/-- A high point gives a later plateau, which is compared to the target
in one common ball. No chaining cost depends on the ambient radius. -/
theorem continuous_large {M K B H A J : ℝ} {d : ℕ} (hD : 0 < D)
    (hm : G.MeanValue M) (hM : 0 < M) (hK : 1 ≤ K)
    (hB : M * Real.exp 16 ^ 2 * K^2 ≤ B) (hB' : D^3 * Real.exp 2 ^ 2 ≤ B)
    (h₁ : G.Transfer 1 26 4 K) (h₂ : G.Transfer B 26 4 H) (hH : 0 < H)
    (h₃ : G.Transfer 1 (4*J) d A) (hJ : 0 < J)
    {o x y : V} {ρ R T b s e : ℝ} {u : ℝ → V → ℝ}
    (hr : 2 ≤ ρ) (hρ : 64*ρ ≤ R) (hr' : R ≤ 2^d * ρ)
    (hu : G.PositiveHeat o R s e u) (ha : s ≤ T-4*ρ^2) (ht : T+40*ρ^2 ≤ b)
    (hb : b ≤ e) (he : e-s ≤ J*R^2)
    (hx : x ∈ G.ball o (R/2)) (hy : y ∈ G.ball o (R/2)) : u T x ≤ H*A*u b y := by
  have h₀ : G.PositiveHeat x (18*ρ) (T-4*ρ^2) (T+40*ρ^2) u :=
    hu.restrict (by linarith [G.mem_ball.mp hx]) ha (ht.trans hb)
  obtain ⟨w,z,hw,hz,hz',hp⟩ := grow_plateau h.doubling hD (fun x ↦ (h.loops x).1)
    hm hM hK hB hB' h₁ h₂ hH hr h₀
  have hu' := hu.inner (t := T) ⟨by nlinarith, by nlinarith⟩
    (G.ball_mono (by linarith : R/2 ≤ R) hx)
  let N := ⌊R⌋₊
  have hn : (N:ℝ) ≤ R := Nat.floor_le (by linarith)
  have hn' : R < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hN : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have hlog : G.PositiveHeat o N (z-2*ρ^2) b u :=
    hu.restrict (by simpa [distance] using hn) (by nlinarith) hb
  have hw' := G.mem_ball.mp (G.ball_subset_shift o x _ hw)
  have ht' : b-(z-2*ρ^2) ≤ 4*J*(N:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ R) (by linarith : R ≤ 2*(N:ℝ)) 2) hJ.le
    linarith [sq_nonneg ρ]
  have hhi : G.HighPortion u w z ρ (u T x/H) 1 :=
    HighPortion.of_lower (by linarith) le_rfl hp
  have hh := h₃ (o := o) (x := w) (y := y) (t := z) (e := b) hN (by linarith : 0 < ρ) (div_pos hu' hH) (hn.trans hr')
    (by linarith [G.mem_ball.mp hx]) (by linarith [G.mem_ball.mp hy])
    (by nlinarith) ht' hlog hhi
  rw [mul_assoc]
  exact (div_le_iff₀' hH).mp hh

end InfiniteGraphHyp

private theorem choose_phi_scale {a : CylinderRatios} (ha : a.Valid) :
    ∃ κ : ℝ, 0 < κ ∧ 64*κ ≤ 1 ∧ 4*κ^2 ≤ a.t₁ ∧ 40*κ^2 ≤ a.t₃ - a.t₂ := by
  obtain ⟨_,_,h₁,_,h₃,_⟩ := ha
  let z := min a.t₁ (a.t₃-a.t₂) / 40
  have hz : 0 < z := div_pos (lt_min h₁ (sub_pos.mpr h₃)) (by norm_num)
  let κ := min (1/64) (Real.sqrt z)
  have hk : 0 < κ := by unfold κ; positivity
  have hsq : κ^2 ≤ z := (pow_le_pow_left₀ hk.le (min_le_right _ _) 2).trans_eq
    (Real.sq_sqrt hz.le)
  have hc : κ ≤ 1/64 := min_le_left _ _
  have hmin : 40*κ^2 ≤ min a.t₁ (a.t₃-a.t₂) := by unfold z at hsq; linarith
  exact ⟨κ,hk,by linarith,by linarith [hmin.trans (min_le_left _ _),sq_nonneg κ],
    hmin.trans (min_le_right _ _)⟩

universe u

/-- Continuous Harnack for every valid pair of time bands. The order of
quantification fixes all constants before the graph and the solution. -/
theorem uniform_continuousPHI (D P α : ℝ) (hD : 0 < D) (hP : 0 < P) (hα : 0 < α)
    (a : CylinderRatios) (ha : a.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
      ContinuousPHI G a C := by
  obtain ⟨κ,hκ,hκ₀,hκ₁,hκ₂⟩ := choose_phi_scale ha
  obtain ⟨_,hθ,h₁,h₂,h₃,h₄⟩ := ha
  have hJ : 0 < a.t₄ := by linarith
  obtain ⟨M,hM,hmean⟩ := uniform_meanValue.{u} D P α hD hP
  obtain ⟨K,hK,h₁'⟩ := uniform_transfer.{u} hD hP hα hM 1 26 (by norm_num) (by norm_num) 4
  let B := M * Real.exp 16 ^ 2 * K^2 + D^3 * Real.exp 2 ^ 2
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨H,hH,h₂'⟩ := uniform_transfer.{u} hD hP hα hM B 26 hB (by norm_num) 4
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1/κ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨A,hA,h₃'⟩ := uniform_transfer.{u} hD hP hα hM 1 (4*a.t₄)
    (by norm_num) (by positivity) d
  let δ := min 1 (a.t₃ - a.t₂)
  have hδ : 0 < δ := lt_min zero_lt_one (sub_pos.mpr h₃)
  let N := ⌈2/κ⌉₊
  let C₀ := ((δ*α)^N)⁻¹ * Real.exp (a.t₄ * (N:ℝ)^2)
  have hc : 0 < C₀ := by unfold C₀; positivity
  refine ⟨max C₀ (H*A), hc.trans_le (le_max_left _ _), ?_⟩
  intro V G h
  have hm : G.MeanValue M := hmean V G h
  refine continuousPHI_of_positive (hc.trans_le (le_max_left _ _)) ?_
  intro o R s u hR hu t ht b hb x hx y hy
  have hr := G.ball_mono (x := o) (show a.θ * R ≤ R/2 by nlinarith)
  have hy' := hr hy
  have ha : s ≤ t := (le_add_of_nonneg_right (mul_pos h₁ (sq_pos_of_pos hR)).le).trans ht.1
  have hg := mul_le_mul_of_nonneg_right
    (show δ ≤ a.t₃ - a.t₂ from min_le_right _ _) (sq_nonneg R)
  have hgap : δ*R^2 ≤ b-t := by linarith [ht.2,hb.1]
  have hn := (mul_pos hδ (sq_pos_of_pos hR)).le
  have hv := hu.inner (t := b) ⟨by linarith,hb.2⟩
    (G.ball_mono (by linarith : R/2 ≤ R) hy')
  by_cases hlarge : 2 ≤ κ*R
  · have hs : s ≤ t-4*(κ*R)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hκ₁ (sq_nonneg R),ht.1]
    have hl : t+40*(κ*R)^2 ≤ b := by
      linarith only [mul_le_mul_of_nonneg_right hκ₂ (sq_nonneg R),ht.2,hb.1]
    have hh : R ≤ 2^d * (κ*R) := by
      have ht' := (div_lt_iff₀ hκ).mp hd
      nlinarith [mul_le_mul_of_nonneg_right ht'.le hR.le]
    have hcompare := h.continuous_large hD hm hM hK
      (show M*Real.exp 16 ^ 2*K^2 ≤ B from le_add_of_nonneg_right (by positivity))
      (show D^3*Real.exp 2 ^ 2 ≤ B from le_add_of_nonneg_left (by positivity))
      (h₁' V G h hm) (h₂' V G h hm) (by linarith) (h₃' V G h hm) hJ
      hlarge (by nlinarith) hh hu hs hl hb.2 (by linarith) (hr hx) hy'
    exact hcompare.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv.le)
  · have hN : R ≤ N := (le_div_iff₀ hκ |>.mpr (by linarith)).trans (Nat.le_ceil _)
    have ht' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hN 2) hJ.le
    have hsmall : u t x ≤ C₀ * u b y :=
      h.continuous_bounded_distance hα hu.sol (hr hx) hy' hR ha hb.2 hδ
        (min_le_left _ _) hgap (by linarith [hb.2]) hN
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le)

end BirkhoffMix
