module
public import BirkhoffMix.Delmotte.LogControl
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph

open Set MeasureTheory
variable {V : Type*} {G : DelmotteGraph V}

def testMass (G : DelmotteGraph V) (x : V) (r : ℝ) (v : ℝ → V → ℝ) (t : ℝ) : ℝ :=
  ∑ y ∈ G.ball x (2*r), G.mass y * (v t y)^2

theorem MassTest.cont_mass {x : V} {r a b B : ℝ} {v : ℝ → V → ℝ}
    (h : G.MassTest x r a b B v) :
    ContinuousOn (G.testMass x r v) (Icc a b) :=
  continuousOn_finsetSum _ fun y hy ↦ continuousOn_const.mul ((h.cont y hy).pow 2)

/-- The test ball lies where the squared radial cutoff is at least 1/64. -/
theorem MassTest.gap {x o : V} {r a b B : ℝ} {N : ℕ} {v u : ℝ → V → ℝ}
    (h : G.MassTest x r a b B v) (hN : 0 < N)
    (hball : 2*r + G.distance o x ≤ 7/8 * (N : ℝ))
    {t ε g : ℝ} (ht : t ∈ Icc a b) (hε : 0 ≤ ε)
    (hgap : ∀ y ∈ G.ball x (2*r), ε < (v t y)^2 →
      g^2 ≤ (Real.log (u t y) - G.logMean o N u t)^2) :
    (G.testMass x r v t - ε * G.volume o N) * g^2 ≤
      64 * G.logVariance o N u t := by
  have hn : (0:ℝ) < N := by positivity
  have hs : G.ball x (2*r) ⊆ G.ball o N :=
    (G.ball_subset_shift o x (2*r)).trans (G.ball_mono (by linarith))
  let w (y : V) := G.mass y * G.cutoffSq o N y *
    (Real.log (u t y) - G.logMean o N u t)^2
  have hw (y : V) : 0 ≤ w y := mul_nonneg
    (mul_nonneg (G.mass_nonneg y) (sq_nonneg _)) (sq_nonneg _)
  rw [sub_mul, sub_le_iff_le_add]
  have he : (∑ y ∈ G.ball x (2*r), w y) ≤ G.logVariance o N u t :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun y _ _ ↦ hw y)
  have hv : G.volume x (2*r) ≤ G.volume o N :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun y _ _ ↦ G.mass_nonneg y)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 64))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hε) (sq_nonneg g)))
  unfold testMass volume
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hm := G.mass_nonneg y
  by_cases hhi : ε < (v t y)^2
  · have hy' := G.mem_ball.mp (G.ball_subset_shift o x _ hy)
    have hd : (G.distance o y : ℝ) / N ≤ 7/8 := (div_le_iff₀ hn).mpr (hy'.trans hball)
    have hc : 1 ≤ 64 * G.cutoffSq o N y := by
      unfold cutoffSq
      nlinarith [sq_nonneg ((G.distance o y : ℝ) / N - 7/8)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have ha := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm (h.bound t ht y hy))
      (sq_nonneg g)
    have hb := mul_le_mul_of_nonneg_left (hgap y hy hhi) hm
    have hd' := mul_le_mul_of_nonneg_right hc
      (mul_nonneg hm (sq_nonneg (Real.log (u t y) - G.logMean o N u t)))
    unfold w
    linarith only [ha,hb,hd']
  · apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (hw y))
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (not_lt.mp hhi) hm)
      (sq_nonneg g)

/-- Integrate the derivative of a reciprocal gap. The statement treats
both sides of the separating time, including the two closed endpoints. -/
theorem LogControl.tail {o x : V} {N : ℕ} {s e a b r C L B ε Λ m : ℝ}
    {u v : ℝ → V → ℝ} {Z : ℝ → ℝ}
    (h : G.LogControl o N s e C L u Z) (hC : 0 ≤ C) (hN : 0 < N)
    (test : G.MassTest x r a b B v) (hab : a ≤ b) (hi : Icc a b ⊆ Icc s e)
    (hball : 2*r + G.distance o x ≤ 7/8 * (N : ℝ))
    (hε : 0 ≤ ε) (hl : 0 < Λ) (hz : ∀ t ∈ Icc a b, Λ ≤ |m - Z t|)
    (hgap : ∀ t ∈ Icc a b, ∀ y ∈ G.ball x (2*r), ε < (v t y)^2 →
      (m-Z t)^2 ≤ (Real.log (u t y) - G.logMean o N u t)^2) :
    (∫ t in a..b, G.testMass x r v t) ≤
      ε * G.volume o N * (b-a) + 128*C*((N:ℝ)^2 * G.volume o N)/Λ := by
  let K := 64 * (C * ((N:ℝ)^2 * G.volume o N))
  let F (t : ℝ) := K * (m - Z t)⁻¹
  have hv := G.volume_nonneg o N
  have hk : 0 ≤ K := by unfold K; positivity
  have he (t : ℝ) (ht : t ∈ Icc a b) : m-Z t ≠ 0 :=
    abs_pos.mp (hl.trans_le (hz t ht))
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ d : ℝ, HasDerivWithinAt F d (Icc s e) t ∧ G.testMass x r v t - ε*G.volume o N ≤ d := by
    obtain ⟨d,hd,hu⟩ := h.rate t (hi ht)
    have hder : HasDerivWithinAt F (K * (d/(m-Z t)^2)) (Icc s e) t := by
      have hh := (((hd.const_sub m).inv (he t ht)).const_mul K)
      rw [neg_neg] at hh
      exact hh
    refine ⟨_, hder, ?_⟩
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_ne_zero (he t ht))]
    exact (test.gap hN hball ht hε (hgap t ht)).trans
      ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by unfold K; ring))
  have hh := integrate_lower (F := F) (g := fun t ↦ G.testMass x r v t - ε*G.volume o N)
    hi hab (test.cont_mass.sub continuousOn_const) hd
  rw [intervalIntegral.integral_sub (test.cont_mass.intervalIntegrable_of_Icc hab)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hh
  have hf (t : ℝ) (ht : t ∈ Icc a b) : |F t| ≤ K/Λ := by
    unfold F
    rw [abs_mul, abs_of_nonneg hk, abs_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hk hl (hz t ht)
  have ha := (abs_le.mp (hf a ⟨le_rfl, hab⟩)).1
  have hb := (abs_le.mp (hf b ⟨hab, le_rfl⟩)).2
  have hi' : 128*C*((N:ℝ)^2 * G.volume o N)/Λ = 2*(K/Λ) := by unfold K; ring
  rw [hi']
  linarith only [ha, hb, hh]

/-- A test of prescribed mass must meet the logarithmic mean within a
fixed tolerance. No cardinality or inverse vertex mass occurs. -/
theorem LogControl.no_gap {o x : V} {N : ℕ} {s e a b r C L B ε Λ m A J : ℝ}
    {u v : ℝ → V → ℝ} {Z : ℝ → ℝ}
    (h : G.LogControl o N s e C L u Z) (hC : 0 ≤ C) (hN : 0 < N)
    (hv : 0 < G.volume o N) (test : G.MassTest x r a b B v)
    (hab : a ≤ b) (hi : Icc a b ⊆ Icc s e)
    (hball : 2*r + G.distance o x ≤ 7/8 * (N : ℝ))
    (hε : 0 ≤ ε) (hl : 0 < Λ) (hA : 0 < A)
    (hmass : (N:ℝ)^2 * G.volume o N ≤ A * (∫ t in a..b, G.testMass x r v t))
    (htime : b-a ≤ J*(N:ℝ)^2) (hsmall : A*(ε*J+128*C/Λ) < 1)
    (hz : ∀ t ∈ Icc a b, Λ ≤ |m - Z t|)
    (hgap : ∀ t ∈ Icc a b, ∀ y ∈ G.ball x (2*r), ε < (v t y)^2 →
      (m-Z t)^2 ≤ (Real.log (u t y) - G.logMean o N u t)^2) : False := by
  have ht := h.tail hC hN test hab hi hball hε hl hz hgap
  have hu := mul_le_mul_of_nonneg_left htime (mul_nonneg hε hv.le)
  have he : (∫ t in a..b, G.testMass x r v t) ≤
      (ε*J + 128*C/Λ) * ((N:ℝ)^2 * G.volume o N) := by
    apply ht.trans
    exact (add_le_add hu le_rfl).trans_eq (by ring)
  have hh := hmass.trans (mul_le_mul_of_nonneg_left he hA.le)
  have hpos : 0 < (N:ℝ)^2 * G.volume o N := by positivity
  rw [← mul_assoc] at hh
  exact (mul_lt_of_lt_one_left hpos hsmall).not_ge hh

/-- A high earlier test and a low later test cannot be separated by more
than the drift plus the two reciprocal-gap bounds. -/
theorem LogControl.compare {o x y : V} {N : ℕ} {s e a b c r C L B B' A J k l : ℝ}
    {u v w : ℝ → V → ℝ} {Z : ℝ → ℝ}
    (h : G.LogControl o N s e C L u Z) (hC : 0 < C) (hN : 0 < N)
    (hv : 0 < G.volume o N) (hp : ∀ t ∈ Icc s e, ∀ z ∈ G.ball o N, 0 < u t z)
    (hx : G.MassTest x r a b B v) (hy : G.MassTest y r c e B' w)
    (hsa : s ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    (hball : 2*r + G.distance o x ≤ 7/8 * (N : ℝ))
    (hball' : 2*r + G.distance o y ≤ 7/8 * (N : ℝ))
    (hA : 0 < A) (hJ : 0 < J)
    (hm : (N:ℝ)^2 * G.volume o N ≤ A * (∫ t in a..b, G.testMass x r v t))
    (hm' : (N:ℝ)^2 * G.volume o N ≤ A * (∫ t in c..e, G.testMass y r w t))
    (ht : e-s ≤ J*(N:ℝ)^2) (hk : 0 < k) (hl : 0 < l)
    (hk' : ∀ t ∈ Icc a b, ∀ z ∈ G.ball x (2*r), k * (v t z)^2 ≤ u t z)
    (hl' : ∀ t ∈ Icc c e, ∀ z ∈ G.ball y (2*r), u t z * (w t z)^2 ≤ l) :
    k ≤ (Real.exp (L + 2*(512*C*A)) * (4*A*J)^2) * l := by
  let ε := (4*A*J)⁻¹
  let Λ := 512*C*A
  have hε : 0 < ε := by unfold ε; positivity
  have hΛ : 0 < Λ := by unfold Λ; positivity
  have hsmall : A*(ε*J+128*C/Λ) < 1 := by
    unfold ε Λ
    field_simp
    nlinarith
  have hi := Icc_subset_Icc hsa (hbc.trans hce)
  have hi' := Icc_subset_Icc ((hsa.trans hab).trans hbc) (le_refl e)
  have hb : b ∈ Icc s e := ⟨hsa.trans hab,hbc.trans hce⟩
  have hc : c ∈ Icc s e := ⟨hb.1.trans hbc,hce⟩
  have h₁ : Real.log (k*ε) ≤ Z b + Λ := by
    by_contra! he
    have hh (t : ℝ) (ht' : t ∈ Icc a b) : Z t ≤ Z b := h.mono (hi ht') hb ht'.2
    refine h.no_gap (m := Real.log (k*ε)) hC.le hN hv hx hab hi hball hε.le hΛ hA hm
      (by linarith) hsmall ?_ ?_
    · intro t ht'
      exact le_trans (by linarith [hh t ht']) (le_abs_self _)
    · intro t ht' z hz hz'
      have hlog := Real.log_le_log (mul_pos hk hε)
        ((mul_le_mul_of_nonneg_left hz'.le hk.le).trans (hk' t ht' z hz))
      have hd := (h.drift t (hi ht')).1
      exact pow_le_pow_left₀ (by linarith [hh t ht']) (by linarith) 2
  have h₂ : Z c ≤ Real.log (l/ε) + L + Λ := by
    by_contra! he
    have hh (t : ℝ) (ht' : t ∈ Icc c e) : Z c ≤ Z t := h.mono hc (hi' ht') ht'.1
    refine h.no_gap (m := Real.log (l/ε)+L) hC.le hN hv hy hce hi' hball' hε.le hΛ hA hm'
      (by linarith) hsmall ?_ ?_
    · intro t ht'
      exact le_trans (by linarith [hh t ht']) (neg_le_abs _)
    · intro t ht' z hz hz'
      have hy' : z ∈ G.ball o N := G.ball_mono (by linarith : 2*r + G.distance o y ≤ N)
        (G.ball_subset_shift o y _ hz)
      have hu := hp t (hi' ht') z hy'
      have hlog := Real.log_le_log hu ((le_div_iff₀ hε).mpr
        ((mul_le_mul_of_nonneg_left hz'.le hu.le).trans (hl' t ht' z hz)))
      have hd := (h.drift t (hi' ht')).2
      rw [sub_sq_comm, sub_sq_comm (Real.log (u t z))]
      exact pow_le_pow_left₀ (by linarith [hh t ht']) (by linarith) 2
  have hh : Real.log (k*ε) ≤ L + 2*Λ + Real.log (l/ε) := by
    linarith only [h₁,h₂,h.mono hb hc hbc]
  have hd := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_log (by positivity)] at hd
  change k ≤ Real.exp (L+2*Λ) * (4*A*J)^2 * l
  unfold ε at hd
  field_simp at hd
  linarith only [hd]

end BirkhoffMix.DelmotteGraph
