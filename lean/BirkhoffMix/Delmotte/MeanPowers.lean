module
public import BirkhoffMix.Delmotte.ContinuousHarnack
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace BirkhoffMix

open Set MeasureTheory DelmotteGraph

/-- A single fixed comparison suffices for the small positive exponents.
It is used after the independent proof of continuous Harnack. -/
def CylinderRatios.moment : CylinderRatios := ⟨1/2, 1/2, 1, 3/2, 2⟩

theorem CylinderRatios.moment_valid : CylinderRatios.moment.Valid := by
  norm_num [CylinderRatios.moment, CylinderRatios.Valid]

namespace DelmotteGraph
variable {V : Type*} {G : DelmotteGraph V} {o x : V} {u : ℝ → V → ℝ}
  {R a e t r p : ℝ}

theorem PositiveHeat.moment_cont (hu : G.PositiveHeat o R a e u)
    {S : Finset V} (hs : S ⊆ G.ball o R) (p : ℝ) :
    ContinuousOn (fun z ↦ ∑ y ∈ S, G.mass y * (u z y ^ p)^2) (Icc a e) :=
  continuousOn_finsetSum _ fun _ hy ↦ continuousOn_const.mul
    (((hu.sol.cont (hs hy)).rpow_const (fun _ hz ↦ Or.inl (hu.inner hz (hs hy)).ne')).pow 2)

theorem PositiveHeat.moment_mono (hu : G.PositiveHeat o R a e u)
    (hs : G.ball x r ⊆ G.ball o R) {b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e)
    (p : ℝ) : G.cylinderMoment x r b d p u ≤ G.cylinderMoment o R a e p u := by
  let F (z : ℝ) := ∑ y ∈ G.ball o R, G.mass y * (u z y ^ p)^2
  have hf : ContinuousOn F (Icc a e) := hu.moment_cont (Finset.Subset.refl _) p
  have hn (z : ℝ) : 0 ≤ F z :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  have hh : (∫ z in b..d, F z) ≤ G.cylinderMoment o R a e p u :=
    intervalIntegral.integral_mono_interval hab hbd hde (Filter.Eventually.of_forall hn)
      (hf.intervalIntegrable_of_Icc (hab.trans (hbd.trans hde)))
  apply le_trans _ hh
  have hi := Icc_subset_Icc hab hde
  apply intervalIntegral.integral_mono_on hbd
    (((hu.moment_cont hs p).mono hi).intervalIntegrable_of_Icc hbd)
    ((hf.mono hi).intervalIntegrable_of_Icc hbd)
  exact fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun y _ _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _))

/-- Forward comparison supplies the positive power bound uniformly down to
p = 0. The time interval used for the integral has length r². -/
theorem PositiveHeat.forward_moment {H : ℝ} (hu : G.PositiveHeat o R a e u)
    (hphi : ContinuousPHI G CylinderRatios.moment H) (hH : 0 < H)
    (hr : 0 < r) (hs : 2*r + G.distance o x ≤ R)
    (ha : a + 4*r^2 ≤ t) (he : t + 4*r^2 ≤ e) (hp : 0 ≤ p) :
    r^2 * G.volume x r * (u t x ^ p)^2 ≤
      (H^2)^p * G.cylinderMoment o R a e p u := by
  let b := t + 2*r^2
  let d := t + 3*r^2
  have hab : a ≤ b := by unfold b; nlinarith
  have hbd : b ≤ d := by unfold b d; nlinarith
  have hde : d ≤ e := by unfold d; nlinarith
  have hsub : G.ball x r ⊆ G.ball o R :=
    (G.ball_subset_shift o x r).trans (G.ball_mono (by linarith))
  have hsol := hu.sol.restrict hs (show a ≤ t-4*r^2 by linarith)
    (show t-4*r^2 + CylinderRatios.moment.t₄*(2*r)^2 ≤ e by
      dsimp [CylinderRatios.moment]; linarith)
  have hearly := hphi x _ _ u (by positivity : 0 < 2*r) hsol t
    (by simp only [CylinderRatios.moment, mem_Icc]; constructor <;> nlinarith)
  let Z := (u t x ^ p)^2 / (H^2)^p
  have hv : 0 < (H^2)^p := by positivity
  rw [← div_le_iff₀' hv, mul_div_assoc]
  apply le_trans _ (hu.moment_mono hsub hab hbd hde p)
  have hi : r^2 * G.volume x r * Z = ∫ _z in b..d, G.volume x r * Z := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    unfold b d
    ring
  rw [hi]
  apply intervalIntegral.integral_mono_on hbd intervalIntegrable_const
    (((hu.moment_cont hsub p).mono (Icc_subset_Icc hab hde)).intervalIntegrable_of_Icc hbd)
  intro z hz
  rw [volume, Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_ (G.mass_nonneg y)
  have hlate := hearly z (by
    simp only [CylinderRatios.moment, mem_Icc]
    unfold b d at hz
    constructor <;> nlinarith [hz.1, hz.2]) x
    (G.mem_ball.mpr (by simp [distance, CylinderRatios.moment]; linarith)) y
    (by simpa [CylinderRatios.moment, show (1:ℝ)/2*(2*r) = r by ring] using hy)
  have hpos := hu.inner (Icc_subset_Icc hab hde hz) (hsub hy)
  have htx := hu.inner (t := t) (x := x) ⟨by nlinarith, by nlinarith⟩
    (hsub (G.mem_ball.mpr (by simpa [distance] using hr.le)))
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg htx.le p)
    (Real.rpow_le_rpow htx.le hlate hp) 2
  rw [Real.mul_rpow hH.le hpos.le, mul_pow, Real.rpow_pow_comm hH.le] at hh
  exact (div_le_iff₀' hv).mpr hh

/-- For inverse powers the backward interval can end at the last
time of the cylinder. No Harnack comparison is needed in this direction. -/
theorem PositiveHeat.backward_moment {M : ℝ} (hu : G.PositiveHeat o R a e u)
    (hm : G.MeanValue M) (hM : 0 < M)
    (hr : 0 < r) (hs : 2*r + G.distance o x ≤ R)
    (ha : a + 4*r^2 ≤ t) (he : t ≤ e) (hp : 0 ≤ p) :
    r^2 * G.volume x r * (u t x ^ (-p))^2 ≤
      M * (Real.exp 16 ^ 2)^p * G.cylinderMoment o R a e (-p) u := by
  have hab : a ≤ t - 4*r^2 := by linarith
  have hbt : t - 4*r^2 ≤ t := by nlinarith
  have hi := hu.restrict hs hab he
  have ht := hm hr (by ring : t - (t-4*r^2) = 4*r^2) hi.sol hi.pos
    (Or.inl (neg_nonpos.mpr hp)) (x := x)
    (G.mem_ball.mpr (by simpa [distance] using hr.le)) (t := t)
    (by nlinarith) le_rfl (by intro h; linarith)
  rw [abs_neg, abs_of_nonneg hp, Real.exp_mul, Real.rpow_pow_comm (Real.exp_pos _).le] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hu.moment_mono
    ((G.ball_subset_shift o x _).trans (G.ball_mono hs)) hab hbt he _) (by positivity))

/-- The volume cost of recentering at a point δR from the boundary is
polynomial in 1/δ, with an integer exponent selected from doubling. -/
theorem Doubling.moment_volume {D δ : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    {n : ℕ} (hn : D ≤ 2^n) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hx : x ∈ G.ball o R) :
    let r := δ*R/2
    R^2 * G.volume o R ≤ (4*10^n / δ^(n+2)) * (r^2 * G.volume x r) := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hd : (G.distance x o : ℝ) ≤ R := by
    rw [show G.distance x o = G.distance o x from SimpleGraph.dist_comm]
    exact G.mem_ball.mp hx
  have hh : 1 + (R + G.distance x o) / r ≤ 5/δ := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hr]
    unfold r
    field_simp
    nlinarith
  have hv := h.volume_compare hD hn x o hr hR.le
  have hw := G.volume_nonneg x r
  apply (mul_le_mul_of_nonneg_left hv (sq_nonneg R)).trans
  calc
    _ ≤ R^2 * (2^n * (5/δ)^n * G.volume x r) := by gcongr
    _ = _ := by
      unfold r
      rw [div_pow, pow_add, show (10:ℝ)^n = 2^n * 5^n by rw [← mul_pow]; norm_num]
      field_simp
      ring

private theorem moment_root {A C M F L W X T δ : ℝ} {n : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hC : 0 < C) (hM : 0 < M) (hT : 0 < T)
    (hW : 0 < W) (hA : 0 ≤ A) (hF : 0 ≤ F) (hX : 0 ≤ X)
    (h₁ : A ≤ C) (h₂ : T * M ≤ C) (hv : W ≤ T / δ^n * L)
    (ht : L * X^p ≤ M * A^p * F) :
    X ≤ C * (C / δ^n)^p⁻¹ * (F/W)^p⁻¹ := by
  rw [← Real.rpow_le_rpow_iff hX (by positivity) hp,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC.le (by positivity), Real.rpow_inv_rpow (by positivity) hp.ne',
    Real.rpow_inv_rpow (by positivity) hp.ne', ← mul_div_assoc, le_div_iff₀ hW]
  calc
    _ ≤ X^p * (T / δ^n * L) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = T / δ^n * (L * X^p) := by ring
    _ ≤ T / δ^n * (M * A^p * F) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = A^p * (T*M / δ^n) * F := by ring
    _ ≤ _ := by gcongr

/-- The space-time power mean of u², with the full cylinder as reference. -/
def powerMean (G : DelmotteGraph V) (o : V) (R a e p : ℝ) (u : ℝ → V → ℝ) : ℝ :=
  (G.cylinderMoment o R a e p u / (R^2 * G.volume o R))^p⁻¹

/-- The two comparisons of Lemma 2.7 in pointwise form. Inverse powers
allow the upper endpoint. Positive powers need a gap on both sides. -/
def PowerMeans (G : DelmotteGraph V) (C : ℝ) (n : ℕ) : Prop :=
  ∀ {o x : V} {u : ℝ → V → ℝ} {R a e t δ p : ℝ},
    0 < R → e-a = R^2 → G.PositiveHeat o R a e u →
    0 < δ → δ ≤ 1/2 → 0 < p → x ∈ G.ball o ((1-δ)*R) →
    a+(δ*R)^2 ≤ t → t ≤ e →
    let A := C * (C / δ^n)^p⁻¹
    G.powerMean o R a e (-p) u ≤ A * (u t x)^2 ∧
      (t+(δ*R)^2 ≤ e → (u t x)^2 ≤ A * G.powerMean o R a e p u)

private theorem inverse_moment {W A X : ℝ} (hW : 0 ≤ W) (hA : 0 < A) (hX : 0 < X)
    (hh : X⁻¹ ≤ A * W^p⁻¹) : W^(-p)⁻¹ ≤ A * X := by
  have hb := pos_of_mul_pos_right ((inv_pos.mpr hX).trans_le hh) hA.le
  rw [inv_neg, Real.rpow_neg hW, inv_le_iff_one_le_mul₀ hb]
  exact ((inv_le_iff_one_le_mul₀ hX).mp hh).trans_eq (by ring)

theorem powerMeans_of_comparison {D M H C : ℝ} {n : ℕ}
    (hd : G.Doubling D) (hD : 0 ≤ D) (hn : D ≤ 2^n)
    (hl : ∀ x, 0 < G.weight x x)
    (hm : G.MeanValue M) (hM : 0 < M)
    (hphi : ContinuousPHI G CylinderRatios.moment H) (hH : 0 < H)
    (hc₁ : H^2 ≤ C) (hc₂ : Real.exp 16 ^ 2 ≤ C)
    (hc₃ : 4*10^n ≤ C) (hc₄ : 4*10^n * M ≤ C) :
    G.PowerMeans C (n+2) := by
  intro o x u R a e t δ p hR _ hu hδ hδ' hp hx ht he A
  let r := δ*R/2
  have hr : 0 < r := by unfold r; positivity
  have hs : 2*r + G.distance o x ≤ R := by unfold r; linarith [G.mem_ball.mp hx]
  have hat : a + 4*r^2 ≤ t := by unfold r; linarith
  have hx' : x ∈ G.ball o R := G.ball_mono (by nlinarith : (1-δ)*R ≤ R) hx
  have hv := hd.moment_volume hD hn hR hδ (by linarith) hx'
  have hC : 0 < C := (by positivity : 0 < (4:ℝ)*10^n).trans_le hc₃
  have hW := mul_pos (sq_pos_of_pos hR) (G.volume_pos hR.le (hl o))
  have hx₀ := hu.inner (t := t) ⟨by nlinarith, he⟩ hx'
  have hf (v : ℝ) : 0 ≤ G.cylinderMoment o R a e v u :=
    intervalIntegral.integral_nonneg (show a ≤ e by nlinarith) fun _ _ ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  constructor
  · have ht' := hu.backward_moment hm hM hr hs hat he hp.le
    rw [Real.rpow_neg hx₀.le, inv_pow, Real.rpow_pow_comm hx₀.le,
      ← Real.inv_rpow (sq_nonneg _)] at ht'
    apply inverse_moment (div_nonneg (hf _) hW.le) (by unfold A; positivity)
      (sq_pos_of_pos hx₀)
    exact moment_root hp hδ hC hM (by positivity) hW (sq_nonneg _) (hf _) (by positivity)
      hc₂ hc₄ hv ht'
  · intro hgap
    have ht' := hu.forward_moment hphi hH hr hs (p := p) hat
      (by unfold r; linarith) hp.le
    rw [Real.rpow_pow_comm hx₀.le] at ht'
    exact moment_root hp hδ hC zero_lt_one (by positivity) hW (sq_nonneg _) (hf _)
      (sq_nonneg _) hc₁ (by rwa [mul_one]) hv (by rwa [one_mul])

end DelmotteGraph

universe u

/-- A single constant works for both signs, for every p > 0 and every
0 < δ ≤ 1/2. The polynomial degree is chosen using only doubling. -/
theorem uniform_powerMeans (D : ℝ) (hD : 0 < D) :
    ∃ m : ℕ, 0 < m ∧ ∀ P α : ℝ, 0 < P → 0 < α →
      ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) (G : DelmotteGraph V),
        InfiniteGraphHyp G D P α → G.PowerMeans C m := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  refine ⟨n+2, by omega, ?_⟩
  intro P α hP ha
  obtain ⟨M, hM, hm⟩ := uniform_meanValue.{u} D P α hD hP
  obtain ⟨H, hH, hphi⟩ := uniform_continuousPHI.{u} D P α hD hP ha _
    CylinderRatios.moment_valid
  let C := H^2 + Real.exp 16 ^ 2 + 4*10^n + 4*10^n*M
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro V G h
  have ht : (0:ℝ) ≤ 4*10^n := by positivity
  have ht' := mul_nonneg ht hM.le
  intro o x u R a e t δ p
  refine powerMeans_of_comparison (C := C) h.doubling hD.le hn.le (fun x ↦ (h.loops x).1)
    (hm V G h) hM (hphi V G h) hH ?_ ?_ ?_ ?_ <;>
    unfold C <;> linarith [sq_nonneg H, sq_nonneg (Real.exp 16)]

end BirkhoffMix
