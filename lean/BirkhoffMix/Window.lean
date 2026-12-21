module
public import BirkhoffMix.Main
public import BirkhoffMix.Gap
public import BirkhoffMix.SalezApplication
import all BirkhoffMix.Threshold

/-! Chapter 19. Fixed-level windows for the unit-margin Neumann diffusion. -/
@[expose] public section
noncomputable section
namespace BirkhoffMix
open Set Filter Asymptotics Real
open scoped Topology

variable {k : ℕ} {P : HeatKernel k} {K : (k : ℕ) → HeatKernel k} {a C : ℝ}

def mixWindow (K : (k : ℕ) → HeatKernel k) (σ : MixStart) (a : ℝ) (k : ℕ) :=
  hit (Fσ K σ k) a - hit (Fσ K σ k) (1-a)

def maxWindow (K : (k : ℕ) → HeatKernel k) (a : ℝ) (k : ℕ) :=
  max (mixWindow K .worst a k) (mixWindow K .vertex a k)

def windowScale (k : ℕ) := sqrt (log k) / ((k : ℝ) * sqrt k)

theorem windowScale_eq (k : ℕ) :
    windowScale k = sqrt (log k) / (k : ℝ) ^ (3 / 2 : ℝ) := by
  rw [windowScale, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem mixWindow_nonneg (hk : 2 ≤ k) (hP : NeumannSpec k 1 (K k))
    (ha : a ∈ Ioo (0:ℝ) (1/2)) (σ : MixStart) : 0 ≤ mixWindow K σ a k :=
  sub_nonneg.mpr (hit_antitone (by linarith [ha.2])
    (Fσ_hitSet_nonempty (by omega) hP σ ha.1))

/-- X7 applied to the same kernel as in the location theorem. -/
theorem window_point (hk : 2 ≤ k) (hP : NeumannSpec k 1 P)
    (hc : 0 < C) (pi : GapPI (relativeUniform k 1) C) : PointWindowBound P 1 C := by
  obtain ⟨μ, hμ, hB⟩ := exists_rawBM_driver k
  exact Salez.pointWindowBound_of_stationaryNormalLaw (by omega) one_pos hP hB
    (hP.stationaryNormalLaw (by omega) one_pos hB) hc pi

theorem point_hit_le_worst (hk : 2 ≤ k) (hP : NeumannSpec k 1 P)
    {x : V k} (hx : x ∈ relativeBody k 1) (ha : 0 < a) :
    hit (salezTV P 1 x) a ≤ hit (worstTV P) a := by
  apply le_csInf (worstTV_hitSet_nonempty (by omega) hP ha)
  intro t ht
  exact hit_le ht.1 ((heatTV_le_worstTV (by omega) hP hx t).trans ht.2)

/-- Move the lower threshold time to the right before taking the supremum.
This estimate can be used with any positive unit-body Poincaré constant. -/
theorem maxWindow_le (hk : 2 ≤ k) (hP : NeumannSpec k 1 (K k))
    (ha : a ∈ Ioo (0:ℝ) (1/2)) (hc : 0 < C) (pi : GapPI (relativeUniform k 1) C) :
    maxWindow K a k ≤ 3*C/a^3 + 3*sqrt (C*hit (worstTV (K k)) (1-a)/a^3) := by
  have hp := window_point hk hP hc pi
  have ha' : 0 < 1-a := by linarith [ha.2]
  have h0 := ha.1
  apply max_le
  · change hit (worstTV (K k)) a - hit (worstTV (K k)) (1-a) ≤ _
    rw [sub_le_iff_le_add, hit_worstTV_eq_iSup (by omega) hP ha.1]
    have : Nonempty (relativeBody k 1) := ⟨⟨_, identityStart_mem k⟩⟩
    apply ciSup_le
    intro x
    have hle := point_hit_le_worst hk hP x.property ha'
    refine (sub_le_iff_le_add.mp (hp x x.property a ha)).trans ?_
    gcongr
  · change hit (salezTV (K k) 1 (identityStart k)) a -
      hit (salezTV (K k) 1 (identityStart k)) (1-a) ≤ _
    have hle := point_hit_le_worst hk hP (identityStart_mem k) ha'
    refine (hp _ (identityStart_mem k) a ha).trans ?_
    gcongr

theorem worst_hit_eventually (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k))
    (hK : IsotropicCheegerBound) (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᶠ k in atTop, hit (worstTV (K k)) (1-a) ≤ 1 / k := by
  have ht := (main hP hK .worst).2 (1-a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
  unfold HalfLimit at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    eventually_gt_atTop 0] with k h hk
  exact (le_div_iff₀' (by positivity : 0 < (k:ℝ))).mpr h.le

private theorem window_numeric {x L D τ : ℝ} (hx : 0 < x) (hl : 0 < L)
    (hlx : L ≤ x) (hd : 0 < D) (ha : 0 < a) (ht : τ ≤ 1 / x) :
    3*(D*L/x^2)/a^3 + 3*sqrt ((D*L/x^2)*τ/a^3) ≤
      (3*D/a^3 + 3*sqrt (D/a^3)) * (sqrt L / (x * sqrt x)) := by
  have hs : sqrt (L/x^3) = sqrt L / (x * sqrt x) := by
    rw [sqrt_div hl.le, show x^3 = x^2*x by ring, sqrt_mul (sq_nonneg _), sqrt_sq hx.le]
  have hle : L/x^2 ≤ sqrt (L/x^3) := by
    apply le_sqrt_of_sq_le
    field_simp
    exact hlx
  rw [← hs, add_mul]
  apply add_le_add
  · calc
      _ = 3*D/a^3 * (L/x^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  · rw [mul_assoc, ← sqrt_mul (by positivity : 0 ≤ D/a^3)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sqrt_le_sqrt
    calc
      _ ≤ (D*L/x^2)*(1/x)/a^3 := by gcongr
      _ = _ := by ring

/-- Substitution rule for a unit-body Poincaré bound D L(k) / k².
The location estimate is used only for the fixed level 1-a. -/
theorem window_of_gap (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k))
    (hK : IsotropicCheegerBound) (ha : a ∈ Ioo (0:ℝ) (1/2))
    {D : ℝ} (hd : 0 < D) {L : ℕ → ℝ}
    (hl : ∀ᶠ k in atTop, 0 < L k ∧ L k ≤ (k:ℝ))
    (hgap : ∀ᶠ k in atTop, GapPI (relativeUniform k 1) (D * L k / (k:ℝ)^2)) :
    maxWindow K a =O[atTop] (fun k : ℕ => sqrt (L k) / ((k:ℝ) * sqrt k)) := by
  refine isBigO_iff.mpr ⟨3*D/a^3 + 3*sqrt (D/a^3), ?_⟩
  filter_upwards [eventually_ge_atTop 2, hl, hgap, worst_hit_eventually hP hK ha]
    with k hk hL hpi ht
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl' := hL.1
  have hw : 0 ≤ maxWindow K a k :=
    le_max_of_le_left (mixWindow_nonneg hk (hP k hk) ha .worst)
  rw [Real.norm_eq_abs, abs_of_nonneg hw, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ sqrt (L k) / ((k:ℝ) * sqrt k))]
  exact (maxWindow_le hk (hP k hk) ha (by positivity) hpi).trans
    (window_numeric hk' hl' hL.2 hd ha.1 ht)

/-- Window corollary. The implicit constant may depend on a but is
independent of dimension and of the choice of starting point. -/
theorem window (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k))
    (hK : IsotropicCheegerBound) (a : ℝ) (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    maxWindow K a =O[atTop] windowScale := by
  obtain ⟨B,hB,hO,_⟩ := gap_bounds hK
  obtain ⟨D,hD⟩ := isBigO_iff.mp hO
  have hl : ∀ᶠ k : ℕ in atTop, 0 < log k ∧ log k ≤ (k:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have h : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
    exact ⟨log_pos h, (log_le_sub_one_of_pos (by linarith : (0:ℝ) < k)).trans (by linarith)⟩
  refine window_of_gap hP hK ha (D := |D|+1) (by positivity) hl ?_
  filter_upwards [eventually_ge_atTop 2, hl, hD] with k hk hlk hb
  apply (hB k hk).2.mono
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [Real.norm_eq_abs, abs_of_pos hlk.1] at hb
  exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self D]) hlk.1.le))

end BirkhoffMix
