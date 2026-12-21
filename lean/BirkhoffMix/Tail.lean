module

public import BirkhoffMix.Body
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

namespace BirkhoffMix

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The survival function uses the closed upper section, including at atoms. -/
def survival (μ : Measure Ω) (Z : Ω → ℝ) (t : ℝ) : ℝ :=
  μ.real {ω | t ≤ Z ω}

def Submultiplicative (S : ℝ → ℝ) : Prop :=
  ∀ ⦃t u : ℝ⦄, 0 ≤ t → 0 ≤ u → S (t + u) ≤ S t * S u

/-- The section log-concavity input used by ticket X4, restricted to positive survival
probabilities on the nonnegative half-line. -/
def LogConcaveSurvival (S : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ {t | 0 ≤ t ∧ 0 < S t} (Real.log ∘ S)

variable {μ : Measure Ω} {Z : Ω → ℝ}

private theorem survival_antitone [IsFiniteMeasure μ] : Antitone (survival μ Z) :=
  fun _ _ h => measureReal_mono fun _ hw => h.trans hw

private theorem survival_zero [IsProbabilityMeasure μ] (hZ : 0 ≤ᵐ[μ] Z) :
    survival μ Z 0 = 1 := by
  have h : {ω | 0 ≤ Z ω} =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [hZ] with ω hω
    change (0 : ℝ) ≤ Z ω at hω
    simp [hω]
  simp [survival, measureReal_def, measure_congr h]

/-- Concavity of the log on its positive domain gives the survival product bound. -/
theorem survival_submultiplicative [IsProbabilityMeasure μ] (hZ : 0 ≤ᵐ[μ] Z)
    (hlog : LogConcaveSurvival (survival μ Z)) : Submultiplicative (survival μ Z) := by
  intro t u ht hu
  let S := survival μ Z
  change S (t + u) ≤ S t * S u
  have hnonneg (s : ℝ) : 0 ≤ S s := ENNReal.toReal_nonneg
  by_cases hpos : 0 < S (t + u)
  · by_cases hsum : 0 < t + u
    · have hmem : t + u ∈ {s | 0 ≤ s ∧ 0 < S s} := ⟨hsum.le, hpos⟩
      have hzero : (0 : ℝ) ∈ {s | 0 ≤ s ∧ 0 < S s} := by
        exact ⟨le_rfl, by simp [S, survival_zero hZ]⟩
      have hbound (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ t + u) :
          (s / (t + u)) * Real.log (S (t + u)) ≤ Real.log (S s) := by
        have hcoeff : s / (t + u) ≤ 1 := (div_le_one hsum).mpr hs'
        have h := hlog.2 hmem hzero (div_nonneg hs hsum.le) (sub_nonneg.mpr hcoeff)
          (show s / (t + u) + (1 - s / (t + u)) = 1 by ring)
        simpa [S, smul_eq_mul, Function.comp_def, div_mul_cancel₀ _ hsum.ne', survival_zero hZ]
          using h
      have htpos := hpos.trans_le (survival_antitone (μ := μ) (Z := Z) (show t ≤ t + u by linarith))
      have hupos := hpos.trans_le (survival_antitone (μ := μ) (Z := Z) (show u ≤ t + u by linarith))
      have hlog_le := add_le_add (hbound t ht (by linarith)) (hbound u hu (by linarith))
      rw [← add_mul, ← add_div, div_self hsum.ne', one_mul, ← Real.log_mul htpos.ne' hupos.ne'] at hlog_le
      simpa only [Real.exp_log hpos, Real.exp_log (mul_pos htpos hupos)] using
        Real.exp_le_exp.mpr hlog_le
    · have htz : t = 0 := by linarith
      have huz : u = 0 := by linarith
      simp [htz, huz, S, survival_zero hZ]
  · exact (not_lt.mp hpos).trans (mul_nonneg (hnonneg t) (hnonneg u))

private theorem lintegral_survival_add (S : ℝ → ℝ≥0∞) (hS : Measurable S) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), S (s + t)) =
      ∫⁻ r in Ioi (0 : ℝ), S r * ENNReal.ofReal r := by
  have htranslate (s : ℝ) :
      (∫⁻ t in Ioi (0 : ℝ), S (s + t)) = ∫⁻ r in Ioi s, S r := by
    simpa [Set.preimage, Set.Ioi] using
      (measurePreserving_add_left (volume : Measure ℝ) s).setLIntegral_comp_preimage
        (s := Ioi s) measurableSet_Ioi hS
  have hinner (s : ℝ) : (∫⁻ r in Ioi s, S r) = ∫⁻ r, (Ioi s).indicator S r :=
    (lintegral_indicator measurableSet_Ioi S).symm
  simp_rw [htranslate, hinner]
  rw [lintegral_lintegral_swap (f := fun s r =>
    (Ioi s).indicator S r) (by
      apply Measurable.aemeasurable
      change Measurable (fun z : ℝ × ℝ => (Ioi z.1).indicator S z.2)
      have hset : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
        measurableSet_lt measurable_fst measurable_snd
      change Measurable (fun z : ℝ × ℝ => if z.1 < z.2 then S z.2 else 0)
      exact (hS.comp measurable_snd).ite hset measurable_const)]
  conv_rhs => rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  rw [Set.indicator_apply]
  split_ifs with hr
  · have he : (fun s : ℝ => (Ioi s).indicator S r) = (Iio r).indicator (fun _ => S r) := by
      funext s
      simp [Set.indicator]
    rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      setLIntegral_const]
    rw [show Iio r ∩ Ioi (0 : ℝ) = Ioo 0 r by ext s; simp [and_comm], Real.volume_Ioo, sub_zero]
  · have hzero : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), (Ioi s).indicator S r = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsr : r ≤ s := (not_lt.mp hr).trans (show 0 < s from hs).le
      exact indicator_of_notMem (not_lt_of_ge hsr) _
    rw [lintegral_congr_ae hzero, lintegral_zero]

/-- The quadrant integral of the survival product controls the second moment. -/
theorem secondMoment_le_two [IsProbabilityMeasure μ] (hZ : 0 ≤ᵐ[μ] Z)
    (hi : Integrable Z μ) (hi₂ : Integrable (fun ω => (Z ω)^2) μ)
    (hm : ∫ ω, Z ω ∂μ = 1) (hS : Submultiplicative (survival μ Z)) :
    ∫ ω, (Z ω)^2 ∂μ ≤ 2 := by
  let Q (t : ℝ) := μ {ω | t ≤ Z ω}
  have hQ : Measurable Q := (show Antitone Q from fun _ _ h =>
    measure_mono fun _ hw => h.trans hw).measurable
  have hQR (t : ℝ) : ENNReal.ofReal (survival μ Z t) = Q t :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hmass : ∫⁻ t in Ioi (0 : ℝ), Q t = 1 := by
    rw [← lintegral_eq_lintegral_meas_le μ hZ hi.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hi hZ, hm, ENNReal.ofReal_one]
  have hquadrant : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), Q (s + t)) ≤ 1 := by
    calc
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), Q s * Q t := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h := ENNReal.ofReal_le_ofReal (hS (le_of_lt hs) (le_of_lt ht))
        rwa [ENNReal.ofReal_mul (show 0 ≤ survival μ Z s from ENNReal.toReal_nonneg), hQR, hQR, hQR] at h
      _ = 1 := by
        simp_rw [lintegral_const_mul _ hQ, hmass, mul_one]
        exact hmass
  have hweighted := lintegral_comp_eq_lintegral_meas_le_mul μ hZ hi.aemeasurable
    (g := fun t : ℝ => t) (fun t _ => continuous_id.intervalIntegrable 0 t)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using le_of_lt ht)
  simp_rw [integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero] at hweighted
  have hiHalf : Integrable (fun ω => (Z ω)^2 / 2) μ := hi₂.div_const 2
  rw [← lintegral_survival_add Q hQ, ← ofReal_integral_eq_lintegral_ofReal hiHalf
    (Eventually.of_forall (fun ω => div_nonneg (sq_nonneg (Z ω)) (by norm_num)))] at hweighted
  rw [← hweighted, integral_div] at hquadrant
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp hquadrant
  norm_num at hreal
  linarith

theorem survival_dyadic [IsProbabilityMeasure μ] (hZ : 0 ≤ᵐ[μ] Z)
    (hi : Integrable Z μ) (hm : ∫ ω, Z ω ∂μ = 1)
    (hS : Submultiplicative (survival μ Z)) (j : ℕ) :
    survival μ Z (2 * j) ≤ (1 / 2 : ℝ)^j := by
  have htwo : survival μ Z 2 ≤ 1 / 2 := by
    have h := mul_meas_ge_le_integral_of_nonneg hZ hi 2
    rw [hm] at h
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa [survival, mul_comm] using h)
  induction j with
  | zero => simp [survival_zero hZ]
  | succ j hj =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
    exact (hS (by positivity) (by norm_num)).trans
      (mul_le_mul hj htwo ENNReal.toReal_nonneg (by positivity))


section Body

variable {k : ℕ}

/-- The equilibrium survival function for cell `p` on the dilated Birkhoff body. -/
def cellSurvival (k : ℕ) (p : Cell k) : ℝ → ℝ :=
  survival (bodyUniform k k) (fun x : E k => x p)

/-- The part of X4 needed by the stationary one-cell estimates. -/
def BodySurvivalLogConcave (k : ℕ) : Prop :=
  ∀ p : Cell k, LogConcaveSurvival (cellSurvival k p)

private theorem ae_mem_dilatedBody (hk : 0 < k) :
    ∀ᵐ x ∂bodyUniform k k, x ∈ Body k k := by
  have ha : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← bodyUniform_support hk ha]
  exact Measure.support_mem_ae

private theorem cell_bounds (hk : 0 < k) (p : Cell k) :
    ∀ᵐ x ∂bodyUniform k k, 0 ≤ x p ∧ x p ≤ (k : ℝ) := by
  filter_upwards [ae_mem_dilatedBody hk] with x hx
  refine ⟨hx.1 p, ?_⟩
  rcases p with ⟨i, j⟩
  rw [← hx.2.1 i]
  exact Finset.single_le_sum (fun l _ => hx.1 (i, l)) (Finset.mem_univ j)

private theorem cell_integrable (hk : 0 < k) (p : Cell k) :
    Integrable (fun x : E k => x p) (bodyUniform k k) := by
  have := bodyUniform_prob hk (by exact_mod_cast hk : 0 < (k : ℝ))
  refine (integrable_const (k : ℝ)).mono' (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).aestronglyMeasurable ?_
  filter_upwards [cell_bounds hk p] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

private theorem cell_sq_integrable (hk : 0 < k) (p : Cell k) :
    Integrable (fun x : E k => (x p)^2) (bodyUniform k k) := by
  have := bodyUniform_prob hk (by exact_mod_cast hk : 0 < (k : ℝ))
  refine (integrable_const ((k : ℝ)^2)).mono'
    ((PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).pow 2).aestronglyMeasurable ?_
  filter_upwards [cell_bounds hk p] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hx.1 hx.2 2

/-- Column symmetry and the row sum `k` give a unit mean in each cell of `kB`. -/
theorem cell_mean (hk : 0 < k) (p : Cell k) :
    ∫ x, x p ∂bodyUniform k k = 1 := by
  rcases p with ⟨i, j⟩
  have ha : 0 < (k : ℝ) := by exact_mod_cast hk
  let P := bodyUniform k k
  have : IsProbabilityMeasure P := bodyUniform_prob hk ha
  have hsymm (l : Fin k) : ∫ x, x (i,l) ∂P = ∫ x, x (i,j) ∂P := by
    classical
    let perm := permute (1 : Equiv.Perm (Fin k)) (Equiv.swap l j)
    have hperm : P.map perm = P := map_bodyUniform_permute hk ha _ _
    have h := integral_map (μ := P) (φ := perm) (f := fun x : E k => x (i,l))
      perm.continuous_of_finiteDimensional.aemeasurable
      (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) (i,l)).aestronglyMeasurable
    rw [hperm] at h
    simpa [perm, permute] using h
  have hrow : ∫ x, (∑ l, x (i,l)) ∂P = (k : ℝ) := by
    calc
      _ = ∫ _ : E k, (k : ℝ) ∂P := integral_congr_ae
        ((ae_mem_dilatedBody hk).mono fun _ hx => hx.2.1 i)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ (fun l _ => cell_integrable hk (i,l))] at hrow
  have hsum : (∑ _ : Fin k, ∫ x, x (i,j) ∂P) = (k : ℝ) :=
    (Finset.sum_congr rfl fun l _ => (hsymm l).symm).trans hrow
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change ∫ x, x (i,j) ∂P = 1
  apply mul_left_cancel₀ ha.ne'
  simpa using hsum

/-- The stationary one-cell conclusions of Lemma 10's tail estimate. -/
theorem cell_tail (hk : 0 < k) (hx4 : BodySurvivalLogConcave k) (p : Cell k) :
    Submultiplicative (cellSurvival k p) ∧
      (∫ x, (x p)^2 ∂bodyUniform k k) ≤ 2 ∧
      ∀ j : ℕ, cellSurvival k p (2 * j) ≤ (1 / 2 : ℝ)^j := by
  have := bodyUniform_prob hk (by exact_mod_cast hk : 0 < (k : ℝ))
  have hpos : 0 ≤ᵐ[bodyUniform k k] (fun x : E k => x p) :=
    (cell_bounds hk p).mono fun _ hx => hx.1
  have hS := survival_submultiplicative hpos (hx4 p)
  exact ⟨hS, secondMoment_le_two hpos (cell_integrable hk p) (cell_sq_integrable hk p)
    (cell_mean hk p) hS, survival_dyadic hpos (cell_integrable hk p) (cell_mean hk p) hS⟩

/-- The all-cell union bound at the dyadic survival levels, under the equilibrium law. -/
theorem cell_tail_union (hk : 0 < k) (hx4 : BodySurvivalLogConcave k) (j : ℕ) :
    bodyUniform k k {x | ∃ p : Cell k, (2 : ℝ) * j ≤ x p} ≤
      ENNReal.ofReal ((k : ℝ)^2 * (1 / 2 : ℝ)^j) := by
  have := bodyUniform_prob hk (by exact_mod_cast hk : 0 < (k : ℝ))
  let S (p : Cell k) : Set (E k) := {x | (2 : ℝ) * j ≤ x p}
  have ht (p : Cell k) : bodyUniform k k (S p) ≤ ENNReal.ofReal ((1 / 2 : ℝ)^j) := by
    have h := ENNReal.ofReal_le_ofReal ((cell_tail hk hx4 p).2.2 j)
    simpa [cellSurvival, survival, measureReal_def, S] using h
  rw [show {x : E k | ∃ p : Cell k, (2 : ℝ) * j ≤ x p} = ⋃ p, S p by ext x; simp [S]]
  calc
    _ ≤ ∑ p, bodyUniform k k (S p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Cell k, ENNReal.ofReal ((1 / 2 : ℝ)^j) := Finset.sum_le_sum fun p _ => ht p
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp [Fintype.card_prod, pow_two]

/-- In particular the stationary probability of a cell above `(log k)^2` vanishes. -/
theorem cell_tail_log_sq (hx4 : ∀ k ≥ 2, BodySurvivalLogConcave k) :
    Tendsto (fun k : ℕ =>
      bodyUniform k k {x | ∃ p : Cell k, (Real.log k)^2 < x p}) atTop (𝓝 0) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (k : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using ENNReal.tendsto_ofReal (h.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (6 / Real.log 2)] with k hk hL
  have hk₀ : 0 < k := by omega
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk₀
  change 6 / Real.log 2 ≤ Real.log k at hL
  have hlog₀ : 0 ≤ Real.log k := (by positivity : 0 ≤ 6 / Real.log 2).trans hL
  let a := 3 * Real.log k / Real.log 2
  let j := ⌊a⌋₊
  have ha : 0 ≤ a := by positivity
  have hjlo : a < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjhi : (j : ℝ) ≤ a := Nat.floor_le ha
  have hlevel : 2 * (j : ℝ) ≤ (Real.log k)^2 := by
    calc
      _ ≤ 2 * a := mul_le_mul_of_nonneg_left hjhi (by norm_num)
      _ = (6 / Real.log 2) * Real.log k := by dsimp [a]; ring
      _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hL hlog₀
  have h_exp : -(j : ℝ) * Real.log 2 ≤ Real.log 2 - 3 * Real.log k := by
    have h := mul_le_mul_of_nonneg_right hjlo.le hlog₂.le
    have haL : a * Real.log 2 = 3 * Real.log k := div_mul_cancel₀ _ hlog₂.ne'
    rw [haL, add_mul, one_mul] at h
    linarith
  have hrpow : (1 / 2 : ℝ)^j ≤ 2 * ((k : ℝ)^3)⁻¹ := by
    have h := Real.exp_le_exp.mpr h_exp
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hkr,
      div_eq_mul_inv] at h
    simpa [one_div, inv_pow] using h
  calc
    _ ≤ bodyUniform k k {x | ∃ p : Cell k, (2 : ℝ) * j ≤ x p} := by
      apply measure_mono
      rintro x ⟨p, hp⟩
      exact ⟨p, hlevel.trans hp.le⟩
    _ ≤ ENNReal.ofReal ((k : ℝ)^2 * (1 / 2 : ℝ)^j) := cell_tail_union hk₀ (hx4 k hk) j
    _ ≤ ENNReal.ofReal (2 * (k : ℝ)⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (k : ℝ)^2 * (2 * ((k : ℝ)^3)⁻¹) :=
          mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
        _ = _ := by field_simp

end Body

end BirkhoffMix
