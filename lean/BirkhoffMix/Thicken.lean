module
public import BirkhoffMix.Volume
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

@[expose] public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory InformationTheory Metric Set Real
open scoped ENNReal
variable {k : ℕ}

def thickBall (k : ℕ) := closedBall (0 : NormalSpace k) (1 / (k : ℝ))

def thickNoise (k : ℕ) : Measure (NormalSpace k) :=
  (volume (thickBall k))⁻¹ • volume.restrict (thickBall k)

def thickTable (z : NormalSpace k × V k) : E k :=
  WithLp.toLp 2 fun p => 1 / (k : ℝ) + sliceTable z.1 z.2 p

def thicken (ν : Measure (V k)) := ((thickNoise k).prod ν).map thickTable

theorem thickTable_preserving (k : ℕ) :
    MeasurePreserving (thickTable (k := k)) :=
  (measurePreserving_add_left (volume : Measure (E k))
    (WithLp.toLp 2 fun _ => 1 / (k : ℝ))).comp (measurePreserving_sliceTable k)

theorem thickTable_entry {z : NormalSpace k × V k} (hz : z.1 ∈ thickBall k) (p : Cell k) :
    1 + z.2.val p ≤ thickTable z p ∧ thickTable z p ≤ 1 + z.2.val p + 2 / (k : ℝ) := by
  rw [thickBall, mem_closedBall, dist_zero_right] at hz
  have h : ‖z.1.val p‖ ≤ 1 / (k : ℝ) := (PiLp.norm_apply_le z.1.val p).trans hz
  rw [Real.norm_eq_abs, abs_le] at h
  change _ ≤ 1 / (k : ℝ) + (1 + z.1.val p + z.2.val p) ∧
    1 / (k : ℝ) + (1 + z.1.val p + z.2.val p) ≤ _
  simp only [div_eq_mul_inv] at h ⊢
  constructor <;> linarith

theorem thickBall_pos (hk : 0 < k) : 0 < volume (thickBall k) :=
  Metric.measure_closedBall_pos volume _ (by positivity)

theorem thickBall_finite (k : ℕ) : volume (thickBall k) ≠ ∞ :=
  measure_closedBall_lt_top.ne

theorem thickNoise_prob (hk : 0 < k) : IsProbabilityMeasure (thickNoise k) := by
  constructor
  rw [thickNoise, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (thickBall_pos hk).ne' (thickBall_finite k)]

theorem thicken_prob (hk : 0 < k) (ν : Measure (V k)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (thicken ν) := by
  let := thickNoise_prob hk
  exact (Measure.isProbabilityMeasure_map_iff
    (thickTable_preserving k).measurable.aemeasurable).mpr inferInstance

/-- The cube [0,1/k²] in each orthonormal coordinate fits since 2k-1 ≤ k². -/
theorem log_thickBall_lower (hk : 0 < k) :
    -4 * (k : ℝ) * log k ≤ log (volume.real (thickBall k)) := by
  let n := Module.finrank ℝ (NormalSpace k)
  let e := (stdOrthonormalBasis ℝ (NormalSpace k)).repr.symm
  let F : (Fin n → ℝ) → NormalSpace k := fun x => e (WithLp.toLp 2 x)
  have hp : MeasurePreserving F :=
    e.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin n))
  let a := 1 / (k : ℝ)^2
  have ha : 0 < a := by unfold a; positivity
  have hn : n = 2*k-1 := finrank_normalSpace hk
  have hn' : (n : ℝ) ≤ (k : ℝ)^2 := by
    rw [hn, Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    nlinarith [sq_nonneg ((k : ℝ)-1)]
  have hs : Icc (0 : Fin n → ℝ) (fun _ => a) ⊆ F ⁻¹' thickBall k := by
    intro x hx
    rw [mem_preimage, thickBall, mem_closedBall, dist_zero_right]
    change ‖e (WithLp.toLp 2 x)‖ ≤ _
    rw [e.norm_map]
    apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin n, a^2 := by
        apply Finset.sum_le_sum
        intro i _
        change ‖x i‖ ^ 2 ≤ _
        rw [Real.norm_eq_abs, sq_abs]
        exact pow_le_pow_left₀ (hx.1 i) (hx.2 i) _
      _ = (n : ℝ) * a^2 := by simp
      _ ≤ (k : ℝ)^2 * a^2 := by gcongr
      _ = _ := by unfold a; field_simp
  have hm := measure_mono (μ := volume) hs
  rw [hp.measure_preimage (s := thickBall k) measurableSet_closedBall.nullMeasurableSet] at hm
  have hr := ENNReal.toReal_mono (thickBall_finite k) hm
  rw [Real.volume_Icc_pi_toReal (by intro i; exact ha.le)] at hr
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hr
  refine le_trans ?_ (Real.log_le_log (pow_pos ha n) hr)
  rw [log_pow, show a = 1 / (k : ℝ)^2 from rfl, log_div one_ne_zero (by positivity),
    log_one, log_pow]
  have hn2 : (n : ℝ) ≤ 2 * k := by exact_mod_cast (show n ≤ 2*k by omega)
  push_cast
  linarith [mul_le_mul_of_nonneg_right hn2 (Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k))]

private def region (k : ℕ) := thickBall k ×ˢ relativeBody k k

private theorem region_meas (k : ℕ) : MeasurableSet (region k) :=
  measurableSet_closedBall.prod (compact_relativeBody k k).measurableSet

private def refDensity (z : NormalSpace k × V k) := expTableDensity (thickTable z)

private theorem ref_meas (k : ℕ) : Measurable (refDensity (k := k)) :=
  (measurable_expTableDensity k).comp (thickTable_preserving k).measurable

private theorem ref_on (hk : 0 < k) {z : NormalSpace k × V k} (hz : z ∈ region k) :
    refDensity z = ENNReal.ofReal (exp (-∑ p, thickTable z p)) := by
  classical
  unfold refDensity expTableDensity
  apply ite_eq_left
  intro p
  have h := (mem_relativeBody _).mp hz.2 p
  rw [div_self (by positivity : (k : ℝ) ≠ 0)] at h
  exact h.trans (thickTable_entry hz.1 p).1

private theorem ref_map (k : ℕ) :
    (volume.withDensity (refDensity (k := k))).map thickTable = tableLaw k := by
  have hp := thickTable_preserving k
  ext s hs
  rw [Measure.map_apply hp.measurable hs, withDensity_apply _ (hp.measurable hs),
    tableLaw, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← hp.lintegral_comp ((measurable_expTableDensity k).indicator hs),
    ← lintegral_indicator (hp.measurable hs)]
  rfl

private def weight (ν : Measure (V k)) (z : NormalSpace k × V k) :=
  (volume (thickBall k))⁻¹ * (volume (relativeBody k k))⁻¹ *
    ν.rnDeriv (relativeUniform k k) z.2

private theorem prod_density (ν : Measure (V k)) [IsProbabilityMeasure ν]
    (hk : 0 < k) (h : ν ≪ relativeUniform k k) :
    (thickNoise k).prod ν = volume.withDensity ((region k).indicator (weight ν)) := by
  let := relativeUniform_prob hk (Nat.cast_pos.mpr hk)
  have H := prod_withDensity_right (μ := thickNoise k) (ν := relativeUniform k k)
    (Measure.measurable_rnDeriv ν (relativeUniform k k))
  rw [Measure.withDensity_rnDeriv_eq _ _ h] at H
  rw [H, withDensity_indicator (region_meas k), thickNoise, relativeUniform,
    Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, smul_smul,
    ← withDensity_const]
  exact (withDensity_mul (volume.restrict (region k))
    (show Measurable (fun _ : NormalSpace k × V k =>
      (volume (thickBall k))⁻¹ * (volume (relativeBody k k))⁻¹) from measurable_const)
    ((Measure.measurable_rnDeriv ν (relativeUniform k k)).comp measurable_snd)).symm

private theorem sum_bounds (hk : 0 < k) {z : NormalSpace k × V k} (hz : z ∈ region k) :
    0 ≤ ∑ p, thickTable z p ∧ ∑ p, thickTable z p ≤ (k : ℝ)^2 + 2*k := by
  have hv : ∑ p, z.2.val p = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ => z.2.property.1 i
  constructor
  · apply Finset.sum_nonneg
    intro p _
    have h := (mem_relativeBody _).mp hz.2 p
    rw [div_self (by positivity : (k : ℝ) ≠ 0)] at h
    exact h.trans (thickTable_entry hz.1 p).1
  · refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun p _ =>
      (thickTable_entry hz.1 p).2) ?_
    simp [Finset.sum_add_distrib, hv, Cell]
    field_simp
    nlinarith

private theorem prod_region [IsProbabilityMeasure (thickNoise k)] (ν : Measure (V k)) [IsProbabilityMeasure ν] (h : ν ≪ relativeUniform k k) :
    ∀ᵐ z ∂(thickNoise k).prod ν, z ∈ region k := by
  have hb : ∀ᵐ x ∂thickNoise k, x ∈ thickBall k :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_closedBall) _
  have hv : ∀ᵐ x ∂ν, x ∈ relativeBody k k :=
    h.ae_le (Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k k).measurableSet) _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae hv] with z h1 h2
  exact ⟨h1,h2⟩

private theorem ratio (ν : Measure (V k)) [IsProbabilityMeasure ν]
    (hk : 0 < k) (h : ν ≪ relativeUniform k k) :
    let P := (thickNoise k).prod ν
    let Q := volume.withDensity (refDensity (k := k))
    P ≪ Q ∧ ∀ᵐ z ∂P, llr P Q z =
      llr ν (relativeUniform k k) z.2 -
      (log (volume.real (thickBall k)) + log (volume.real (relativeBody k k))) +
      ∑ p, thickTable z p := by
  intro P Q
  let := thickNoise_prob hk
  let := relativeUniform_prob hk (Nat.cast_pos.mpr hk)
  let D := (region k).indicator (weight ν) / refDensity
  have hd : Measurable D :=
    ((measurable_const.mul ((Measure.measurable_rnDeriv ν (relativeUniform k k)).comp
      measurable_snd)).indicator (region_meas k)).div (ref_meas k)
  have he : Q.withDensity D = P := by
    rw [show P = _ from prod_density ν hk h, show Q = volume.withDensity (refDensity (k := k)) from rfl]
    rw [← withDensity_mul _ (ref_meas k) hd]
    congr 1
    funext z
    simp only [D, Pi.mul_apply, Pi.div_apply]
    by_cases hz : z ∈ region k
    · rw [ref_on hk hz, div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top, mul_one]
    · simp [hz]
  have hac : P ≪ Q := by
    rw [← he]
    exact withDensity_absolutelyContinuous Q D
  refine ⟨hac, ?_⟩
  have : IsProbabilityMeasure Q := by
    constructor
    have hm := Measure.map_apply (μ := Q) (thickTable_preserving k).measurable MeasurableSet.univ
    rw [preimage_univ, show Q.map thickTable = tableLaw k from ref_map k, measure_univ] at hm
    exact hm.symm
  have hr := Measure.rnDeriv_withDensity Q hd
  rw [he] at hr
  have hf := h.ae_le (Measure.rnDeriv_lt_top ν (relativeUniform k k))
  filter_upwards [hac.ae_le hr, prod_region ν h, Measure.quasiMeasurePreserving_snd.ae hf,
    Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_pos h)] with z hz hm ht hp
  have hb := ENNReal.toReal_pos (thickBall_pos hk).ne' (thickBall_finite k)
  have hv := ENNReal.toReal_pos (relative_volume_pos hk (Nat.cast_pos.mpr hk)).ne'
    (relative_volume_lt_top k k).ne
  have hx : 0 < (ν.rnDeriv (relativeUniform k k) z.2).toReal :=
    ENNReal.toReal_pos hp.ne' ht.ne
  simp only [llr, hz, D, Pi.div_apply, indicator_of_mem hm, weight, ref_on hk hm,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (exp_pos _).le, Measure.real]
  rw [log_div (by positivity) (exp_pos _).ne', log_exp, log_mul (by positivity) hx.ne',
    log_mul (by positivity) (by positivity), log_inv, log_inv]
  ring

/-- A universal constant, independent of the law and the dimension. -/
def thickConstant : ℝ := 4 + (2 + |log (2 * Real.pi * exp 1)|) / log 2

private theorem cost_bound (hk : 2 ≤ k) :
    (k : ℝ)^2 + 2*k - (log (volume.real (thickBall k)) +
      log (volume.real (relativeBody k k))) ≤ thickConstant * k * log k := by
  have hk' : 0 < k := by omega
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < log 2 := log_pos (by norm_num)
  let c := log (2 * Real.pi * exp 1)
  have hd : (2 + |c|) * k ≤ (2 + |c|) / log 2 * k * log k := by
    calc
      _ = (2 + |c|) / log 2 * k * log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_log (by norm_num) h2) (by positivity)
  have hc : (2 * (k : ℝ) - 1) / 2 * c ≤ k * |c| :=
    (mul_le_mul_of_nonneg_left (le_abs_self c) (by linarith : 0 ≤ (2 * (k : ℝ) - 1) / 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  unfold thickConstant
  dsimp [c] at hd hc
  linarith [log_relative_volume_lower hk', log_thickBall_lower hk']

/-- Entropy cost of adding the independent uniform normal displacement (eq. thick).
The law is on the centered slice, so the all-ones translation is included in thickTable. -/
theorem thicken_klDiv (hk : 2 ≤ k) (ν : Measure (V k)) [IsProbabilityMeasure ν]
    (h : klDiv ν (relativeUniform k k) ≠ ∞) :
    klDiv (thicken ν) (tableLaw k) ≤
      ENNReal.ofReal ((klDiv ν (relativeUniform k k)).toReal + thickConstant * k * log k) := by
  have hk' : 0 < k := by omega
  let := relativeUniform_prob hk' (Nat.cast_pos.mpr hk')
  let := thickNoise_prob hk'
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp h
  let P := (thickNoise k).prod ν
  let Q := volume.withDensity (refDensity (k := k))
  have : IsProbabilityMeasure Q := by
    constructor
    have hm := Measure.map_apply (μ := Q) (thickTable_preserving k).measurable MeasurableSet.univ
    rw [preimage_univ, show Q.map thickTable = tableLaw k from ref_map k, measure_univ] at hm
    exact hm.symm
  have hp : klDiv (thicken ν) (tableLaw k) ≤ klDiv P Q := by
    rw [← ref_map k]
    exact klDiv_map_le P Q (thickTable_preserving k).measurable
  obtain ⟨hac, hr⟩ := ratio ν hk' ha
  let S := fun z : NormalSpace k × V k => ∑ p, thickTable z p
  let b := (k : ℝ)^2 + 2*k
  have hs : ∀ᵐ z ∂P, 0 ≤ S z ∧ S z ≤ b :=
    (prod_region ν ha).mono fun _ hz => sum_bounds hk' hz
  have hS : Integrable S P := by
    apply (integrable_const b).mono'
    · unfold S thickTable sliceTable
      fun_prop
    filter_upwards [hs] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  let d := log (volume.real (thickBall k)) + log (volume.real (relativeBody k k))
  have il : Integrable (fun z => llr ν (relativeUniform k k) z.2 - d) P := (hi.comp_snd (thickNoise k)).sub (integrable_const d)
  have iq : Integrable (llr P Q) P := (il.add hS).congr (hr.mono fun _ hz => hz.symm)
  have hb : ∫ z, S z ∂P ≤ b := by
    simpa using integral_mono_ae hS (integrable_const b) (hs.mono fun _ hz => hz.2)
  refine hp.trans ?_
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hac iq)]
  apply ENNReal.ofReal_le_ofReal
  rw [toReal_klDiv hac iq, toReal_klDiv ha hi, integral_congr_ae hr]
  change (∫ z, (llr ν (relativeUniform k k) z.2 - d) + S z ∂P) + _ - _ ≤ _
  rw [integral_add il hS, integral_sub (hi.comp_snd (thickNoise k)) (integrable_const d)]
  simp only [P, integral_fun_snd, integral_const, probReal_univ, one_smul]
  dsimp [P, S, b] at hb
  dsimp [d, S]
  linarith [cost_bound hk]

end BirkhoffMix
