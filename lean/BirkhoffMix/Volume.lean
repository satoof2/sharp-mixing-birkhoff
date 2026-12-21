module

public import BirkhoffMix.Body
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {k : ℕ}

/-- Normal coordinates measured from the all-ones table. -/
abbrev NormalSpace (k : ℕ) := ↥(V k)ᗮ

def orthantPairs (k : ℕ) : Set (NormalSpace k × V k) :=
  {z | ∀ p, 0 ≤ 1 + z.1.val p + z.2.val p}

def orthantSlice (u : NormalSpace k) : Set (V k) :=
  Prod.mk u ⁻¹' orthantPairs k

theorem closed_orthantPairs (k : ℕ) : IsClosed (orthantPairs k) := by
  simp only [orthantPairs, ofPred_forall]
  exact isClosed_iInter fun p => isClosed_le continuous_const (by fun_prop)

theorem convex_orthantPairs (k : ℕ) : Convex ℝ (orthantPairs k) := by
  intro x hx y hy a b ha hb hab p
  change 0 ≤ 1 + (a * x.1.val p + b * y.1.val p) + (a * x.2.val p + b * y.2.val p)
  linarith [mul_nonneg ha (hx p), mul_nonneg hb (hy p)]

theorem orthantSlice_zero (hk : 0 < k) :
    orthantSlice (0 : NormalSpace k) = relativeBody k k := by
  ext v
  rw [mem_relativeBody, div_self (Nat.cast_ne_zero.mpr hk.ne')]
  change (∀ p, 0 ≤ 1 + (0 : ℝ) + v.val p) ↔ _
  simp

theorem orthantSlice_lt_top (hk : 0 < k) (u : NormalSpace k) :
    volume (orthantSlice u) < ∞ := by
  refine lt_of_le_of_lt (measure_mono ?_) (relative_volume_lt_top k ((1 + ‖u‖) * k))
  intro v hv
  rw [mem_relativeBody, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  intro p
  have h : u.val p ≤ ‖u‖ := (le_abs_self _).trans (PiLp.norm_apply_le u.val p)
  exact (hv p).trans (by gcongr)

def normalExponent (k : ℕ) : NormalSpace k →ₗ[ℝ] ℝ where
  toFun u := -∑ p, u.val p
  map_add' u v := by simp [Finset.sum_add_distrib, add_comm]
  map_smul' a u := by simp [Finset.mul_sum]

/-- A pointwise representative, including every boundary slice. -/
def sliceDensity (u : NormalSpace k) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(k : ℝ)^2)) *
    (ENNReal.ofReal (Real.exp (normalExponent k u)) * volume (orthantSlice u))

theorem sliceDensity_logConcave (k : ℕ) :
    TauCeti.LogConcave (sliceDensity (k := k)) := by
  have hL : ConcaveOn ℝ univ (normalExponent k) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    exact le_of_eq (by rw [map_add, map_smul, map_smul])
  have hs := (convex_orthantPairs k).logConcave_measure_preimage_prodMk
    (fun _ h₀ h₁ => TauCeti.hasPrekopaLeindler_volume (V k) h₀ h₁)
    (closed_orthantPairs k).measurableSet
  exact (TauCeti.logConcave_const _).mul ((TauCeti.logConcave_ofReal_exp_iff.mpr hL).mul hs)

theorem sliceDensity_ne_top (hk : 0 < k) (u : NormalSpace k) :
    sliceDensity u ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (orthantSlice_lt_top hk u).ne)

theorem log_sliceDensity_zero (hk : 0 < k) :
    Real.log (sliceDensity (0 : NormalSpace k)).toReal =
      Real.log (volume.real (relativeBody k k)) - (k : ℝ)^2 := by
  have hp : 0 < (volume (relativeBody k k)).toReal :=
    ENNReal.toReal_pos (relative_volume_pos hk (by positivity)).ne'
      (relative_volume_lt_top k k).ne
  rw [sliceDensity, map_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    orthantSlice_zero hk, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Measure.real]
  ring

theorem finrank_normalSpace (hk : 0 < k) :
    Module.finrank ℝ (NormalSpace k) = 2 * k - 1 := by
  have h := (V k).finrank_add_finrank_orthogonal
  rw [finrank_V, finrank_euclideanSpace] at h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [Cell, d, Nat.succ_eq_add_one] at h
  change Module.finrank ℝ (V (n + 1))ᗮ = _
  rw [show 2 * n.succ - 1 = 2 * n + 1 by omega]
  nlinarith

open scoped Classical in
def expTableDensity (x : E k) : ℝ≥0∞ :=
  if ∀ p, 0 ≤ x p then ENNReal.ofReal (Real.exp (-∑ p, x p)) else 0

def sliceTable (u : NormalSpace k) (v : V k) : E k :=
  WithLp.toLp 2 fun p => 1 + u.val p + v.val p

theorem sum_sliceTable (u : NormalSpace k) (v : V k) :
    ∑ p, sliceTable u v p = (k : ℝ)^2 - normalExponent k u := by
  have hv : ∑ p, v.val p = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ => v.property.1 i
  simp [sliceTable, Finset.sum_add_distrib, hv, Cell, normalExponent, sq]

/-- The fiber integral is an identity for every normal coordinate. -/
theorem sliceDensity_eq_lintegral (u : NormalSpace k) :
    sliceDensity u = ∫⁻ v : V k, expTableDensity (sliceTable u v) := by
  classical
  have hm : MeasurableSet (orthantSlice u) :=
    (closed_orthantPairs k).measurableSet.preimage (by fun_prop : Measurable (Prod.mk u : V k → _))
  rw [show (fun v : V k => expTableDensity (sliceTable u v)) =
      (orthantSlice u).indicator (fun _ => ENNReal.ofReal
        (Real.exp (-(k : ℝ)^2 + normalExponent k u))) from ?_,
    lintegral_indicator_const hm, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_assoc]
  · rfl
  funext v
  rw [expTableDensity, sum_sliceTable, neg_sub, sub_eq_neg_add, Set.indicator]
  exact if_congr Iff.rfl rfl rfl

theorem measurable_sliceDensity (k : ℕ) : Measurable (sliceDensity (k := k)) := by
  have h := (closed_orthantPairs k).measurableSet
  have hm : Measurable (fun u : NormalSpace k => volume (orthantSlice u)) :=
    measurable_measure_prodMk_left h
  have hc := (normalExponent k).continuous_of_finiteDimensional
  unfold sliceDensity
  exact measurable_const.mul ((hc.rexp.measurable.ennreal_ofReal).mul hm)

theorem zero_interior_sliceDensity (hk : 0 < k) :
    (0 : NormalSpace k) ∈ interior {u | 0 < (sliceDensity u).toReal} := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨1, one_pos, fun u hu => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hs : Metric.ball (0 : V k) (1 - ‖u‖) ⊆ orthantSlice u := by
    intro v hv p
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hu' : -u.val p ≤ ‖u‖ := (neg_le_abs _).trans (PiLp.norm_apply_le u.val p)
    have hv' : -v.val p ≤ ‖v‖ := (neg_le_abs _).trans (PiLp.norm_apply_le v.val p)
    change 0 ≤ 1 + u.val p + v.val p
    linarith
  have hp : 0 < volume (orthantSlice u) := volume.measure_pos_of_mem_nhds
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : V k) (sub_pos.mpr hu)) hs)
  apply ENNReal.toReal_pos _ (sliceDensity_ne_top hk u)
  unfold sliceDensity
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hp.ne')

/-- Gibbs inequality against a positive reference density written in log coordinates.
The two log integrals are assumed integrable separately. -/
theorem entropy_ge_logReference {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f L : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (hn : ∫ x, f x ∂μ = 1) (hr : Integrable (fun x => Real.exp (L x)) μ)
    (hm : ∫ x, Real.exp (L x) ∂μ = 1)
    (hl : Integrable (fun x => f x * L x) μ)
    (he : Integrable (fun x => f x * Real.log (f x)) μ) :
    ∫ x, f x * L x ∂μ ≤ ∫ x, f x * Real.log (f x) ∂μ := by
  have h := integral_mono (hl.add hi) (he.add hr) (by
    intro x
    simp only [Pi.add_apply]
    rcases (hf x).eq_or_lt with hz | hp
    · simp [← hz, (Real.exp_pos (L x)).le]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (L x)) hp)
    rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp.le
    rw [mul_sub (f x) (_ / _) 1, mul_div_cancel₀ _ hp.ne'] at hmul
    linarith)
  simp only [Pi.add_apply] at h
  rw [integral_add hl hi, integral_add he hr, hn, hm] at h
  exact le_of_add_le_add_right h

/-- Gaussian comparison uses only the trace of the second moment. -/
theorem gaussian_entropy_lower {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hn : ∫ x, f x = 1)
    (hs : Integrable (fun x => f x * ‖x‖ ^ 2))
    (ht : ∫ x, f x * ‖x‖ ^ 2 = Module.finrank ℝ X)
    (he : Integrable (fun x => f x * Real.log (f x))) :
    -(Module.finrank ℝ X : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) ≤
      ∫ x, f x * Real.log (f x) := by
  let c := (2 * Real.pi) ^ ((Module.finrank ℝ X : ℝ) / 2)
  have hc : 0 < c := by unfold c; positivity
  let L := fun x : X => -(1 / 2 : ℝ) * ‖x‖ ^ 2 - Real.log c
  have hm : ∫ x, Real.exp (L x) = 1 := by
    simp only [L, Real.exp_sub, Real.exp_log hc]
    rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
      show Real.pi / (1 / 2) = 2 * Real.pi by ring]
    exact div_self hc.ne'
  have hr : Integrable (fun x => Real.exp (L x)) := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  have hL : (fun x => f x * L x) =
      (fun x => f x * ‖x‖ ^ 2 * (-(1 / 2 : ℝ)) - f x * Real.log c) := by
    funext x
    unfold L
    ring
  have hl : Integrable (fun x => f x * L x) := by
    rw [hL]
    exact (hs.mul_const _).sub (hi.mul_const _)
  refine le_trans (le_of_eq ?_) (entropy_ge_logReference hf hi hn hr hm hl he)
  rw [hL, integral_sub (hs.mul_const _) (hi.mul_const _), integral_mul_const,
    integral_mul_const, ht, hn, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  unfold c
  rw [Real.log_rpow (by positivity)]
  ring

/-- Product volume on normal and tangential coordinates gives ambient volume. -/
theorem measurePreserving_sliceTable (k : ℕ) :
    MeasurePreserving (fun z : NormalSpace k × V k => sliceTable z.1 z.2) := by
  let J : E k := WithLp.toLp 2 fun _ => 1
  have h : MeasurePreserving (Prod.swap : NormalSpace k × V k → V k × NormalSpace k) :=
    Measure.measurePreserving_swap
  have h' := (measurePreserving_add_left (volume : Measure (E k)) J).comp
    ((V k).orthogonalDecomposition.symm.measurePreserving.comp
      ((WithLp.volume_preserving_toLp (V k) (NormalSpace k)).comp h))
  convert h' using 1
  funext z
  change sliceTable z.1 z.2 = J + (z.2.val + z.1.val)
  rw [add_comm z.2.val, ← add_assoc]
  rfl

open ProbabilityTheory

theorem expTableDensity_prod (x : E k) :
    expTableDensity x = ENNReal.ofReal (∏ p, exponentialPDFReal 1 (x p)) := by
  classical
  rw [expTableDensity]
  split_ifs with h
  · have he (p : Cell k) : exponentialPDFReal 1 (x p) = Real.exp (-(x p)) := by
      simp [exponentialPDFReal, gammaPDFReal, h p]
    simp_rw [he]
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  · push Not at h
    obtain ⟨p, hp⟩ := h
    have he : exponentialPDFReal 1 (x p) = 0 := by
      simp [exponentialPDFReal, gammaPDFReal, hp.not_ge]
    rw [Finset.prod_eq_zero (Finset.mem_univ p) he, ENNReal.ofReal_zero]

theorem measurable_expTableDensity (k : ℕ) : Measurable (expTableDensity (k := k)) := by
  simp_rw [funext (expTableDensity_prod (k := k))]
  exact (Finset.measurable_prod _ fun p _ => (measurable_exponentialPDFReal 1).comp
    (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).measurable).ennreal_ofReal

theorem integral_unitExp : ∫ t, exponentialPDFReal 1 t = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (exponentialPDFReal_nonneg zero_lt_one))
    (measurable_exponentialPDFReal 1).aestronglyMeasurable]
  change (∫⁻ t, exponentialPDF 1 t).toReal = 1
  rw [lintegral_exponentialPDF_eq_one zero_lt_one, ENNReal.toReal_one]

theorem lintegral_expTableDensity (k : ℕ) : ∫⁻ x : E k, expTableDensity x = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Cell k)).lintegral_comp (measurable_expTableDensity k)]
  let f := fun x : Cell k → ℝ => ∏ p, exponentialPDFReal 1 (x p)
  have hn : ∫ x, f x = 1 := by
    unfold f
    rw [integral_fintype_prod_volume_eq_pow, integral_unitExp, one_pow]
  have hi : Integrable f := by
    by_contra h
    rw [integral_undef h] at hn
    exact zero_ne_one hn
  simp_rw [expTableDensity_prod]
  change ∫⁻ x, ENNReal.ofReal (f x) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x =>
    Finset.prod_nonneg fun p _ => exponentialPDFReal_nonneg zero_lt_one (x p)), hn,
    ENNReal.ofReal_one]

theorem lintegral_sliceDensity (k : ℕ) : ∫⁻ u : NormalSpace k, sliceDensity u = 1 := by
  have hp := measurePreserving_sliceTable k
  have hm := measurable_expTableDensity k
  rw [← lintegral_expTableDensity k, ← hp.lintegral_comp hm]
  exact (lintegral_prod _ (hm.comp hp.measurable).aemeasurable).trans
    (lintegral_congr fun u => (sliceDensity_eq_lintegral u).symm) |>.symm

theorem integrable_sliceDensity (k : ℕ) :
    Integrable (fun u : NormalSpace k => (sliceDensity u).toReal) :=
  integrable_toReal_of_lintegral_ne_top (measurable_sliceDensity k).aemeasurable
    (by rw [lintegral_sliceDensity]; exact ENNReal.one_ne_top)

theorem integral_sliceDensity (hk : 0 < k) :
    ∫ u : NormalSpace k, (sliceDensity u).toReal = 1 := by
  rw [integral_toReal (measurable_sliceDensity k).aemeasurable
    (Filter.Eventually.of_forall fun u => (sliceDensity_ne_top hk u).lt_top),
    lintegral_sliceDensity, ENNReal.toReal_one]

/-- All nonnegative integer moments of the rate-one exponential law. -/
theorem unitExp_moment (n : ℕ) :
    ∫ t : ℝ, exponentialPDFReal 1 t * t ^ n = (n.factorial : ℝ) := by
  have he : (fun t : ℝ => exponentialPDFReal 1 t * t ^ n) =
      (Ici (0 : ℝ)).indicator (fun t => t ^ ((n : ℝ) + 1 - 1) * Real.exp (-(1 * t))) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp [exponentialPDFReal, gammaPDFReal, ht, mul_comm]
    · simp [exponentialPDFReal, gammaPDFReal, ht]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) zero_lt_one,
    Real.Gamma_nat_eq_factorial]
  simp

/-- Raw mixed moments in ambient Euclidean volume. -/
theorem expTable_moment (n : Cell k → ℕ) :
    ∫ x : E k, (expTableDensity x).toReal * ∏ p, x p ^ n p =
      ∏ p, ((n p).factorial : ℝ) := by
  rw [← (PiLp.volume_preserving_toLp (Cell k)).integral_comp
    (MeasurableEquiv.toLp 2 (Cell k → ℝ)).measurableEmbedding]
  have he (x : Cell k → ℝ) :
      (expTableDensity (WithLp.toLp 2 x)).toReal * ∏ p, x p ^ n p =
      ∏ p, (exponentialPDFReal 1 (x p) * x p ^ n p) := by
    rw [expTableDensity_prod, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun p _ => exponentialPDFReal_nonneg zero_lt_one _),
      Finset.prod_mul_distrib]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall he)) ?_
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Cell k => ℝ)
    (fun p t => exponentialPDFReal 1 t * t ^ n p)]
  simp_rw [unitExp_moment]

/-- Center at the all-ones table and retain the normal component. -/
def normalCoordinate (x : E k) : NormalSpace k :=
  (V k)ᗮ.orthogonalProjectionOnto (x - WithLp.toLp 2 (fun _ => (1 : ℝ)))

theorem normalCoordinate_sliceTable (u : NormalSpace k) (v : V k) :
    normalCoordinate (sliceTable u v) = u := by
  have h : sliceTable u v - WithLp.toLp 2 (fun _ => (1 : ℝ)) = u.val + v.val := by
    ext p
    change 1 + u.val p + v.val p - 1 = u.val p + v.val p
    ring
  rw [normalCoordinate, h, map_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero v.property, add_zero]

/-- The pointwise slice formula indeed represents the projected probability law. -/
theorem measurePreserving_normalCoordinate (k : ℕ) :
    MeasurePreserving (normalCoordinate (k := k))
      (volume.withDensity expTableDensity) (volume.withDensity sliceDensity) := by
  have hm : Measurable (normalCoordinate (k := k)) := by
    unfold normalCoordinate
    fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  have hp := measurePreserving_sliceTable k
  have h := (measurable_expTableDensity k).indicator (hs.preimage hm)
  rw [Measure.map_apply hm hs, withDensity_apply _ (hs.preimage hm),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage hm), ← lintegral_indicator hs,
    ← hp.lintegral_comp h]
  refine (lintegral_prod _ (h.comp hp.measurable).aemeasurable).trans ?_
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ s
  · simp [Set.indicator, normalCoordinate_sliceTable, hu, sliceDensity_eq_lintegral]
  · simp [Set.indicator, normalCoordinate_sliceTable, hu]

abbrev tableLaw (k : ℕ) : Measure (E k) := volume.withDensity expTableDensity
abbrev normalLaw (k : ℕ) : Measure (NormalSpace k) := volume.withDensity sliceDensity

instance tableLaw_prob (k : ℕ) : IsProbabilityMeasure (tableLaw k) where
  measure_univ := by rw [tableLaw, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, lintegral_expTableDensity]

instance normalLaw_prob (k : ℕ) : IsProbabilityMeasure (normalLaw k) where
  measure_univ := by rw [normalLaw, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, lintegral_sliceDensity]

theorem tableLaw_moment (n : Cell k → ℕ) :
    ∫ x, ∏ p, x p ^ n p ∂tableLaw k = ∏ p, ((n p).factorial : ℝ) := by
  rw [tableLaw, integral_withDensity_eq_integral_toReal_smul (measurable_expTableDensity k)
    (Filter.Eventually.of_forall fun x => by rw [expTableDensity_prod]; exact ENNReal.ofReal_lt_top)]
  exact expTable_moment n

theorem tableLaw_mean (p : Cell k) : ∫ x, x p ∂tableLaw k = 1 := by
  have h := tableLaw_moment (k := k) (fun i => if i = p then 1 else 0)
  simpa [apply_ite (fun a : ℕ => (a.factorial : ℝ)), ite_pow, pow_ite] using h

theorem tableLaw_second (p q : Cell k) :
    ∫ x, x p * x q ∂tableLaw k = if p = q then 2 else 1 := by
  by_cases hp : p = q
  · subst q
    have h := tableLaw_moment (k := k) (fun i => if i = p then 2 else 0)
    simp only [pow_ite, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
    simp_rw [apply_ite (fun a : ℕ => (a.factorial : ℝ))] at h
    simpa [sq, Nat.factorial] using h
  · let n := fun i : Cell k => (if i = p then 1 else 0) + (if i = q then 1 else 0)
    have hn (i : Cell k) : (n i).factorial = 1 := by
      by_cases hi : i = p
      · simp [n, hi, hp]
      · by_cases hj : i = q <;> simp [n, hi, hj, Ne.symm hp]
    have h := tableLaw_moment n
    simp_rw [hn] at h
    simp only [n, pow_add, Finset.prod_mul_distrib] at h
    simpa [pow_ite, hp] using h

theorem tableLaw_covariance (p q : Cell k) :
    Integrable (fun x : E k => (x p - 1) * (x q - 1)) (tableLaw k) ∧
    ∫ x, (x p - 1) * (x q - 1) ∂tableLaw k = if p = q then 1 else 0 := by
  have hi (i : Cell k) : Integrable (fun x : E k => x i) (tableLaw k) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (tableLaw_mean i))
  have hij : Integrable (fun x : E k => x p * x q) (tableLaw k) := by
    by_contra h
    have := (integral_undef h).symm.trans (tableLaw_second p q)
    split at this <;> norm_num at this
  have he : (fun x : E k => (x p - 1) * (x q - 1)) =
      (fun x => x p * x q - x p - x q + 1) := by funext; ring
  rw [he]
  refine ⟨((hij.sub (hi p)).sub (hi q)).add (integrable_const _), ?_⟩
  have h1 : Integrable (fun x : E k => x p * x q - x p) (tableLaw k) := hij.sub (hi p)
  have h2 : Integrable (fun x : E k => x p * x q - x p - x q) (tableLaw k) := h1.sub (hi q)
  rw [integral_add h2 (integrable_const _), integral_sub h1 (hi q), integral_sub hij (hi p),
    tableLaw_second, tableLaw_mean, tableLaw_mean]
  split <;> norm_num

theorem inner_normalCoordinate (a : NormalSpace k) (x : E k) :
    ⟪a, normalCoordinate x⟫ = ∑ p, a.val p * (x p - 1) := by
  rw [normalCoordinate, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]

theorem normalLaw_second (a : NormalSpace k) :
    Integrable (fun u => ⟪a, u⟫ ^ 2) (normalLaw k) ∧
    ∫ u, ⟪a, u⟫ ^ 2 ∂normalLaw k = ‖a‖ ^ 2 := by
  let F := fun p q : Cell k => fun x : E k =>
    (a.val p * a.val q) * ((x p - 1) * (x q - 1))
  have hi (p q : Cell k) : Integrable (F p q) (tableLaw k) :=
    (tableLaw_covariance p q).1.const_mul _
  have hs (p : Cell k) : Integrable (fun x => ∑ q, F p q x) (tableLaw k) :=
    integrable_finsetSum _ fun q _ => hi p q
  have he : (fun x : E k => ⟪a, normalCoordinate x⟫ ^ 2) =
      (fun x => ∑ p, ∑ q, F p q x) := by
    funext x
    rw [inner_normalCoordinate, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by unfold F; ring
  have hp := measurePreserving_normalCoordinate k
  have hc : Continuous (fun u : NormalSpace k => ⟪a, u⟫ ^ 2) := by fun_prop
  constructor
  · apply (hp.integrable_comp hc.aestronglyMeasurable).mp
    rw [Function.comp_def, he]
    exact integrable_finsetSum _ fun p _ => hs p
  · rw [show normalLaw k = (tableLaw k).map normalCoordinate from hp.map_eq.symm,
      integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable, he,
      integral_finsetSum _ (fun p _ => hs p), ← Submodule.norm_coe, norm_sq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ (fun q _ => hi p q)]
    simp [F, integral_const_mul, tableLaw_covariance, sq]

theorem normalLaw_norm_sq (k : ℕ) :
    Integrable (fun u => ‖u‖ ^ 2) (normalLaw k) ∧
    ∫ u, ‖u‖ ^ 2 ∂normalLaw k = Module.finrank ℝ (NormalSpace k) := by
  let b := stdOrthonormalBasis ℝ (NormalSpace k)
  simp_rw [← b.sum_sq_inner_right]
  refine ⟨integrable_finsetSum _ fun i _ => (normalLaw_second (b i)).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (normalLaw_second (b i)).1]
  simp_rw [(normalLaw_second _).2]
  simp

theorem normalLaw_integrable (k : ℕ) : Integrable (fun u => u) (normalLaw k) := by
  refine ((normalLaw_norm_sq k).1.add (integrable_const (1 : ℝ))).mono'
    continuous_id.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  change ‖u‖ ≤ ‖u‖ ^ 2 + 1
  nlinarith [sq_nonneg (‖u‖ - 1)]

theorem normalLaw_mean (k : ℕ) : ∫ u, u ∂normalLaw k = 0 := by
  have h (a : NormalSpace k) : ⟪a, ∫ u, u ∂normalLaw k⟫ = 0 := by
    have hp := measurePreserving_normalCoordinate k
    have hc : Continuous (fun u : NormalSpace k => (innerSL ℝ a) u) := by fun_prop
    change (innerSL ℝ a) (∫ u, u ∂normalLaw k) = 0
    rw [← (innerSL ℝ a).integral_comp_comm (normalLaw_integrable k),
      show normalLaw k = (tableLaw k).map normalCoordinate from hp.map_eq.symm,
      integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
    change ∫ x, ⟪a, normalCoordinate x⟫ ∂tableLaw k = 0
    simp_rw [inner_normalCoordinate]
    have hi (p : Cell k) : Integrable (fun x : E k => x p) (tableLaw k) := by
      by_contra hn
      exact zero_ne_one ((integral_undef hn).symm.trans (tableLaw_mean p))
    have hj (p : Cell k) : Integrable (fun x : E k => x p - 1) (tableLaw k) :=
      (hi p).sub (integrable_const _)
    rw [integral_finsetSum _ fun p _ => (hj p).const_mul (a.val p)]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_const_mul, integral_sub (hi p) (integrable_const _), tableLaw_mean]
    simp
  exact inner_self_eq_zero.mp (h _)

theorem sliceDensity_norm_sq (hk : 0 < k) :
    Integrable (fun u : NormalSpace k => (sliceDensity u).toReal * ‖u‖ ^ 2) ∧
    ∫ u : NormalSpace k, (sliceDensity u).toReal * ‖u‖ ^ 2 = (2 * k - 1 : ℕ) := by
  have ht := Filter.Eventually.of_forall (f := ae (volume : Measure (NormalSpace k)))
    fun u => (sliceDensity_ne_top hk u).lt_top
  refine ⟨(integrable_withDensity_iff_integrable_smul' (measurable_sliceDensity k) ht).mp
    (normalLaw_norm_sq k).1, ?_⟩
  have he := (normalLaw_norm_sq k).2
  rw [normalLaw, integral_withDensity_eq_integral_toReal_smul (measurable_sliceDensity k) ht,
    finrank_normalSpace hk] at he
  exact he

/-- A supporting affine majorant at an interior point, valid up to the boundary. -/
theorem concave_majorant_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {s : Set X} {g : X → ℝ}
    (hg : ConcaveOn ℝ s g) (h0 : (0 : X) ∈ interior s) :
    ∃ L : X →L[ℝ] ℝ, ∀ x ∈ s, g x ≤ g 0 + L x := by
  let A := {p : X × ℝ | p.1 ∈ s ∧ p.2 < g p.1}
  have ha : Convex ℝ A := hg.convex_strict_hypograph
  have hc := hg.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds h0)
  have hi : ((0 : X), g 0 - 1) ∈ interior A := by
    apply mem_interior_iff_mem_nhds.mpr
    have h1 : ∀ᶠ p : X × ℝ in nhds (0, g 0 - 1), p.1 ∈ s :=
      continuous_fst.continuousAt (mem_interior_iff_mem_nhds.mp h0)
    have h2 : ∀ᶠ p : X × ℝ in nhds (0, g 0 - 1), p.2 < g p.1 :=
      continuous_snd.continuousAt.eventually_lt (hc.comp (f := Prod.fst) (x := ((0 : X), g 0 - 1)) continuous_fst.continuousAt)
        (show g 0 - 1 < g 0 by linarith)
    exact h1.and h2
  have hn : ((0 : X), g 0) ∉ interior A :=
    fun h => (lt_irrefl (g 0)) (interior_subset h).2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point ha.interior isOpen_interior hn
  let l := f.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let c := f (0, 1)
  have he (x : X) (t : ℝ) : f (x, t) = l x + t * c := by
    rw [show (x, t) = (x, (0 : ℝ)) + t • ((0 : X), (1 : ℝ)) by simp, map_add, map_smul]
    rfl
  have hp : 0 < c := by
    have h := hf _ hi
    rw [he, he] at h
    linarith
  have hb : closure A ⊆ {p | f p ≤ f (0, g 0)} := by
    rw [← ha.closure_interior_eq_closure_of_nonempty_interior ⟨_, hi⟩]
    exact closure_minimal (fun p h => (hf p h).le) (isClosed_le f.continuous continuous_const)
  refine ⟨(-c⁻¹) • l, fun x hx => ?_⟩
  have ht : l x + g x * c ≤ l 0 + g 0 * c := by
    rw [← he, ← he]
    apply hb
    have h := (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => (x, t))
    exact h.continuousWithinAt.mem_closure
      (show g x ∈ closure (Iio (g x)) by simp) (fun t ht => ⟨hx, ht⟩)
  simp only [map_zero, zero_add] at ht
  simp only [smul_apply, smul_eq_mul]
  apply le_of_mul_le_mul_right _ hp
  field_simp
  linarith

theorem concave_log_sliceDensity (hk : 0 < k) :
    ConcaveOn ℝ {u : NormalSpace k | 0 < (sliceDensity u).toReal}
      (fun u => Real.log (sliceDensity u).toReal) := by
  have hf := sliceDensity_logConcave k
  refine ⟨?_, ?_⟩
  · convert hf.convex_gt 0 using 1
    ext x
    simp [ENNReal.toReal_pos_iff, lt_top_iff_ne_top, sliceDensity_ne_top hk]
  · intro x hx y hy a b ha hb hab
    have hxy := ENNReal.toReal_mono (sliceDensity_ne_top hk (a • x + b • y))
      (hf.rpow_mul_rpow_le ha hb hab)
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hxy
    have hx' : 0 < (sliceDensity x).toReal ^ a := Real.rpow_pos_of_pos hx a
    have hy' : 0 < (sliceDensity y).toReal ^ b := Real.rpow_pos_of_pos hy b
    have hlog := Real.log_le_log (mul_pos hx' hy') hxy
    rw [Real.log_mul hx'.ne' hy'.ne', Real.log_rpow hx, Real.log_rpow hy] at hlog
    simpa [smul_eq_mul, mul_comm] using hlog

/-- A Gaussian lower bound controls the negative part of the entropy integrand. -/
theorem integrable_entropy_of_majorant {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {f M : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hm : Measurable f) (hi : Integrable f)
    (hs : Integrable (fun x => f x * ‖x‖ ^ 2)) (hM : Integrable M)
    (hupper : ∀ x, f x * Real.log (f x) ≤ M x) :
    Integrable (fun x => f x * Real.log (f x)) := by
  have hr : Integrable (fun x : X => Real.exp (-1 * ‖x‖ ^ 2)) := by
    by_contra h
    have h0 := integral_undef h
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm zero_lt_one] at h0
    exact (ne_of_gt (by positivity)) h0
  refine integrable_of_le_of_le (hm.mul hm.log).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall hupper)
    ((hi.sub hs).sub hr) hM
  simp only [Pi.sub_apply]
  rcases (hf x).eq_or_lt with hz | hp
  · simp [← hz, (Real.exp_pos _).le]
  have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1 * ‖x‖ ^ 2)) hp)
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hp.le
  rw [mul_sub (f x) (_ / _) 1, mul_div_cancel₀ _ hp.ne'] at hmul
  linarith

/-- Jensen at the actual central slice. The affine majorant integrates to its value at zero. -/
theorem sliceDensity_jensen (hk : 0 < k) :
    Integrable (fun u : NormalSpace k =>
      (sliceDensity u).toReal * Real.log (sliceDensity u).toReal) ∧
    (∫ u : NormalSpace k, (sliceDensity u).toReal * Real.log (sliceDensity u).toReal) ≤
      Real.log (sliceDensity (0 : NormalSpace k)).toReal := by
  obtain ⟨L, hL⟩ := concave_majorant_zero (concave_log_sliceDensity hk)
    (zero_interior_sliceDensity hk)
  let c := Real.log (sliceDensity (0 : NormalSpace k)).toReal
  let M := fun u : NormalSpace k => (sliceDensity u).toReal * (c + L u)
  have ht : ∀ᵐ u : NormalSpace k, sliceDensity u < ∞ :=
    Filter.Eventually.of_forall fun u => (sliceDensity_ne_top hk u).lt_top
  have hi : Integrable (fun u => L u) (normalLaw k) :=
    L.integrable_comp (normalLaw_integrable k)
  have hm : Integrable M :=
    (integrable_withDensity_iff_integrable_smul' (measurable_sliceDensity k) ht
      (g := fun u => c + L u)).mp ((integrable_const _).add hi)
  have he : ∫ u, M u = c := by
    have h : ∫ u, (c + L u) ∂normalLaw k = c := by
      rw [integral_add (integrable_const _) hi, L.integral_comp_comm (normalLaw_integrable k),
        normalLaw_mean]
      simp
    rw [normalLaw, integral_withDensity_eq_integral_toReal_smul (measurable_sliceDensity k) ht] at h
    exact h
  have hu (u : NormalSpace k) :
      (sliceDensity u).toReal * Real.log (sliceDensity u).toReal ≤ M u := by
    rcases (ENNReal.toReal_nonneg (a := sliceDensity u)).eq_or_lt with hz | hp
    · simp [M, ← hz]
    exact mul_le_mul_of_nonneg_left (hL u hp) hp.le
  have hint := integrable_entropy_of_majorant (fun _ => ENNReal.toReal_nonneg)
    (measurable_sliceDensity k).ennreal_toReal (integrable_sliceDensity k)
    (sliceDensity_norm_sq hk).1 hm hu
  exact ⟨hint, (integral_mono hint hm hu).trans_eq he⟩

/-- Volume lemma (entropy.tex, lem:vol). Intrinsic volume of the nonnegative tables with every margin equal to k.
The estimate also holds in the zero-dimensional case k = 1. -/
theorem log_relative_volume_lower (hk : 0 < k) :
    (k : ℝ)^2 - (2 * (k : ℝ) - 1) / 2 * Real.log (2 * Real.pi * Real.exp 1) ≤
      Real.log (volume.real (relativeBody k k)) := by
  obtain ⟨hi, hj⟩ := sliceDensity_jensen hk
  obtain ⟨hs, ht⟩ := sliceDensity_norm_sq hk
  rw [← finrank_normalSpace hk] at ht
  have h := (gaussian_entropy_lower (fun _ => ENNReal.toReal_nonneg)
    (integrable_sliceDensity k) (integral_sliceDensity hk) hs ht hi).trans hj
  rw [log_sliceDensity_zero hk, finrank_normalSpace hk,
    Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  linarith

end BirkhoffMix
