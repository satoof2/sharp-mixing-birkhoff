module
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import BirkhoffMix.HeatAPI
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
open Real Filter intervalIntegral
namespace BirkhoffMix.SegmentHeat

/-- Length two gives frequencies jπ/2 in arclength, jπ in the unit coordinate. -/
def weight (t : ℝ) (n : ℕ) := exp (-(π^2 * t / 4) * ((n : ℝ) + 1)^2)

def wave (n : ℕ) (x : ℝ) := cos (((n : ℝ) + 1) * π * x)

def term (t : ℝ) (n : ℕ) (p : ℝ × ℝ) := weight t n * wave n p.1 * wave n p.2

def density (t u w : ℝ) := 1 + 2 * ∑' n, term t n (u,w)

theorem weights {t : ℝ} (ht : 0 < t) : Summable (weight t) :=
  Real.summable_exp_nat_mul_of_ge (c := -(π^2 * t / 4)) (by apply neg_neg_of_pos; positivity)
    (f := fun n => ((n : ℝ) + 1)^2) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem bound (t : ℝ) (n : ℕ) (p : ℝ × ℝ) : ‖term t n p‖ ≤ weight t n := by
  have h : 0 < weight t n := exp_pos _
  simp only [term, wave, Real.norm_eq_abs, abs_mul, abs_of_pos h]
  exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    (mul_le_of_le_one_right h.le (abs_cos_le_one _))

theorem absolute {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    Summable fun n => ‖term t n p‖ :=
  (weights ht).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => bound t n p)

theorem uniform {t : ℝ} (ht : 0 < t) :
    TendstoUniformly (fun s : Finset ℕ => fun p => ∑ n ∈ s, term t n p)
      (fun p => ∑' n, term t n p) atTop :=
  tendstoUniformly_tsum (weights ht) (bound t)

theorem continuous_density {t : ℝ} (ht : 0 < t) :
    Continuous fun p : ℝ × ℝ => density t p.1 p.2 :=
  continuous_const.add (continuous_const.mul
    (continuous_tsum (fun n => by unfold term wave; fun_prop) (weights ht) (bound t)))

def circle (t x : ℝ) := density t 0 x - 1

theorem periodic (t : ℝ) : Function.Periodic (circle t) 2 := by
  intro x
  unfold circle density
  congr 3
  apply tsum_congr
  intro n
  have h : wave n (x + 2) = wave n x := by
    unfold wave
    convert cos_add_nat_mul_two_pi (((n : ℝ) + 1) * π * x) (n+1) using 2
    push_cast
    ring
  simp only [term, h]

theorem even (t x : ℝ) : circle t (-x) = circle t x := by
  simp [circle, density, term, wave]

theorem average {t : ℝ} (ht : 0 < t) (u w : ℝ) :
    density t u w - 1 = (circle t (u-w) + circle t (u+w)) / 2 := by
  have hs (p : ℝ × ℝ) : Summable (fun n => term t n p) := (absolute ht p).of_norm
  have he : (∑' n, term t n (0,u-w)) + (∑' n, term t n (0,u+w)) =
      2 * ∑' n, term t n (u,w) := by
    rw [← (hs _).tsum_add (hs _), ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [term, wave, mul_zero, cos_zero, mul_sub, mul_add, cos_sub, cos_add]
    ring
  unfold circle density
  linarith

def tv (t u : ℝ) := (∫ w in (0 : ℝ)..1, |density t u w - 1|) / 2

theorem folded (g : ℝ → ℝ) (hg : Continuous g) (hp : Function.Periodic g 2) (u : ℝ) :
    (∫ w in (0 : ℝ)..1, (g (u-w) + g (u+w)) / 2) =
      (∫ x in (0 : ℝ)..2, g x) / 2 := by
  rw [integral_div, integral_add ((show Continuous (fun w => g (u-w)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun w => g (u+w)) by fun_prop).intervalIntegrable _ _),
    integral_comp_sub_left, integral_comp_add_left, sub_zero, add_zero,
    integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  convert congrArg (fun z : ℝ => z / 2) (hp.intervalIntegral_add_eq (u-1) 0) using 1
  ring_nf
  simp

theorem endpointMax {t : ℝ} (ht : 0 < t) (u : ℝ) :
    tv t u ≤ tv t 0 ∧ tv t 0 = tv t 1 := by
  let g := fun x => |circle t x|
  have hc (a : ℝ) : Continuous (fun w => density t a w - 1) :=
    ((continuous_density ht).comp (continuous_const.prodMk continuous_id)).sub continuous_const
  have hg : Continuous g := (hc 0).abs
  have hp : Function.Periodic g 2 := fun x => congrArg abs (periodic t x)
  have he (a : ℝ) (ha : ∀ w, circle t (a-w) = circle t (a+w)) :
      tv t a = ((∫ x in (0 : ℝ)..2, g x) / 2) / 2 := by
    unfold tv
    rw [← folded g hg hp a]
    congr 1
    apply integral_congr
    intro w _
    dsimp [g]
    rw [average ht, ha, add_self_div_two, add_self_div_two]
  rw [he 0 (by intro w; simpa using even t w), he 1 (by
    intro w
    rw [← even t (1-w), ← periodic t (-(1-w))]
    ring_nf)]
  refine ⟨?_, rfl⟩
  unfold tv
  rw [← folded g hg hp u]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply integral_mono_on (by norm_num) ((hc u).abs.intervalIntegrable _ _)
    ((show Continuous (fun w => (g (u-w) + g (u+w)) / 2) by fun_prop).intervalIntegrable _ _)
  intro w _
  rw [average ht, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

theorem mass {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∫ w in (0 : ℝ)..1, density t u w) = 1 := by
  let F := fun n w => term t n (u,w)
  have hF (n : ℕ) : Continuous (F n) := by unfold F term wave; fun_prop
  have hi (n : ℕ) := (hF n).intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume)
  have hz (n : ℕ) : (∫ w in (0 : ℝ)..1, F n w) = 0 := by
    simp only [F, term, wave]
    rw [integral_const_mul, integral_comp_mul_left cos (by positivity), integral_cos]
    simp only [mul_one, mul_zero, sin_zero, sub_zero]
    rw [← Nat.cast_add_one, sin_nat_mul_pi]
    simp
  have hs : Summable fun n => ∫ w in (0 : ℝ)..1, ‖F n w‖ := by
    refine (weights ht).of_nonneg_of_le (fun n => integral_nonneg (by norm_num)
      (fun w _ => norm_nonneg _)) fun n => ?_
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, weight t n :=
        integral_mono_on (by norm_num) (hi n).norm (intervalIntegrable_const)
          (fun w _ => bound t n (u,w))
      _ = _ := by simp
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  simp only [integral_of_le h01] at hs hz
  have he := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := F) (fun n => (hi n).1) hs
  simp only [hz, tsum_zero] at he
  have hc : Continuous (fun w => ∑' n, F n w) :=
    continuous_tsum hF (weights ht) (fun n w => bound t n (u,w))
  change (∫ w in (0 : ℝ)..1, 1 + 2 * ∑' n, F n w) = 1
  rw [integral_add intervalIntegrable_const ((show Continuous (fun w => 2 * ∑' n, F n w) from continuous_const.mul hc).intervalIntegrable _ _),
    integral_const_mul, integral_const, integral_of_le h01, ← he]
  simp

/-- Candidate evolution in segment coordinates, with the initial trace supplied separately. -/
def evolution (point : ℝ → V 2) (coord : V 2 → ℝ)
    (f : BoundedContinuousFunction (V 2) ℝ) (t : ℝ) (x : V 2) :=
  if 0 < t then ∫ w in (0 : ℝ)..1, density t (coord x) w * f (point w) else f x

/-- General uniqueness step. The weak equation for arbitrary
coordinates is supplied by the caller. -/
theorem identify {P : HeatKernel 2} (hP : NeumannSpec 2 1 P)
    (hu : NeumannUnique 2 1) (point : ℝ → V 2) (coord : V 2 → ℝ)
    (hw : ∀ f : BoundedContinuousFunction (V 2) ℝ, WeakNeumann 1 f (evolution point coord f))
    (t : ℝ) (ht : 0 < t) (x : V 2) (hx : x ∈ relativeBody 2 1)
    (f : BoundedContinuousFunction (V 2) ℝ) :
    (∫ y, f y ∂P t.toNNReal x) =
      ∫ w in (0 : ℝ)..1, density t (coord x) w * f (point w) := by
  simpa only [evolution, ht, ↓reduceIte] using
    hu f _ _ (hP.weak f) (hw f) t ht.le hx

open MeasureTheory Set
open scoped ENNReal

/-- Inverse of the centered top-left entry. -/
def axis (s : ℝ) : V 2 :=
  ⟨WithLp.toLp 2 (fun p : Cell 2 => if p.1 = p.2 then s else -s), by
    constructor <;> intro i <;> fin_cases i <;> simp [Fin.sum_univ_two]⟩

theorem axis_entry (v : V 2) : axis (v.val (0,0)) = v := by
  have h0 := v.property.1 0
  have h1 := v.property.1 1
  have h2 := v.property.2 0
  simp only [Fin.sum_univ_two] at h0 h1 h2
  apply Subtype.ext
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [axis] <;> linarith

def line : ℝ ≃L[ℝ] V 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := axis
      invFun := fun v => v.val (0,0)
      left_inv := fun _ => rfl
      right_inv := axis_entry
      map_add' := by
        intro x y
        apply Subtype.ext
        ext p
        simp [axis]
        split <;> ring
      map_smul' := by
        intro c x
        apply Subtype.ext
        ext p
        simp [axis] }

def point (u : ℝ) := line (u + -(1/2))
def coord (x : V 2) := line.symm x + 1/2

@[simp] theorem coord_point (u : ℝ) : coord (point u) = u := by
  simp [coord, point]

@[simp] theorem point_coord (x : V 2) : point (coord x) = x := by
  simp [coord, point]

@[fun_prop] theorem continuous_point : Continuous point := by unfold point; fun_prop
@[fun_prop] theorem continuous_coord : Continuous coord := by unfold coord; fun_prop

theorem mem_point (u : ℝ) : point u ∈ relativeBody 2 1 ↔ u ∈ Icc (0:ℝ) 1 := by
  rw [mem_relativeBody]
  change (∀ p : Cell 2, 0 ≤ 1 / (↑(2:ℕ) : ℝ) +
    (if p.1 = p.2 then u + -(1/2) else -(u + -(1/2)))) ↔ _
  norm_num
  constructor <;> intro h <;> grind

theorem dist_point (u w : ℝ) : dist (point u) (point w) = 2 * |u-w| := by
  rw [dist_eq_norm]
  have hs : ‖point u - point w‖ ^ 2 = (2 * |u-w|)^2 := by
    change ‖(axis (u + -(1/2))).val - (axis (w + -(1/2))).val‖ ^ 2 = _
    rw [BirkhoffMix.norm_sq, Fintype.sum_prod_type, mul_pow, sq_abs]
    simp [axis, Fin.sum_univ_two]
    ring
  nlinarith [norm_nonneg (point u - point w), abs_nonneg (u-w)]

theorem map_point :
    (volume.restrict (Icc (0:ℝ) 1)).map point = relativeUniform 2 1 := by
  have hm := continuous_point.measurable
  have he : point ⁻¹' relativeBody 2 1 = Icc (0:ℝ) 1 := Set.ext mem_point
  have hh : ((volume : Measure ℝ).map line).IsAddHaarMeasure :=
    line.toContinuousAddEquiv.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul ((volume : Measure ℝ).map line) volume
  rw [← Measure.coe_nnreal_smul] at h
  have hp : (volume : Measure ℝ).map point = volume.map line := by
    change volume.map (line ∘ (fun x : ℝ => x + -(1/2))) = _
    rw [← Measure.map_map line.continuous.measurable (by fun_prop),
      map_add_right_eq_self]
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞, (volume.restrict (Icc (0:ℝ) 1)).map point =
      c • volume.restrict (relativeBody 2 1) := by
    rw [← he, ← Measure.restrict_map hm (compact_relativeBody 2 1).measurableSet,
      hp, h, Measure.restrict_smul]
    exact ⟨_, rfl⟩
  have ht := congrArg (fun μ : Measure (V 2) => μ univ) hc
  simp [Measure.map_apply hm] at ht
  have hn := (relative_volume_pos (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)).ne'
  have hf := (relative_volume_lt_top 2 1).ne
  have heq : c = (volume (relativeBody 2 1))⁻¹ := by
    apply (ENNReal.mul_left_inj hn hf).mp
    rw [← ht, ENNReal.inv_mul_cancel hn hf]
  rw [hc, heq, relativeUniform]

theorem integral_point {f : V 2 → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂relativeUniform 2 1) = ∫ u in (0:ℝ)..1, f (point u) := by
  rw [← map_point, MeasureTheory.integral_map continuous_point.measurable.aemeasurable
    hf.aestronglyMeasurable, integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]

theorem spatial (f : BoundedContinuousFunction (V 2) ℝ) (t : ℝ) :
    Continuous (evolution point coord f t) := by
  unfold evolution
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    apply continuous_parametric_intervalIntegral_of_continuous'
    exact ((continuous_density ht).comp
      ((continuous_coord.comp continuous_fst).prodMk continuous_snd)).mul
      (f.continuous.comp (continuous_point.comp continuous_snd))
  · simpa only [ht, ↓reduceIte] using f.continuous

theorem continuous_row {t : ℝ} (ht : 0 < t) (x : V 2) :
    Continuous (fun y => density t (coord x) (coord y)) := by
  let j : V 2 → ℝ × ℝ := fun y => (coord x, coord y)
  have hj : Continuous j := continuous_const.prodMk continuous_coord
  simpa only [Function.comp_def, j] using (continuous_density ht).comp hj

theorem integral_density {t : ℝ} (ht : 0 < t) (x : V 2) :
    (∫ y, density t (coord x) (coord y) ∂relativeUniform 2 1) = 1 := by
  rw [integral_point]
  · simp only [coord_point]; exact mass ht (coord x)
  · exact continuous_row ht x

theorem intrinsic_endpointMax {t : ℝ} (ht : 0 < t) (x : V 2) :
    let D := fun z => (∫ y, |density t (coord z) (coord y) - 1| ∂relativeUniform 2 1) / 2
    D x ≤ D (point 0) ∧ D (point 0) = D (point 1) := by
  have h (z : V 2) :
      (∫ y, |density t (coord z) (coord y) - 1| ∂relativeUniform 2 1) / 2 = tv t (coord z) := by
    rw [integral_point]
    · simp only [coord_point, tv]
    · exact (((continuous_density ht).comp
        (continuous_const.prodMk continuous_coord)).sub continuous_const).abs
  dsimp only
  simp only [h]
  simp only [coord_point]
  exact endpointMax ht (coord x)


/-- Differentiation in the unit coordinate costs one factor of the frequency. -/
def freq (n : ℕ) := ((n : ℝ) + 1) * π

theorem weighted_freq {t : ℝ} (ht : 0 < t) :
    Summable fun n => weight t n * freq n := by
  let r := π^2 * t / 4
  have hr : 0 < r := by unfold r; positivity
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 1 hr
  have h := (summable_nat_add_iff 1).mpr hs
  refine (h.mul_right π).of_nonneg_of_le (fun n => by unfold weight freq; positivity) ?_
  intro n
  simp only [pow_one, Nat.cast_add, Nat.cast_one]
  unfold freq
  rw [← mul_assoc, mul_comm (weight t n)]
  apply mul_le_mul_of_nonneg_right _ pi_pos.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (neg_nonpos.mpr hr.le)

def dterm (t : ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  weight t n * (-sin (freq n * p.1) * freq n) * wave n p.2

theorem dbound (t : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    ‖dterm t n p‖ ≤ weight t n * freq n := by
  have hw : 0 < weight t n := exp_pos _
  have hf : 0 < freq n := by unfold freq; positivity
  simp only [dterm, wave, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hw, abs_of_pos hf]
  apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hf.le (abs_sin_le_one _)) hw.le

def slope (t u w : ℝ) := 2 * ∑' n, dterm t n (u,w)

theorem continuous_slope {t : ℝ} (ht : 0 < t) :
    Continuous fun p : ℝ × ℝ => slope t p.1 p.2 :=
  continuous_const.mul (continuous_tsum (fun n => by unfold dterm wave; fun_prop)
    (weighted_freq ht) (dbound t))

theorem density_deriv {t : ℝ} (ht : 0 < t) (u w : ℝ) :
    HasDerivAt (fun x => density t x w) (slope t u w) u := by
  have hd (n : ℕ) (x : ℝ) :
      HasDerivAt (fun y => term t n (y,w)) (dterm t n (x,w)) x := by
    have h : HasDerivAt (fun y => freq n * y) (freq n) x := by
      simpa using (hasDerivAt_id' x).const_mul (freq n)
    exact (h.cos.const_mul (weight t n)).mul_const (wave n w)
  have h := hasDerivAt_tsum (g := fun n x => term t n (x,w))
    (g' := fun n x => dterm t n (x,w)) (y₀ := u) (weighted_freq ht) hd
    (fun n x => dbound t n (x,w)) (absolute ht (u,w)).of_norm u
  exact (h.const_mul 2).const_add 1

theorem slope_boundary (t w : ℝ) : slope t 0 w = 0 ∧ slope t 1 w = 0 := by
  have h (n : ℕ) : sin (freq n) = 0 := by
    unfold freq
    rw [← Nat.cast_add_one, sin_nat_mul_pi]
  simp [slope, dterm, h]

open scoped Topology

private theorem deriv_integral {F G : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ x w, HasDerivAt (fun y => F y w) (G x w) x) (u : ℝ) :
    HasDerivAt (fun x => ∫ w in (0:ℝ)..1, F x w) (∫ w in (0:ℝ)..1, G u w) u := by
  let s := Icc (u-1) (u+1)
  have hs : s ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (s ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn hg.continuousOn
  have hF (x : ℝ) : Continuous (F x) := hf.comp (continuous_const.prodMk continuous_id)
  have hG : Continuous (G u) := hg.comp (continuous_const.prodMk continuous_id)
  simp only [integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (μ := volume.restrict (Icc (0:ℝ) 1)) (bound := fun _ => C) hs
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF u).integrableOn_Icc) hG.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun w hw x hx => hC (x,w) ⟨hx,hw⟩)
    (integrable_const C) (Eventually.of_forall fun w x _ => hd x w)).2

abbrev Test := BoundedContinuousFunction (V 2) ℝ

def velocity (f : Test) (t u : ℝ) :=
  ∫ w in (0:ℝ)..1, slope t u w * f (point w)

theorem continuous_velocity (f : Test) {t : ℝ} (ht : 0 < t) :
    Continuous (velocity f t) := by
  unfold velocity
  apply continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_slope ht).mul (f.continuous.comp (continuous_point.comp continuous_snd))

theorem velocity_boundary (f : Test) (t : ℝ) :
    velocity f t 0 = 0 ∧ velocity f t 1 = 0 := by
  simp [velocity, fun w => (slope_boundary t w).1, fun w => (slope_boundary t w).2]

theorem velocity_deriv (f : Test) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun x => ∫ w in (0:ℝ)..1, density t x w * f (point w))
      (velocity f t u) u := by
  have hc := f.continuous.comp (continuous_point.comp (continuous_snd (X := ℝ)))
  exact deriv_integral (F := fun x w => density t x w * f (point w))
    (G := fun x w => slope t x w * f (point w))
    ((continuous_density ht).mul hc) ((continuous_slope ht).mul hc)
    (fun x w => (density_deriv ht x w).mul_const _) u

/-- The tangent has squared norm four, so its dual vector is one quarter of it. -/
def normalCoord : V 2 := (1 / 4 : ℝ) • axis 1

set_option backward.isDefEq.respectTransparency false in
theorem inner_coord : innerSL ℝ normalCoord = line.symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨s,rfl⟩ := line.surjective x
  change inner ℝ normalCoord (line s) = line.symm (line s)
  rw [line.symm_apply_apply, normalCoord, real_inner_smul_left]
  change 1 / 4 * inner ℝ (axis 1).val (axis s).val = s
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [axis, Fin.sum_univ_two]
  ring

def spatialGradient (f : Test) (t : ℝ) (x : V 2) :=
  velocity f t (coord x) • normalCoord

theorem smooth (f : Test) {t : ℝ} (ht : 0 < t) :
    SmoothGradient (evolution point coord f t) (spatialGradient f t) := by
  refine ⟨((continuous_velocity f ht).comp continuous_coord).smul continuous_const, ?_⟩
  intro x
  have hc : HasFDerivAt coord line.symm.toContinuousLinearMap x :=
    (line.symm.toContinuousLinearMap.hasFDerivAt).add_const _
  have h := (velocity_deriv f ht (coord x)).comp_hasFDerivAt x hc
  unfold evolution spatialGradient
  simp only [ht, ↓reduceIte, map_smul, inner_coord]
  exact h

private theorem memLp_continuous {F : Type} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : V 2 → F} (hf : Continuous f) : MemLp f 2 (relativeUniform 2 1) := by
  have := relativeUniform_prob (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
  obtain ⟨C,hC⟩ := (compact_relativeBody 2 1).exists_bound_of_continuousOn hf.continuousOn
  have ha : ∀ᵐ x ∂relativeUniform 2 1, x ∈ relativeBody 2 1 :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody 2 1).measurableSet) _
  exact MemLp.of_bound hf.aestronglyMeasurable C (ha.mono hC)

set_option backward.isDefEq.respectTransparency false in
theorem sobolev (f : Test) {t : ℝ} (ht : 0 < t) :
    HeatSobolev 1 (evolution point coord f t) (spatialGradient f t) := by
  exact ⟨memLp_continuous (spatial f t), memLp_continuous (smooth f ht).1,
    fun _ => evolution point coord f t, fun _ => spatialGradient f t,
    fun _ => smooth f ht, by simp, by simp⟩

/-- The scalar test derivative in the unit coordinate is the pairing with
the full tangent, including at the two endpoints. -/
theorem test_deriv {φ : V 2 → ℝ} {ψ : V 2 → V 2} (hs : SmoothGradient φ ψ) (w : ℝ) :
    HasDerivAt (fun u => φ (point u)) (inner ℝ (ψ (point w)) (axis 1)) w := by
  have hp : HasDerivAt point (axis 1) w := by
    have h : HasDerivAt (fun x : ℝ => x + -(1/2)) 1 w :=
      (hasDerivAt_id' w).add_const _
    exact line.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt w h
  exact (hs.2 (point w)).comp_hasDerivAt w hp

set_option backward.isDefEq.respectTransparency false in
theorem gradient_pair (f : Test) (t w : ℝ) (v : V 2) :
    inner ℝ (spatialGradient f t (point w)) v =
      velocity f t w * inner ℝ v (axis 1) / 4 := by
  rw [spatialGradient, coord_point, normalCoord, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm v]
  ring

/-- A uniform majorant for the second spatial derivative on every positive time strip. -/
def major (t : ℝ) (n : ℕ) := weight t n * freq n ^ 2

theorem summable_major {t : ℝ} (ht : 0 < t) : Summable (major t) := by
  let r := π^2 * t / 4
  have hr : 0 < r := by unfold r; positivity
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 2 hr
  have h := (summable_nat_add_iff 1).mpr hs
  refine (h.mul_right (π^2)).of_nonneg_of_le (fun n => by unfold major weight; positivity) ?_
  intro n
  simp only [Nat.cast_add, Nat.cast_one, major, freq, mul_pow]
  rw [← mul_assoc, mul_comm (weight t n)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (neg_nonpos.mpr hr.le)

def curvatureTerm (t : ℝ) (n : ℕ) (p : ℝ × ℝ) := -(term t n p) * freq n ^ 2

theorem curvature_bound {a t : ℝ} (ha : a ≤ t) (n : ℕ) (p : ℝ × ℝ) :
    ‖curvatureTerm t n p‖ ≤ major a n := by
  rw [curvatureTerm, norm_mul, norm_neg, Real.norm_eq_abs (freq n ^ 2), abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_right ((bound t n p).trans ?_) (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg π)]

def curvature (t u w : ℝ) := 2 * ∑' n, curvatureTerm t n (u,w)

theorem continuous_curvature {t : ℝ} (ht : 0 < t) :
    Continuous fun p : ℝ × ℝ => curvature t p.1 p.2 :=
  continuous_const.mul (continuous_tsum (fun n => by unfold curvatureTerm term wave; fun_prop)
    (summable_major ht) (curvature_bound le_rfl))

theorem slope_deriv {t : ℝ} (ht : 0 < t) (u w : ℝ) :
    HasDerivAt (fun x => slope t x w) (curvature t u w) u := by
  have hd (n : ℕ) (x : ℝ) :
      HasDerivAt (fun y => dterm t n (y,w)) (curvatureTerm t n (x,w)) x := by
    have h : HasDerivAt (fun y => freq n * y) (freq n) x := by
      simpa using (hasDerivAt_id' x).const_mul (freq n)
    convert (((h.sin.neg.mul_const (freq n)).const_mul (weight t n)).mul_const (wave n w)) using 1 <;> try rfl
    simp only [curvatureTerm, term, wave, freq]
    ring
  have h0 : Summable (fun n => dterm t n (u,w)) :=
    .of_norm_bounded (weighted_freq ht) (fun n => dbound t n (u,w))
  exact (hasDerivAt_tsum (g := fun n x => dterm t n (x,w))
    (g' := fun n x => curvatureTerm t n (x,w)) (y₀ := u) (summable_major ht) hd
    (fun n x => curvature_bound le_rfl n (x,w)) h0 u).const_mul 2

theorem density_time {t : ℝ} (ht : 0 < t) (u w : ℝ) :
    HasDerivAt (fun s => density s u w) (curvature t u w / 4) t := by
  have hd (n : ℕ) (s : ℝ) :
      HasDerivAt (fun y => term y n (u,w)) (curvatureTerm s n (u,w) / 4) s := by
    have h := (((((hasDerivAt_id' s).const_mul (π^2)).div_const 4).neg).mul_const
      (((n:ℝ)+1)^2)).exp
    convert (h.mul_const (wave n u)).mul_const (wave n w) using 1 <;> try rfl
    simp only [curvatureTerm, term, weight, freq, Pi.neg_apply]
    ring
  have hmem : t ∈ Ioi (t/2) := by simp; linarith
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n s => term s n (u,w))
    (g' := fun n s => curvatureTerm s n (u,w) / 4)
    (summable_major (half_pos ht)) isOpen_Ioi isPreconnected_Ioi
    (fun n s _ => hd n s) (fun n s hs => by
      rw [norm_div, Real.norm_eq_abs (4:ℝ), abs_of_pos (by norm_num : (0:ℝ) < 4)]
      exact (div_le_self (norm_nonneg _) (by norm_num)).trans
        (curvature_bound (le_of_lt hs) n (u,w))) hmem (absolute ht (u,w)).of_norm hmem
  convert (h.const_mul 2).const_add 1 using 1 <;> try rfl
  simp only [curvature, tsum_div_const]
  ring

def rate (f : Test) (t u : ℝ) :=
  (∫ w in (0:ℝ)..1, curvature t u w * f (point w)) / 4

theorem continuous_rate (f : Test) {t : ℝ} (ht : 0 < t) :
    Continuous (rate f t) := by
  unfold rate
  apply Continuous.div_const
  apply continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_curvature ht).mul (f.continuous.comp (continuous_point.comp continuous_snd))

theorem flux_deriv (f : Test) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun x => velocity f t x / 4) (rate f t u) u := by
  have hc := f.continuous.comp (continuous_point.comp (continuous_snd (X := ℝ)))
  exact (deriv_integral (F := fun x w => slope t x w * f (point w))
    (G := fun x w => curvature t x w * f (point w))
    ((continuous_slope ht).mul hc) ((continuous_curvature ht).mul hc)
    (fun x w => (slope_deriv ht x w).mul_const _) u).div_const 4

set_option backward.isDefEq.respectTransparency false in
theorem green_smooth (f : Test) {t : ℝ} (ht : 0 < t)
    {φ : V 2 → ℝ} {ψ : V 2 → V 2} (hs : SmoothGradient φ ψ) :
    (∫ x, rate f t (coord x) * φ x ∂relativeUniform 2 1) =
      -(∫ x, inner ℝ (spatialGradient f t x) (ψ x) ∂relativeUniform 2 1) := by
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hs.2 x).continuousAt
  have ha : Continuous (fun x => rate f t (coord x) * φ x) :=
    ((continuous_rate f ht).comp continuous_coord).mul hc
  have hb : Continuous (fun x => inner ℝ (spatialGradient f t x) (ψ x)) :=
    (smooth f ht).1.inner hs.1
  have hA : Continuous (fun u => rate f t (coord (point u)) * φ (point u)) := ha.comp continuous_point
  have hB : Continuous (fun u => inner ℝ (spatialGradient f t (point u)) (ψ (point u))) :=
    hb.comp continuous_point
  rw [integral_point ha, integral_point hb, eq_neg_iff_add_eq_zero,
    ← integral_add (hA.intervalIntegrable _ _)
      (hB.intervalIntegrable _ _)]
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => velocity f t x / 4 * φ (point x))]
  · simp [(velocity_boundary f t).1, (velocity_boundary f t).2]
  · intro x _
    convert (flux_deriv f ht x).mul (test_deriv hs x) using 1
    rw [coord_point, gradient_pair]
    ring
  · exact (hA.add hB).intervalIntegrable _ _

private theorem pairing_limit {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {b a : V 2 → F} {seq : ℕ → V 2 → F}
    (hb : MemLp b 2 (relativeUniform 2 1)) (ha : MemLp a 2 (relativeUniform 2 1))
    (hn : ∀ n, MemLp (seq n) 2 (relativeUniform 2 1))
    (hl : Tendsto (fun n => eLpNorm (seq n - a) 2 (relativeUniform 2 1)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (b x) (seq n x) ∂relativeUniform 2 1)
      atTop (𝓝 (∫ x, inner ℝ (b x) (a x) ∂relativeUniform 2 1)) := by
  have he {v : V 2 → F} (hv : MemLp v 2 (relativeUniform 2 1)) :
      inner ℝ (hb.toLp b) (hv.toLp v) = ∫ x, inner ℝ (b x) (v x) ∂relativeUniform 2 1 := by
    rw [L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hb.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have h : Tendsto (fun n => (hn n).toLp (seq n)) atTop (𝓝 (ha.toLp a)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using hl
  have ht : Tendsto (fun n => inner ℝ (hb.toLp b) ((hn n).toLp (seq n))) atTop
      (𝓝 (inner ℝ (hb.toLp b) (ha.toLp a))) := tendsto_const_nhds.inner h
  simp only [he] at ht
  exact ht

theorem green (f : Test) {t : ℝ} (ht : 0 < t)
    {φ : V 2 → ℝ} {ψ : V 2 → V 2} (hs : HeatSobolev 1 φ ψ) :
    (∫ x, rate f t (coord x) * φ x ∂relativeUniform 2 1) =
      -(∫ x, inner ℝ (spatialGradient f t x) (ψ x) ∂relativeUniform 2 1) := by
  obtain ⟨hp,hq,p,q,hsm,hp',hq'⟩ := hs
  have hr : Continuous (fun x => rate f t (coord x)) := (continuous_rate f ht).comp continuous_coord
  have ha := pairing_limit (memLp_continuous hr) hp (seq := p)
    (fun n => memLp_continuous (continuous_iff_continuousAt.mpr
      fun x => ((hsm n).2 x).continuousAt)) hp'
  have hb := pairing_limit (memLp_continuous (smooth f ht).1) hq (seq := q)
    (fun n => memLp_continuous (hsm n).1) hq'
  have he (a b : ℝ) : inner ℝ a b = a * b := by rw [Real.inner_apply]
  simp only [he] at ha
  apply tendsto_nhds_unique _ hb.neg
  refine ha.congr' (Eventually.of_forall fun n => ?_)
  exact green_smooth f ht (hsm n)

private theorem curvature_dom {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ s > a, ∀ u w, ‖curvature s u w / 4‖ ≤ C := by
  refine ⟨‖(2:ℝ)‖ * (∑' n, major a n), fun s hs u w => ?_⟩
  rw [norm_div, Real.norm_eq_abs (4:ℝ), abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply (div_le_self (norm_nonneg _) (by norm_num)).trans
  rw [curvature, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := (summable_major ha).of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => curvature_bound hs.le n (u,w))
  exact (norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (fun n => curvature_bound hs.le n (u,w)) (summable_major ha))

private theorem rate_formula (f : Test) (t u : ℝ) :
    rate f t u = ∫ w in Icc (0:ℝ) 1, curvature t u w / 4 * f (point w) := by
  unfold rate
  rw [← intervalIntegral.integral_div, integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  simp only [div_mul_eq_mul_div]

theorem evolution_deriv (f : Test) {t : ℝ} (ht : 0 < t) (x : V 2) :
    HasDerivAt (fun s => evolution point coord f s x) (rate f t (coord x)) t := by
  let u := coord x
  let F := fun s w => density s u w * f (point w)
  let G := fun s w => curvature s u w / 4 * f (point w)
  have hc (s : ℝ) (hs : 0 < s) : Continuous (F s) :=
    ((continuous_density hs).comp (continuous_const.prodMk continuous_id)).mul
      (f.continuous.comp continuous_point)
  have hg : Continuous (G t) :=
    (((continuous_curvature ht).comp (continuous_const.prodMk continuous_id)).div_const _).mul
      (f.continuous.comp continuous_point)
  obtain ⟨C,hC⟩ := curvature_dom (half_pos ht)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (μ := volume.restrict (Icc (0:ℝ) 1)) (bound := fun w => C * ‖f (point w)‖)
    (Ioi_mem_nhds (half_lt_self ht))
    ((eventually_gt_nhds ht).mono fun s hs => (hc s hs).aestronglyMeasurable)
    (hc t ht).integrableOn_Icc hg.aestronglyMeasurable
    (Eventually.of_forall fun w s hs => by
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC s hs u w) (norm_nonneg _))
    (show Continuous (fun w => C * ‖f (point w)‖) by fun_prop).integrableOn_Icc
    (Eventually.of_forall fun w s hs =>
      (density_time ((half_pos ht).trans hs) u w).mul_const (f (point w)))
  rw [rate_formula]
  apply h.2.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  simp only [evolution, show 0 < s from hs, ↓reduceIte, integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc, F, u]

private theorem rate_dom (f : Test) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, ∀ s > a, ∀ u, ‖rate f s u‖ ≤ B := by
  obtain ⟨C,hC⟩ := curvature_dom ha
  refine ⟨C * ‖f‖ * volume.real (Icc (0:ℝ) 1), fun s hs u => ?_⟩
  rw [rate_formula]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro w _
  rw [norm_mul]
  exact mul_le_mul (hC s hs u w) (f.norm_coe_le_norm _) (norm_nonneg _)
    ((norm_nonneg _).trans (hC s hs u w))

theorem weak_time (f : Test) {φ : V 2 → ℝ} {ψ : V 2 → V 2}
    (hs : HeatSobolev 1 φ ψ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, evolution point coord f s x * φ x ∂relativeUniform 2 1)
      (-(∫ x, inner ℝ (spatialGradient f t x) (ψ x) ∂relativeUniform 2 1)) t := by
  have := relativeUniform_prob (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
  obtain ⟨B,hB⟩ := rate_dom f (half_pos ht)
  have hr : Continuous (fun x => rate f t (coord x)) := (continuous_rate f ht).comp continuous_coord
  rw [← green f ht hs]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => evolution point coord f s x * φ x)
    (F' := fun s x => rate f s (coord x) * φ x)
    (μ := relativeUniform 2 1) (bound := fun x => B * ‖φ x‖)
    (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun s => (spatial f s).aestronglyMeasurable.mul hs.1.aestronglyMeasurable)
    ((memLp_continuous (spatial f t)).integrable_mul hs.1)
    (hr.aestronglyMeasurable.mul hs.1.aestronglyMeasurable)
    (Eventually.of_forall fun x s h => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB s h _) (norm_nonneg _))
    ((hs.1.integrable (by norm_num)).norm.const_mul B)
    (Eventually.of_forall fun x s h =>
      (evolution_deriv f ((half_pos ht).trans h) x).mul_const (φ x))).2

/-- Right continuity at zero against Sobolev tests. -/
def InitialTrace (f : Test) : Prop :=
  ∀ φ ψ, HeatSobolev 1 φ ψ →
    ContinuousWithinAt (fun t => ∫ x, evolution point coord f t x * φ x ∂relativeUniform 2 1)
      (Ici 0) 0

open HurwitzZeta

theorem circle_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ circle t x + 1 := by
  let r := π * t / 4
  have hr : 0 < r := by unfold r; positivity
  have he : circle t x = cosKernel ↑(x/2) r - 1 := by
    rw [← (hasSum_nat_cosKernel₀ (x/2) hr).tsum_eq]
    simp only [circle, density, add_sub_cancel_left, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [term, wave, weight, mul_zero, cos_zero, mul_one]
    rw [show 2 * π * (x/2) * ((n:ℝ)+1) = ((n:ℝ)+1)*π*x by ring,
      show -π * ((n:ℝ)+1)^2 * r = -(π^2*t/4)*((n:ℝ)+1)^2 by unfold r; ring]
    ring
  rw [he, sub_add_cancel]
  have h : 0 ≤ evenKernel ↑(x/2) (1/r) := by
    rw [← (hasSum_int_evenKernel (x/2) (one_div_pos.mpr hr)).tsum_eq]
    exact tsum_nonneg fun _ => (exp_pos _).le
  rw [evenKernel_functional_equation, one_div_one_div] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem density_nonneg {t : ℝ} (ht : 0 < t) (u w : ℝ) : 0 ≤ density t u w := by
  linarith [average ht u w, circle_nonneg ht (u-w), circle_nonneg ht (u+w)]

private theorem integral_freq (a : ℝ) (ha : a ≠ 0) (hz : sin a = 0) :
    (∫ x in (0:ℝ)..1, cos (a*x)) = 0 := by
  rw [integral_comp_mul_left cos ha, integral_cos]
  simp [hz]

private theorem sin_freq (n : ℕ) : sin (freq n) = 0 := by
  unfold freq
  rw [← Nat.cast_add_one, sin_nat_mul_pi]

private theorem wave_orthogonal (n m : ℕ) :
    (∫ x in (0:ℝ)..1, wave n x * wave m x) = if n = m then 1/2 else 0 := by
  have hn : 0 < freq n := by unfold freq; positivity
  have hm : 0 < freq m := by unfold freq; positivity
  have he (x : ℝ) : wave n x * wave m x =
      (cos ((freq n - freq m)*x) + cos ((freq n + freq m)*x)) / 2 := by
    rw [sub_mul, add_mul, cos_sub, cos_add]
    unfold wave freq
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((show Continuous (fun x => cos ((freq n - freq m)*x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => cos ((freq n + freq m)*x)) by fun_prop).intervalIntegrable _ _),
    integral_freq (freq n + freq m) (by positivity) (by simp [sin_add, sin_freq])]
  split
  · subst m; simp
  · rename_i h
    have hne : freq n - freq m ≠ 0 := by
      unfold freq
      simp [sub_eq_zero, mul_left_inj' pi_ne_zero, h]
    rw [integral_freq _ hne (by simp [sin_sub, sin_freq])]
    norm_num

theorem wave_moment {t : ℝ} (ht : 0 < t) (u : ℝ) (m : ℕ) :
    (∫ x in (0:ℝ)..1, density t u x * wave m x) = weight t m * wave m u := by
  let F := fun n x => term t n (u,x) * wave m x
  have hF (n : ℕ) : Continuous (F n) := by unfold F term wave; fun_prop
  have hb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ weight t n := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (show ‖wave m x‖ ≤ 1 by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).trans (bound t n _)
  have hi (n : ℕ) := (hF n).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have hs : Summable fun n => ∫ x in (0:ℝ)..1, ‖F n x‖ := by
    refine (weights ht).of_nonneg_of_le (fun n => intervalIntegral.integral_nonneg (by norm_num)
      (fun x _ => norm_nonneg _)) fun n => ?_
    calc
      _ ≤ ∫ _ in (0:ℝ)..1, weight t n :=
        intervalIntegral.integral_mono_on zero_le_one (hi n).norm intervalIntegrable_const
          (fun x _ => hb n x)
      _ = _ := by simp
  have hz (n : ℕ) : (∫ x in (0:ℝ)..1, F n x) =
      weight t n * wave n u * (if n = m then 1/2 else 0) := by
    simp only [F, term, mul_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, wave_orthogonal]
  simp only [integral_of_le zero_le_one] at hs hz
  have he := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := F) (fun n => (hi n).1) hs
  rw [tsum_eq_single m (fun n hn => by rw [hz, ite_eq_right hn, mul_zero]), hz, ite_eq_left rfl] at he
  have hc : Continuous (fun x => ∑' n, F n x) := continuous_tsum hF (weights ht) hb
  have hw : Continuous (wave m) := by unfold wave; fun_prop
  have heq (x : ℝ) : density t u x * wave m x = wave m x + 2 * ∑' n, F n x := by
    simp only [density, F, tsum_mul_right, add_mul, one_mul, mul_assoc]
  simp_rw [heq]
  rw [intervalIntegral.integral_add (hw.intervalIntegrable _ _)
      ((show Continuous (fun x => 2 * ∑' n, F n x) from continuous_const.mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    show (∫ x in (0:ℝ)..1, wave m x) = 0 from
      integral_freq (freq m) (by unfold freq; positivity) (sin_freq m),
    integral_of_le zero_le_one, ← he]
  ring

private theorem wave_double (x : ℝ) : wave 1 x = 2 * wave 0 x ^ 2 - 1 := by
  simp only [wave, Nat.cast_one, Nat.cast_zero, zero_add, one_mul]
  rw [show (1+1)*π*x = 2*(π*x) by ring, cos_two_mul]

def variance (t u : ℝ) :=
  (1/2 + wave 0 u ^ 2) - 2 * wave 0 u * (weight t 0 * wave 0 u)
    + 1/2 * (weight t 1 * wave 1 u)

theorem variance_eq {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∫ x in (0:ℝ)..1, density t u x * (wave 0 x - wave 0 u)^2) = variance t u := by
  have hc : Continuous (density t u) :=
    (continuous_density ht).comp (continuous_const.prodMk continuous_id)
  have hm (n : ℕ) : Continuous (fun x => density t u x * wave n x) :=
    hc.mul (by unfold wave; fun_prop)
  have he (x : ℝ) : density t u x * (wave 0 x - wave 0 u)^2 =
      ((1/2 + wave 0 u ^ 2) * density t u x - 2 * wave 0 u * (density t u x * wave 0 x))
       + 1/2 * (density t u x * wave 1 x) := by rw [wave_double]; ring
  simp_rw [he]
  have ha : Continuous (fun x => (1/2 + wave 0 u ^ 2) * density t u x) := continuous_const.mul hc
  have hb : Continuous (fun x => 2 * wave 0 u * (density t u x * wave 0 x)) :=
    continuous_const.mul (hm 0)
  have hd : Continuous (fun x => 1/2 * (density t u x * wave 1 x)) := continuous_const.mul (hm 1)
  rw [intervalIntegral.integral_add ((ha.intervalIntegrable _ _).sub (hb.intervalIntegrable _ _))
    (hd.intervalIntegrable _ _), intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mass ht, wave_moment ht, wave_moment ht, mul_one]
  rfl

private theorem control (f : Test) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, ‖f (point x) - f (point u)‖ ≤
      ε + C * (wave 0 x - wave 0 u)^2 := by
  let K := Icc (0:ℝ) 1 ∩ {x | ε ≤ ‖f (point x) - f (point u)‖}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const
    (by fun_prop : Continuous (fun x => ‖f (point x) - f (point u)‖)))
  by_cases h : K.Nonempty
  · obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn h
      (show Continuous (fun x => (wave 0 x - wave 0 u)^2) by unfold wave; fun_prop).continuousOn
    have hpos : 0 < (wave 0 y - wave 0 u)^2 := by
      apply sq_pos_of_ne_zero
      intro he
      have hi (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : π*x ∈ Icc 0 π :=
        ⟨mul_nonneg pi_pos.le hx.1, mul_le_of_le_one_right pi_pos.le hx.2⟩
      have hw := sub_eq_zero.mp he
      simp [wave] at hw
      have hxy := mul_left_cancel₀ pi_ne_zero (strictAntiOn_cos.injOn (hi y hy.1) (hi u hu) hw)
      have hh : ε ≤ ‖f (point y) - f (point u)‖ := hy.2
      simp [hxy, hε.not_ge] at hh
    refine ⟨2 * ‖f‖ / (wave 0 y - wave 0 u)^2, fun x hx => ?_⟩
    by_cases hb : ε ≤ ‖f (point x) - f (point u)‖
    · have hle : (wave 0 y - wave 0 u)^2 ≤ (wave 0 x - wave 0 u)^2 := hmin ⟨hx,hb⟩
      apply le_add_of_nonneg_of_le hε.le
      calc
        _ ≤ ‖f (point x)‖ + ‖f (point u)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖f‖ := by rw [two_mul]; exact add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = _ := (div_mul_cancel₀ _ hpos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
    · exact le_add_of_le_of_nonneg (le_of_not_ge hb) (by positivity)
  · refine ⟨0, fun x hx => ?_⟩
    simp only [zero_mul, add_zero]
    exact le_of_not_ge fun hy => h ⟨x,hx,hy⟩

private theorem expectation_le {t : ℝ} (ht : 0 < t) (u : ℝ)
    {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hle : ∀ x ∈ Icc (0:ℝ) 1, ‖g x‖ ≤ h x) :
    ‖∫ x in (0:ℝ)..1, density t u x * g x‖ ≤ ∫ x in (0:ℝ)..1, density t u x * h x := by
  have hc : Continuous (density t u) :=
    (continuous_density ht).comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hc.mul hg).norm.intervalIntegrable _ _) ((hc.mul hh).intervalIntegrable _ _)
  intro x hx
  simp only [Pi.mul_apply]
  rw [norm_mul, Real.norm_eq_abs (density t u x), abs_of_nonneg (density_nonneg ht u x)]
  exact mul_le_mul_of_nonneg_left (hle x hx) (density_nonneg ht u x)

theorem evolution_bound (f : Test) (t : ℝ) (x : V 2) :
    ‖evolution point coord f t x‖ ≤ ‖f‖ := by
  by_cases ht : 0 < t
  · simp only [evolution, ht, ↓reduceIte]
    apply (expectation_le ht (coord x) (g := fun w => f (point w)) (h := fun _ => ‖f‖)
      (f.continuous.comp continuous_point) continuous_const (fun w _ => f.norm_coe_le_norm _)).trans
    rw [intervalIntegral.integral_mul_const, mass ht, one_mul]
  · simpa only [evolution, ht, ↓reduceIte] using f.norm_coe_le_norm x

set_option maxHeartbeats 800000 in
theorem initial_pointwise (f : Test) (x : V 2) (hx : x ∈ relativeBody 2 1) :
    Tendsto (fun t => evolution point coord f t x) (𝓝[≥] (0:ℝ)) (𝓝 (f x)) := by
  let u := coord x
  have hu : u ∈ Icc (0:ℝ) 1 := (mem_point u).mp (by simpa [u] using hx)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC⟩ := control f hu (half_pos hε)
  have hv : Continuous (fun t => ε/2 + C * variance t u) := by
    unfold variance weight
    fun_prop
  have hv0 : variance 0 u = 0 := by
    simp only [variance, weight, mul_zero, zero_div, neg_zero, zero_mul, exp_zero, wave_double]
    ring
  have he : ∀ᶠ t in 𝓝[≥] (0:ℝ), ε/2 + C * variance t u < ε :=
    (hv.continuousWithinAt : ContinuousWithinAt _ (Ici (0:ℝ)) 0).eventually
      (gt_mem_nhds (by rw [hv0]; linarith : ε/2 + C * variance 0 u < ε))
  filter_upwards [he, self_mem_nhdsWithin] with t ht ht'
  rcases (show 0 ≤ t from ht').eq_or_lt with rfl | hpos
  · simpa [evolution] using hε
  have hc : Continuous (density t u) :=
    (continuous_density hpos).comp (continuous_const.prodMk continuous_id)
  have hf : Continuous (fun w => f (point w)) := f.continuous.comp continuous_point
  have hg : Continuous (fun w => (wave 0 w - wave 0 u)^2) := by unfold wave; fun_prop
  have hb := expectation_le hpos u (g := fun w => f (point w) - f (point u))
    (h := fun w => ε/2 + C * (wave 0 w - wave 0 u)^2)
    (hf.sub continuous_const) (continuous_const.add (continuous_const.mul hg)) hC
  have hp : point u = x := point_coord x
  have ha (w : ℝ) : density t u w * (ε/2 + C * (wave 0 w - wave 0 u)^2) =
      density t u w * (ε/2) + C * (density t u w * (wave 0 w - wave 0 u)^2) := by ring
  simp only [hp, mul_sub, ha] at hb
  have h₁ : Continuous (fun w => density t u w * f (point w)) := hc.mul hf
  have h₂ (a : ℝ) : Continuous (fun w => density t u w * a) := hc.mul continuous_const
  have h₃ : Continuous (fun w => C * (density t u w * (wave 0 w - wave 0 u)^2)) :=
    continuous_const.mul (hc.mul hg)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
      ((h₂ (f x)).intervalIntegrable _ _),
    intervalIntegral.integral_add ((h₂ (ε/2)).intervalIntegrable _ _)
      (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, mass hpos, variance_eq hpos, one_mul, one_mul] at hb
  rw [dist_eq_norm]
  simpa only [evolution, hpos, ↓reduceIte, u] using hb.trans_lt ht

theorem initialTrace (f : Test) : InitialTrace f := by
  intro φ ψ hs
  have := relativeUniform_prob (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
  have ha : ∀ᵐ x ∂relativeUniform 2 1, x ∈ relativeBody 2 1 :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody 2 1).measurableSet) _
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖f‖ * ‖φ x‖)
  · exact Eventually.of_forall fun t =>
      (spatial f t).aestronglyMeasurable.mul hs.1.aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (evolution_bound f t x) (norm_nonneg _)
  · exact (hs.1.integrable (by norm_num)).norm.const_mul _
  · filter_upwards [ha] with x hx
    simpa [evolution] using (initial_pointwise f x hx).mul_const (φ x)

theorem weak (f : Test) :
    WeakNeumann 1 f (evolution point coord f) where
  initial := by intro x _; simp [evolution]
  spatial t _ := (spatial f t).continuousOn
  gradient := by
    refine ⟨spatialGradient f, fun _ ht => sobolev f ht, fun φ ψ hφ => ?_⟩
    have hzero := initialTrace f φ ψ hφ
    have hd := fun (t : ℝ) (ht : 0 < t) => weak_time f hφ ht
    refine ⟨fun t ht => ?_, hd⟩
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | hpos
    · exact hzero
    · exact (hd t hpos).continuousAt.continuousWithinAt

theorem action {P : HeatKernel 2} (hP : NeumannSpec 2 1 P)
    (hu : NeumannUnique 2 1) (f : Test)
    {t : ℝ} (ht : 0 < t) {x : V 2} (hx : x ∈ relativeBody 2 1) :
    (∫ y, f y ∂P t.toNNReal x) =
      ∫ y, density t (coord x) (coord y) * f y ∂relativeUniform 2 1 := by
  have hc : Continuous (fun y => density t (coord x) (coord y)) :=
    continuous_row ht x
  have hm : Continuous (fun y => density t (coord x) (coord y) * f y) := hc.mul f.continuous
  rw [integral_point hm]
  simp only [coord_point]
  simpa only [evolution, ht, ↓reduceIte] using
    hu f _ _ (hP.weak f) (weak f) t ht.le hx



open scoped NNReal

theorem cosineDensity {P : HeatKernel 2} (hP : NeumannSpec 2 1 P)
    (hu : NeumannUnique 2 1) {t : ℝ≥0} (ht : 0 < t) {x : V 2} (hx : x ∈ relativeBody 2 1) :
    P t x = (relativeUniform 2 1).withDensity
      (fun y => ENNReal.ofReal (density t (coord x) (coord y))) := by
  have := hP.markov t
  have := relativeUniform_prob (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
  have ht' : 0 < (t : ℝ) := ht
  let ρ := fun y => density t (coord x) (coord y)
  have hc : Continuous ρ := continuous_row ht' x
  have hn (y) : 0 ≤ ρ y := density_nonneg ht' _ _
  have : IsFiniteMeasure ((relativeUniform 2 1).withDensity (fun y => ENNReal.ofReal (ρ y))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
      (Eventually.of_forall hn)).mpr ((memLp_continuous hc).integrable (by norm_num)))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, Real.toNNReal_coe, ρ]
    using action hP hu f ht' hx

theorem heatTV_eq {P : HeatKernel 2} (hP : NeumannSpec 2 1 P)
    (hu : NeumannUnique 2 1) {t : ℝ≥0} (ht : 0 < t) {x : V 2} (hx : x ∈ relativeBody 2 1) :
    heatTV P 1 t x = tv t (coord x) := by
  have := hP.markov t
  have := relativeUniform_prob (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
  have ht' : 0 < (t : ℝ) := ht
  have he := cosineDensity hP hu ht hx
  have hac : P t x ≪ relativeUniform 2 1 := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hc := continuous_row ht' x
  rw [heatTV, tv_density hac, he]
  have hr := Measure.rnDeriv_withDensity (relativeUniform 2 1) hc.measurable.ennreal_ofReal
  have hi : Continuous (fun y => |density t (coord x) (coord y) - 1|) :=
    (hc.sub continuous_const).abs
  have h := integral_point hi
  simp only [coord_point] at h
  unfold tv
  rw [← h]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hr] with y hy
  rw [hy, ENNReal.toReal_ofReal (density_nonneg ht' _ _), abs_sub_comm]

theorem heatTV_endpointMax {P : HeatKernel 2} (hP : NeumannSpec 2 1 P)
    (hu : NeumannUnique 2 1) {t : ℝ≥0} (ht : 0 < t) {x : V 2} (hx : x ∈ relativeBody 2 1) :
    heatTV P 1 t x ≤ heatTV P 1 t (point 0) ∧
    heatTV P 1 t (point 0) = heatTV P 1 t (point 1) := by
  rw [heatTV_eq hP hu ht hx, heatTV_eq hP hu ht ((mem_point 0).mpr (by simp)),
    heatTV_eq hP hu ht ((mem_point 1).mpr (by simp)), coord_point, coord_point]
  exact endpointMax ht (coord x)

end BirkhoffMix.SegmentHeat
