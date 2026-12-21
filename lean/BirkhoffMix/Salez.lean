module
public import BirkhoffMix.Harnack
import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.Deriv.Slope
import all BirkhoffMix.Threshold
import all BirkhoffMix.Distance
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import BirkhoffMix.Neumann
import Mathlib.Analysis.Calculus.MeanValue
public import BirkhoffMix.Threshold
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal InnerProductSpace
namespace BirkhoffMix

/-- E is entropy times a, J is Fisher information times a, B = CP/a³.
Only interior times are tested, even when r = 0. -/
theorem salez_interval {E J : ℝ → ℝ} {B r v : ℝ} (hb : 0 < B) (hr : 0 ≤ r)
    (h : ∀ t ∈ Ioo r v, 0 ≤ E t ∧ HasDerivAt E (-J t) t ∧
      4 ≤ B * J t ∧ (1 < E t → (E t - 1)^2 ≤ 2*t*J t)) :
    v - r ≤ 3*B + 3*Real.sqrt (B*r) := by
  by_contra! bad
  let w := 3*B + 3*Real.sqrt (B*r)
  have hw : 0 < w := by unfold w; positivity
  let l := r + w/10
  let m := r + w/2
  let u := r + w
  have hl : r < l := by unfold l; linarith
  have hm : l < m := by unfold l m; linarith
  have hu : m < u := by unfold m u; linarith
  have hv : u < v := by unfold u w; linarith
  have drop (x y : ℝ) (hx : r < x) (hy : y < v) (xy : x < y) :
      4*(y-x) ≤ B*(E x-E y) := by
    have sub : Icc x y ⊆ Ioo r v := Icc_subset_Ioo hx hy
    obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope E (fun t => -J t) xy
      (fun t ht => (h t (sub ht)).2.1.continuousAt.continuousWithinAt)
      (fun t ht => (h t (sub (Ioo_subset_Icc_self ht))).2.1)
    have e := (eq_div_iff (sub_pos.mpr xy).ne').mp eq
    have j := (h c (sub (Ioo_subset_Icc_self hc))).2.2.1
    nlinarith only [mul_le_mul_of_nonneg_right j (sub_nonneg.mpr xy.le),
      congrArg (fun z : ℝ => B*z) e]
  have low : 2*w ≤ B*E m := by
    have d := drop m u (hl.trans hm) hv hu
    have p := mul_nonneg hb.le (h u ⟨hl.trans (hm.trans hu),hv⟩).1
    unfold u m at *
    linarith
  have big : 1 < E m := by
    apply lt_of_mul_lt_mul_left _ hb.le
    unfold w at low
    linarith [Real.sqrt_nonneg (B*r)]
  have pos (t : ℝ) (ht : t ∈ Icc l m) : 0 < E t - 1 := by
    rcases ht.2.eq_or_lt with e|e
    · rw [e]; linarith
    have d := drop t m (hl.trans_le ht.1) (hu.trans hv) e
    have := pos_of_mul_pos_right (show 0 < B*(E t-E m) by linarith) hb.le
    linarith
  have sub : Icc l m ⊆ Ioo r v := Icc_subset_Ioo hl (hu.trans hv)
  have der (t : ℝ) (ht : t ∈ Icc l m) :
      HasDerivAt (fun s => (E s - 1)⁻¹) (J t / (E t - 1)^2) t := by
    simpa using! (((h t (sub ht)).2.1.sub_const 1).inv (pos t ht).ne')
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope (fun s => (E s - 1)⁻¹)
    (fun t => J t / (E t - 1)^2) hm
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Ioo_subset_Icc_self ht))
  have cc := Ioo_subset_Icc_self hc
  have j := (h c (sub cc)).2.2.2 (by linarith [pos c cc])
  have rat : 1 ≤ 2*c*(J c / (E c - 1)^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos (pos c cc) 2), one_mul]
    exact j
  rw [eq, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hm), one_mul] at rat
  have cp := hr.trans_lt (sub cc).1
  have upper : (m-l)*(E m-1) < 2*u := by
    apply (lt_div_iff₀ (pos m (right_mem_Icc.mpr hm.le))).mp
    rw [div_eq_mul_inv]
    nlinarith only [rat, mul_pos cp (inv_pos.mpr (pos l (left_mem_Icc.mpr hm.le))),
      mul_pos (sub_pos.mpr (hc.2.trans hu)) (inv_pos.mpr (sub_pos.mpr big))]
  have poly : w^2 < 3*B*w + 2.5*B*r := by
    unfold m l u at upper
    unfold m at low
    nlinarith only [mul_lt_mul_of_pos_left upper hb,
      mul_le_mul_of_nonneg_left low hw.le]
  unfold w at poly
  nlinarith [Real.sq_sqrt (mul_nonneg hb.le hr), mul_nonneg hb.le hr,
    mul_nonneg hb.le (Real.sqrt_nonneg (B*r))]

variable {k : ℕ}

def salezTV (P : HeatKernel k) (b : ℝ) (x : V k) (t : ℝ) :=
  heatTV P b t.toNNReal x

def PointWindowBound (P : HeatKernel k) (b C : ℝ) : Prop :=
  ∀ x ∈ relativeBody k b, ∀ a ∈ Ioo (0 : ℝ) (1/2),
    let d := salezTV P b x
    hit d a - hit d (1-a) ≤ 3*C/a^3 + 3*Real.sqrt (C*hit d (1-a)/a^3)

def salezApply (P : HeatKernel k) (s : ℝ≥0) (g : V k → ℝ) (x : V k) :=
  ∫ y, g y ∂P s x

def salezGamma (L : (V k → ℝ) → V k → ℝ) (g : V k → ℝ) (x : V k) :=
  (L (g^2) x - 2*g x*L g x)/2

/-- Domain and curvature tests for a single positive-time log density.
The original function and the orbit at zero are both tested. -/
structure SalezLog (P : HeatKernel k) (b : ℝ) (D : Set (V k → ℝ))
    (L : (V k → ℝ) → V k → ℝ) (g : V k → ℝ) : Prop where
  domain : g ∈ D ∧ g^2 ∈ D
  orbit : ∀ s : ℝ≥0, salezApply P s g ∈ D ∧ (salezApply P s g)^2 ∈ D
  curvature : ∀ s : ℝ≥0, ∀ᵐ y ∂relativeUniform k b,
    salezGamma L (salezApply P s g) y ≤ salezApply P s (salezGamma L g) y

/-- Analytic inputs for a fixed start. H, I and V are entropy, information
and varentropy. The interpolation runs from the squared mean to the second
moment, with speed bounded by twice the terminal information. -/
structure SalezEstimates (d H I V : ℝ → ℝ) (C : ℝ) : Prop where
  entropy : ∀ t > 0, 0 ≤ H t ∧ HasDerivAt H (-I t) t
  interpolation : ∀ t > 0, ∃ F F' : ℝ → ℝ, ContinuousOn F (Icc 0 t) ∧
    V t = F t - F 0 ∧ ∀ s ∈ Ioo 0 t, HasDerivAt F (F' s) s ∧ F' s ≤ 2*I t
  gap : ∀ t > 0, 4*(d t)^2 ≤ C*I t
  overlap : ∀ t > 0, ∀ a ∈ Ioo (0 : ℝ) (1/2), d t ≤ 1-a →
    1 < a*H t → (a*H t-1)^2 ≤ a*V t

theorem SalezEstimates.window {d H I V : ℝ → ℝ} {C a : ℝ}
    (h : SalezEstimates d H I V C) (hC : 0 < C) (ha : a ∈ Ioo (0 : ℝ) (1/2))
    (hm : AntitoneOn d (Ici 0)) (hne : (hitSet d (1-a)).Nonempty) :
    hit d a - hit d (1-a) ≤ 3*C/a^3 + 3*Real.sqrt (C*hit d (1-a)/a^3) := by
  have ap := ha.1
  rw [mul_div_assoc, show C*hit d (1-a)/a^3 = C/a^3*hit d (1-a) by ring]
  refine salez_interval (E := fun t => a*H t) (J := fun t => a*I t)
    (B := C/a^3) (by positivity) (hit_nonneg hne) ?_
  intro t ht
  have tp := (hit_nonneg hne).trans_lt ht.1
  have dt : a < d t := lt_of_not_ge fun e => ht.2.not_ge (hit_le tp.le e)
  refine ⟨mul_nonneg ap.le (h.entropy t tp).1, ?_, ?_, ?_⟩
  · simpa using (h.entropy t tp).2.const_mul a
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a^3)]
    nlinarith only [mul_le_mul_of_nonneg_left (h.gap t tp) ap.le,
      mul_pos ap (sub_pos.mpr (pow_lt_pow_left₀ dt ap.le (by decide : (2:ℕ) ≠ 0)))]
  · intro e
    obtain ⟨F,G,cont,val,der⟩ := h.interpolation t tp
    obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope F G tp cont fun s hs => (der s hs).1
    rw [sub_zero, ← val] at eq
    have bound := (div_le_iff₀ tp).mp (eq ▸ (der s hs).2 : V t / t ≤ 2*I t)
    exact (h.overlap t tp a ha (le_of_hit_lt hm hne ht.1) e).trans
      ((mul_le_mul_of_nonneg_left bound ap.le).trans_eq (by ring))

def salezEntropy (P : HeatKernel k) (x : V k) (g : ℝ → V k → ℝ) (t : ℝ) :=
  salezApply P t.toNNReal (g t) x

def salezInfo (P : HeatKernel k) (x : V k) (g : ℝ → V k → ℝ)
    (L : (V k → ℝ) → V k → ℝ) (t : ℝ) :=
  salezApply P t.toNNReal (salezGamma L (g t)) x

def salezVariance (P : HeatKernel k) (x : V k) (g : ℝ → V k → ℝ) (t : ℝ) :=
  salezApply P t.toNNReal ((g t)^2) x - (salezEntropy P x g t)^2

open ProbabilityTheory

/-- The heat interpolation with the terminal observable held fixed. -/
def salezPath (P : HeatKernel k) (x : V k) (f : V k → ℝ) (t s : ℝ) :=
  salezApply P s.toNNReal ((salezApply P (t-s).toNNReal f)^2) x

/-- A common submeasure controls the lower tail of the log likelihood. -/
theorem salez_overlap {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ}
    (meas : Measurable f) (hf : Integrable f μ) (hf2 : Integrable (f^2) μ)
    (density : μ = ν.withDensity (fun y => ENNReal.ofReal (Real.exp (f y))))
    {a : ℝ} (ha : 0 < a) (hd : tv μ ν ≤ 1-a) (he : 1 < a*(∫ y, f y ∂μ)) :
    (a*(∫ y, f y ∂μ)-1)^2 ≤ a*((∫ y, (f^2) y ∂μ) - (∫ y, f y ∂μ)^2) := by
  let H := ∫ y, f y ∂μ
  let A := a*H-1
  have hp : 0 < A := sub_pos.mpr he
  obtain ⟨ρ,hμ,hν,mass⟩ := exists_common μ ν
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ hμ
  have norm : (∫ y, Real.exp (f y) ∂ν) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le)
      (by exact (meas.exp.aestronglyMeasurable : AEStronglyMeasurable _ ν))]
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← density]
    simp
  have ei : Integrable (fun y => Real.exp (f y)) ν := by
    by_contra hn
    rw [integral_undef hn] at norm
    norm_num at norm
  have fr := hf.mono_measure hμ
  have small : (∫ y, f y ∂ρ) ≤ 1 := by
    refine (integral_mono fr (ei.mono_measure hν) (fun y => ?_)).trans
      ((integral_mono_measure hν (ae_of_all _ fun y => (Real.exp_pos _).le) ei).trans_eq norm)
    linarith [Real.add_one_le_exp (f y)]
  let B := 2*a*A*H-A^2
  have bp : 0 ≤ B := by unfold B A; nlinarith [sq_nonneg (a*H-1)]
  have sq : Integrable (fun y => (f y-H)^2) μ := by
    convert (hf2.sub (hf.const_mul (2*H))).add (integrable_const (μ := μ) (H^2)) using 1
    ext y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  have val : (∫ y, (f y-H)^2 ∂μ) = (∫ y, (f^2) y ∂μ) - H^2 := by
    simp_rw [show ∀ y, (f y-H)^2 = (f^2) y - 2*H*f y + H^2 by
      intro y; rw [Pi.pow_apply]; ring]
    have sub : Integrable (fun y => (f^2) y - 2*H*f y) μ := hf2.sub (hf.const_mul _)
    rw [integral_add sub (integrable_const _),
      integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    unfold H
    ring
  have bound : (∫ y, B - 2*a*A*f y ∂ρ) ≤ ∫ y, a^2*(f y-H)^2 ∂μ := by
    refine (integral_mono ((integrable_const B).sub (fr.const_mul _))
      ((sq.const_mul (a^2)).mono_measure hμ) (fun y => ?_)).trans
      (integral_mono_measure hμ (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq.const_mul _))
    unfold B
    simp only [Pi.sub_apply]
    nlinarith only [sq_nonneg (a*(f y-H)+A)]
  rw [integral_sub (integrable_const _) (fr.const_mul _), integral_const,
    smul_eq_mul, integral_const_mul, integral_const_mul, val, mass] at bound
  apply le_of_mul_le_mul_left _ ha
  change a*A^2 ≤ a*(a*((∫ y, (f^2) y ∂μ)-H^2))
  have lower := mul_le_mul_of_nonneg_right (show a ≤ 1-tv μ ν by linarith) bp
  have upper := mul_le_mul_of_nonneg_left small (show 0 ≤ 2*a*A by positivity)
  have id : a*B-2*a*A = a*A^2 := by unfold B A; ring
  linarith only [bound,lower,upper,id]

/-- The Hellinger affinity bounds TV with the paper's normalization. -/
theorem salez_affinity {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ}
    (meas : Measurable f)
    (density : μ = ν.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) :
    (tv μ ν)^2 ≤ 1 - (∫ y, Real.exp (f y / 2) ∂ν)^2 := by
  let p := fun y => Real.exp (f y)
  let u := fun y => Real.exp (f y / 2)
  let m := ∫ y, u y ∂ν
  let d := tv μ ν
  have hm : 0 ≤ m := integral_nonneg fun _ => (Real.exp_pos _).le
  have sq (y) : p y = u y ^ 2 := by
    unfold p u
    rw [sq, ← Real.exp_add, add_halves]
  have norm : (∫ y, p y ∂ν) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le)
      meas.exp.aestronglyMeasurable, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← density]
    simp
  have pi' : Integrable p ν := by
    by_contra hn
    rw [integral_undef hn] at norm
    norm_num at norm
  have ui : Integrable u ν := by
    refine ((integrable_const (1:ℝ)).add pi').mono'
      (meas.div_const 2).exp.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    change ‖u y‖ ≤ 1 + p y
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, sq]
    nlinarith [sq_nonneg (u y-1)]
  have dist : (∫ y, |1-p y| ∂ν) = 2*d := by
    have ac : μ ≪ ν := density ▸ withDensity_absolutelyContinuous _ _
    unfold d
    rw [tv_density ac, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply integral_congr_ae
    rw [density]
    filter_upwards [Measure.rnDeriv_withDensity ν meas.exp.ennreal_ofReal] with y hy
    rw [hy, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  let A := (1+m)^2 + d^2
  let B := 2*(d^2-(1+m)^2)
  have bound : (∫ y, 2*d*(1+m)*|1-p y| ∂ν) ≤
      ∫ y, A*(1+p y) + B*u y ∂ν := by
    refine integral_mono (((integrable_const (1:ℝ)).sub pi').abs.const_mul _)
      ((((integrable_const (1:ℝ)).add pi').const_mul A).add (ui.const_mul B)) (fun y => ?_)
    change 2*d*(1+m)*|1-p y| ≤ A*(1+p y)+B*u y
    rw [sq]
    unfold A B
    rcases le_total 0 (1-u y^2) with he|he
    · rw [abs_of_nonneg he]
      nlinarith only [sq_nonneg ((1+m)*(1-u y)-d*(1+u y))]
    · rw [abs_of_nonpos he]
      nlinarith only [sq_nonneg ((1+m)*(1-u y)+d*(1+u y))]
  have add : Integrable (fun y => 1+p y) ν := (integrable_const _).add pi'
  rw [integral_const_mul, dist, integral_add (add.const_mul _) (ui.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (integrable_const _) pi',
    integral_const, probReal_univ, one_smul, norm] at bound
  change 2*d*(1+m)*(2*d) ≤ A*(1+1)+B*m at bound
  unfold A B at bound
  change d^2 ≤ 1-m^2
  apply le_of_mul_le_mul_left _ (show 0 < 1+m by linarith)
  linarith only [bound]

theorem salez_entropy_nonneg {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ}
    (meas : Measurable f) (fi : Integrable f μ)
    (density : μ = ν.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) :
    0 ≤ ∫ y, f y ∂μ := by
  have norm : (∫ y, Real.exp (-f y) ∂μ) = 1 := by
    rw [density, integral_withDensity_eq_integral_toReal_smul meas.exp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, integral_const, probReal_univ, one_mul]
  have ni : Integrable (fun y => Real.exp (-f y)) μ := by
    by_contra hn
    rw [integral_undef hn] at norm
    norm_num at norm
  have le : (∫ y, 1 - f y ∂μ) ≤ ∫ y, Real.exp (-f y) ∂μ := by
    apply integral_mono ((integrable_const _).sub fi) ni
    intro y
    change 1 - f y ≤ Real.exp (-f y)
    linarith [Real.add_one_le_exp (-f y)]
  rw [integral_sub (integrable_const _) fi, integral_const, probReal_univ, one_smul, norm] at le
  linarith

/-- Positive-time dissipation excludes an empty threshold set. -/
theorem SalezEstimates.reaches {d H I V : ℝ → ℝ} {C a : ℝ}
    (h : SalezEstimates d H I V C) (hC : 0 < C) (ha : 0 < a) :
    (hitSet d a).Nonempty := by
  by_contra hn
  have h1 := (h.entropy 1 one_pos).1
  let T := 1 + (C*H 1 + 1)/(4*a^2)
  have lt : 1 < T := by unfold T; exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope H (fun t => -I t) lt
    (fun t ht => (h.entropy t (one_pos.trans_le ht.1)).2.continuousAt.continuousWithinAt)
    (fun t ht => (h.entropy t (one_pos.trans ht.1)).2)
  have sp := one_pos.trans hs.1
  have ds : a < d s := lt_of_not_ge fun e => hn ⟨s, sp.le, e⟩
  have lower : 4*a^2 ≤ C*I s := by nlinarith [h.gap s sp]
  have e := (eq_div_iff (sub_pos.mpr lt).ne').mp eq
  have val : (T-1)*(4*a^2) = C*H 1+1 := by
    unfold T
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  nlinarith only [val, mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr lt.le),
    congrArg (fun z : ℝ => C*z) e,
    mul_nonneg hC.le (h.entropy T (one_pos.trans lt)).1]

theorem NeumannSpec.salez_antitone {P : HeatKernel k} {b : ℝ}
    (spec : NeumannSpec k b P) [IsProbabilityMeasure (relativeUniform k b)]
    (stationary : ∀ s, P s ∘ₘ relativeUniform k b = relativeUniform k b)
    {x : V k} (hx : x ∈ relativeBody k b) : AntitoneOn (salezTV P b x) (Ici 0) := by
  intro t ht u _ htu
  let s := (u-t).toNNReal
  have := spec.markov s
  have := spec.markov t.toNNReal
  have con := contractive (P s) (P t.toNNReal x) (relativeUniform k b)
  rw [stationary] at con
  have eq : P u.toNNReal x = P s ∘ₘ P t.toNNReal x := by
    have add : t.toNNReal + s = u.toNNReal := by
      rw [← Real.toNNReal_add ht (sub_nonneg.mpr htu), add_sub_cancel]
    rw [← add, spec.semigroup _ _ x hx, Kernel.comp_apply]
  unfold salezTV heatTV
  rw [eq]
  exact con

/-- Spatial chain rule and regularity of heat orbits. Bounded continuous
extensions are compared on the body, with derivatives only at positive lags. -/
structure SalezCore (P : HeatKernel k) (b : ℝ) (D : Set (V k → ℝ))
    (L : (V k → ℝ) → V k → ℝ) : Prop where
  exponential : ∀ f ∈ D, f^2 ∈ D → ∀ c : ℝ,
    (fun y => Real.exp (c*f y)) ∈ D ∧
    ∀ᵐ y ∂relativeUniform k b, L (fun z => Real.exp (c*f z)) y =
      Real.exp (c*f y) * (c*L f y + c^2*salezGamma L f y)
  orbit : ∀ f ∈ D, ∃ U : ℝ → BoundedContinuousFunction (V k) ℝ,
    Continuous U ∧ (∀ r : ℝ, EqOn (U r) (salezApply P r.toNNReal f) (relativeBody k b)) ∧
    ∀ r > 0, ∃ v : BoundedContinuousFunction (V k) ℝ, HasDerivAt U v r ∧
      v =ᵐ[relativeUniform k b] L (salezApply P r.toNNReal f)

structure SalezGenerator (P : HeatKernel k) (b : ℝ) (D : Set (V k → ℝ))
    (L : (V k → ℝ) → V k → ℝ) : Prop extends SalezCore P b D L where
  evolve : ∀ x ∈ relativeBody k b, ∀ f ∈ D, ∀ t > (0 : ℝ),
    HasDerivAt (fun s : ℝ => salezApply P s.toNNReal f x) (salezApply P t.toNNReal (L f) x) t
  integrable : ∀ x ∈ relativeBody k b, ∀ f ∈ D, ∀ s : ℝ≥0, 0 < s →
    Integrable (L f) (P s x)

/-- The right derivative at zero is only tested against bounded continuous
functions in volume. It does not require any pointwise trace of Lf. -/
structure SalezWeakGenerator (P : HeatKernel k) (b : ℝ) (D : Set (V k → ℝ))
    (L : (V k → ℝ) → V k → ℝ) : Prop extends SalezCore P b D L where
  volume : ∀ f ∈ D, Integrable (L f) (relativeUniform k b)
  weak : ∀ f ∈ D, ∀ p : BoundedContinuousFunction (V k) ℝ,
    HasDerivWithinAt (fun r : ℝ => ∫ y, p y * salezApply P r.toNNReal f y ∂relativeUniform k b)
      (∫ y, p y * L f y ∂relativeUniform k b) (Ici 0) 0

/-- No uniform bound in time is required. -/
def SalezBoundedDensity (P : HeatKernel k) (b : ℝ) : Prop :=
  ∀ x ∈ relativeBody k b, ∀ s : ℝ≥0, 0 < s →
    ∃ p : BoundedContinuousFunction (V k) ℝ, (∀ y, 0 ≤ p y) ∧
      P s x = (relativeUniform k b).withDensity (fun y => ENNReal.ofReal (p y))

/-- A single Poincaré inequality on the test domain, independent of the
starting point, time and density. -/
def SalezPoincare (b C : ℝ) (D : Set (V k → ℝ))
    (L : (V k → ℝ) → V k → ℝ) : Prop :=
  ∀ f ∈ D, f^2 ∈ D →
    (∫ y, f y ^ 2 ∂relativeUniform k b) - (∫ y, f y ∂relativeUniform k b)^2 ≤
      C * ∫ y, salezGamma L f y ∂relativeUniform k b

variable {b C : ℝ} {D : Set (V k → ℝ)} {L : (V k → ℝ) → V k → ℝ}
  {P : HeatKernel k} {f : V k → ℝ} {μ : Measure (V k)}

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
/-- The smooth inequality used in ticket 12 extends to the closed
Sobolev graph without changing its constant. -/
theorem HeatSobolev.salezPoincare [IsProbabilityMeasure (relativeUniform k b)]
    {g : V k → V k} (h : HeatSobolev b f g)
    (pi : ∀ u v, SmoothGradient u v →
      (∫ x, (u x - ∫ y, u y ∂relativeUniform k b)^2 ∂relativeUniform k b) ≤
        C * ∫ x, ‖v x‖^2 ∂relativeUniform k b) :
    (∫ x, f x ^ 2 ∂relativeUniform k b) - (∫ x, f x ∂relativeUniform k b)^2 ≤
      C * ∫ x, ‖g x‖^2 ∂relativeUniform k b := by
  let ν := relativeUniform k b
  have support : ∀ᵐ x ∂ν, x ∈ relativeBody k b :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
  have bounded {E : Type} [NormedAddCommGroup E] {q : V k → E} (hc : Continuous q) :
      MemLp q 2 ν := by
    obtain ⟨a,ha⟩ := (compact_relativeBody k b).exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable a (support.mono ha)
  obtain ⟨hf,hg,fs,gs,smooth,lf,lg⟩ := h
  have fm (n : ℕ) : MemLp (fs n) 2 ν := bounded (q := fs n)
    (continuous_iff_continuousAt.mpr fun x => ((smooth n).2 x).continuousAt)
  have gm (n : ℕ) : MemLp (gs n) 2 ν := bounded (smooth n).1
  have tf : Tendsto (fun n => (fm n).toLp (fs n)) atTop (𝓝 (hf.toLp f)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [Lp.edist_toLp_toLp] using lf
  have tg : Tendsto (fun n => (gm n).toLp (gs n)) atTop (𝓝 (hg.toLp g)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [Lp.edist_toLp_toLp] using lg
  have moment {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {q : V k → E} (hq : MemLp q 2 ν) :
      ‖hq.toLp q‖^2 = ∫ y, ‖q y‖^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp] with y hy
    rw [hy, real_inner_self_eq_norm_sq]
  have second {q : V k → ℝ} (hq : MemLp q 2 ν) :
      ‖hq.toLp q‖^2 = ∫ y, q y^2 ∂ν := by
    simpa only [Real.norm_eq_abs, sq_abs] using moment hq
  let one : Lp ℝ 2 ν := (memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp _
  have avg {q : V k → ℝ} (hq : MemLp q 2 ν) :
      ⟪hq.toLp q, one⟫_ℝ = ∫ y, q y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ho : one =ᵐ[ν] fun _ => (1 : ℝ) :=
      (memLp_const (μ := ν) (p := 2) (1 : ℝ)).coeFn_toLp
    filter_upwards [ho,hq.coeFn_toLp] with y hy he
    simp [hy,he]
  change (∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν)^2 ≤ C * ∫ x, ‖g x‖^2 ∂ν
  rw [← second hf, ← avg hf, ← moment hg]
  refine le_of_tendsto_of_tendsto' ((tf.norm.pow 2).sub
    ((tf.inner tendsto_const_nhds).pow 2)) ((tg.norm.pow 2).const_mul C) (fun n => ?_)
  rw [second (fm n), avg (fm n), moment (gm n)]
  refine le_trans (le_of_eq ?_) (pi _ _ (smooth n))
  let m := ∫ y, fs n y ∂ν
  have fi := (fm n).integrable (by norm_num)
  have sub : Integrable (fun y => fs n y ^ 2 - 2*m*fs n y) ν :=
    (fm n).integrable_sq.sub (fi.const_mul _)
  change (∫ y, fs n y ^ 2 ∂ν) - m^2 = ∫ y, (fs n y - m)^2 ∂ν
  simp_rw [show ∀ y, (fs n y-m)^2 = fs n y ^ 2 - 2*m*fs n y + m^2 by intro y; ring]
  rw [integral_add sub (integrable_const _), integral_sub (fm n).integrable_sq (fi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  unfold m
  ring

theorem SalezCore.boundedDensity (core : SalezCore P b D L) (spec : NeumannSpec k b P)
    (data : ∀ x ∈ relativeBody k b, ∀ s : ℝ≥0, 0 < s → ∃ g ∈ D,
      P s x = (relativeUniform k b).withDensity (fun y => ENNReal.ofReal (Real.exp (g y)))) :
    SalezBoundedDensity P b := by
  intro x hx s hs
  obtain ⟨g,hg,eq⟩ := data x hx s hs
  obtain ⟨U,_,rep,_⟩ := core.orbit g hg
  let p : BoundedContinuousFunction (V k) ℝ := ⟨⟨fun y => Real.exp (U 0 y),
    Real.continuous_exp.comp (U 0).continuous⟩, 2*Real.exp ‖U 0‖, by
      intro y z
      have bd (w : V k) : ‖Real.exp (U 0 w)‖ ≤ Real.exp ‖U 0‖ := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((U 0).norm_coe_le_norm w))
      exact (dist_le_norm_add_norm _ _).trans (by
        change ‖Real.exp (U 0 y)‖ + ‖Real.exp (U 0 z)‖ ≤ _
        linarith [bd y, bd z])⟩
  refine ⟨p,fun y => (Real.exp_pos _).le,eq.trans (withDensity_congr_ae ?_)⟩
  have support : ∀ᵐ y ∂relativeUniform k b, y ∈ relativeBody k b :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
  filter_upwards [support] with y hy
  change ENNReal.ofReal (Real.exp (g y)) = ENNReal.ofReal (Real.exp (U 0 y))
  rw [rep 0 hy, salezApply, Real.toNNReal_zero, spec.zero y hy, integral_dirac]

theorem SalezBoundedDensity.integrable (hd : SalezBoundedDensity P b)
    {x : V k} (hx : x ∈ relativeBody k b) {s : ℝ≥0} (hs : 0 < s)
    (hi : Integrable f (relativeUniform k b)) : Integrable f (P s x) := by
  obtain ⟨p,hp,eq⟩ := hd x hx s hs
  rw [eq, integrable_withDensity_iff_integrable_smul' p.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  exact hi.bdd_mul p.continuous.aestronglyMeasurable (ae_of_all _ p.norm_coe_le_norm)

/-- Apply the weak derivative to the density at time t. The semigroup law
identifies this with the right derivative at t, which determines the
two-sided derivative furnished by the positive-time orbit. -/
theorem SalezWeakGenerator.evolve (gen : SalezWeakGenerator P b D L)
    (spec : NeumannSpec k b P) (hd : SalezBoundedDensity P b)
    {x : V k} (hx : x ∈ relativeBody k b) (hf : f ∈ D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ => salezApply P r.toNNReal f x)
      (salezApply P t.toNNReal (L f) x) t := by
  obtain ⟨p,hp,eq⟩ := hd x hx t.toNNReal (Real.toNNReal_pos.mpr ht)
  obtain ⟨U,_,rep,der⟩ := gen.orbit f hf
  obtain ⟨v,dv,_⟩ := der t ht
  let E : BoundedContinuousFunction (V k) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  have eval : HasDerivAt (fun r => U r x) (v x) t := by
    change HasDerivAt (E ∘ U) (E v) t
    exact E.hasFDerivAt.comp_hasDerivAt t dv
  simp_rw [fun r => rep r hx] at eval
  have weighted (q : V k → ℝ) : salezApply P t.toNNReal q x =
      ∫ y, p y * q y ∂relativeUniform k b := by
    rw [salezApply, eq, integral_withDensity_eq_integral_toReal_smul
      p.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  have right : HasDerivWithinAt (fun r : ℝ => salezApply P (t+r).toNNReal f x)
      (salezApply P t.toNNReal (L f) x) (Ici 0) 0 := by
    rw [weighted (L f)]
    apply (gen.weak f hf p).congr_of_mem _ self_mem_Ici
    intro r hr
    rw [← weighted (salezApply P r.toNNReal f)]
    have := spec.markov t.toNNReal
    have := spec.markov r.toNNReal
    have hi : Integrable f (P (t+r).toNNReal x) := by
      have := spec.markov (t+r).toNNReal
      apply ((U 0).integrable _).congr
      filter_upwards [show ∀ᵐ y ∂P (t+r).toNNReal x, y ∈ relativeBody k b from
        spec.supported _ _ hx] with y hy
      rw [rep 0 hy, salezApply, Real.toNNReal_zero, spec.zero y hy, integral_dirac]
    unfold salezApply
    rw [Real.toNNReal_add ht.le hr, spec.semigroup _ _ x hx] at hi ⊢
    exact Kernel.integral_comp hi
  have shift : HasDerivAt (fun r : ℝ => salezApply P (t+r).toNNReal f x) (v x) 0 := by
    have h : HasDerivAt (fun r : ℝ => salezApply P r.toNNReal f x) (v x) (t+0) := by
      simpa using eval
    simpa [Function.comp_def] using h.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
  exact eval.congr_deriv ((uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _
    shift.hasDerivWithinAt right)

theorem SalezWeakGenerator.toGenerator (gen : SalezWeakGenerator P b D L)
    (spec : NeumannSpec k b P) (hd : SalezBoundedDensity P b) : SalezGenerator P b D L where
  toSalezCore := gen.toSalezCore
  evolve := fun _ hx _ hf _ ht => gen.evolve spec hd hx hf ht
  integrable := fun _ hx f hf _ hs => hd.integrable hx hs (gen.volume f hf)

/-- The integral is continuous when both time and the uniformly convergent
test function vary. The operator norm bound is one, including at time zero. -/
theorem salez_vary {x : V k} {s : ℝ} {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} {F : ι → BoundedContinuousFunction (V k) ℝ}
    {u : BoundedContinuousFunction (V k) ℝ}
    (spec : NeumannSpec k b P)
    (cu : Continuous (fun r : ℝ => salezApply P r.toNNReal u x))
    (hr : Tendsto r l (𝓝 s)) (hf : Tendsto F l (𝓝 u)) :
    Tendsto (fun i => salezApply P (r i).toNNReal (F i) x) l
      (𝓝 (salezApply P s.toNNReal u x)) := by
  have fixed := (cu.tendsto s).comp hr
  have err : Tendsto (fun i => salezApply P (r i).toNNReal (F i) x -
      salezApply P (r i).toNNReal u x) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hf)
    have := spec.markov (r i).toNNReal
    unfold salezApply
    rw [← integral_sub ((F i).integrable _) (u.integrable _)]
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun y => (F i - u).norm_coe_le_norm y)).trans (by simp)
  simpa [Function.comp_def] using err.add fixed

/-- Product rule for a moving observable. The derivative of the frozen
expectation is supplied separately. No derivative of a kernel in TV is used. -/
theorem salez_moving_deriv {x : V k} {s v : ℝ}
    {F : ℝ → BoundedContinuousFunction (V k) ℝ}
    {u : BoundedContinuousFunction (V k) ℝ}
    (spec : NeumannSpec k b P)
    (fixed : ∀ a, Continuous (fun r : ℝ => salezApply P r.toNNReal (F a) x))
    (hf : HasDerivAt F u s)
    (frozen : HasDerivAt (fun r : ℝ => salezApply P r.toNNReal (F s) x) v s) :
    HasDerivAt (fun r : ℝ => salezApply P r.toNNReal (F r) x)
      (v + salezApply P s.toNNReal u x) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have unif : TendstoUniformly
      (fun a r : ℝ => salezApply P r.toNNReal (slope F s a) x)
      (fun r : ℝ => salezApply P r.toNNReal u x) (𝓝[≠] s) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hf.tendsto_slope ε hε] with a ha
    intro r
    have := spec.markov r.toNNReal
    rw [dist_comm, dist_eq_norm]
    unfold salezApply
    rw [← integral_sub ((slope F s a).integrable _) (u.integrable _)]
    refine (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun y => (slope F s a - u).norm_coe_le_norm y)).trans_lt ?_
    simpa [dist_eq_norm] using ha
  have cu := unif.continuous (Eventually.frequently (Eventually.of_forall fun a => by
    have eq : (fun r : ℝ => salezApply P r.toNNReal (slope F s a) x) =
        fun r : ℝ => (a-s)⁻¹ * (salezApply P r.toNNReal (F a) x -
          salezApply P r.toNNReal (F s) x) := by
      ext r
      have := spec.markov r.toNNReal
      simp only [slope_def_module, salezApply, FunLike.coe_smul, FunLike.coe_sub,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [integral_const_mul, integral_sub ((F a).integrable _) ((F s).integrable _)]
    rw [eq]
    exact continuous_const.mul ((fixed a).sub (fixed s))))
  have move := salez_vary spec cu
    (show Tendsto (fun r : ℝ => r) (𝓝[≠] s) (𝓝 s) from nhdsWithin_le_nhds)
    hf.tendsto_slope
  refine (frozen.tendsto_slope.add move).congr' (Eventually.of_forall fun r => ?_)
  have := spec.markov r.toNNReal
  simp only [slope_def_module, salezApply, FunLike.coe_smul, FunLike.coe_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [integral_const_mul, integral_sub ((F r).integrable _) ((F s).integrable _)]
  ring

/-- Differentiate the square of the backwards heat orbit. The orbit's
generator representative is needed only almost everywhere in volume. -/
theorem SalezGenerator.interpolation (gen : SalezGenerator P b D L)
    (spec : NeumannSpec k b P) {x : V k} (hx : x ∈ relativeBody k b)
    (dens : ∀ s : ℝ, 0 < s → P s.toNNReal x ≪ relativeUniform k b)
    {t : ℝ} (hf : f ∈ D) (orbit : ∀ r : ℝ≥0, (salezApply P r f)^2 ∈ D) :
    Continuous (salezPath P x f t) ∧ ∀ s ∈ Ioo 0 t,
      let u := salezApply P (t-s).toNNReal f
      Integrable (salezGamma L u) (P s.toNNReal x) ∧
        HasDerivAt (salezPath P x f t) (2*salezApply P s.toNNReal (salezGamma L u) x) s := by
  obtain ⟨U,cont,rep,diff⟩ := gen.orbit f hf
  let W := fun r : ℝ => U (t-r)
  let F := W * W
  have support (r : ℝ) : ∀ᵐ y ∂P r.toNNReal x, y ∈ relativeBody k b :=
    spec.supported _ _ hx
  have freeze (a r : ℝ) : salezApply P r.toNNReal (F a) x =
      salezApply P r.toNNReal ((salezApply P (t-a).toNNReal f)^2) x := by
    apply integral_congr_ae
    filter_upwards [support r] with y hy
    change U (t-a) y * U (t-a) y = (salezApply P (t-a).toNNReal f y)^2
    rw [rep _ hy, pow_two]
  have fixed (a : ℝ) : Continuous (fun r : ℝ => salezApply P r.toNNReal (F a) x) := by
    obtain ⟨A,ca,ra,_⟩ := gen.orbit _ (orbit (t-a).toNNReal)
    have eq : (fun r : ℝ => salezApply P r.toNNReal (F a) x) = fun r => A r x :=
      funext fun r => (freeze a r).trans (ra r hx).symm
    rw [eq]
    exact ca.eval_const x
  have path : salezPath P x f t = fun r : ℝ => salezApply P r.toNNReal (F r) x :=
    funext fun r => (freeze r r).symm
  rw [path]
  constructor
  · have hw : Continuous W := cont.comp (continuous_const.sub continuous_id)
    exact continuous_iff_continuousAt.mpr fun s =>
      salez_vary spec (fixed s) tendsto_id ((hw.mul hw).tendsto s)
  intro s hs
  have := spec.markov s.toNNReal
  let u := salezApply P (t-s).toNNReal f
  obtain ⟨v,dv,ev⟩ := diff (t-s) (sub_pos.mpr hs.2)
  have dw : HasDerivAt W (-v) s := by
    simpa only [neg_one_smul] using! dv.scomp s ((hasDerivAt_id' s).const_sub t)
  let w := (-v) * W s + W s * (-v)
  have df : HasDerivAt F w s := dw.mul dw
  have frozen : HasDerivAt (fun r : ℝ => salezApply P r.toNNReal (F s) x)
      (salezApply P s.toNNReal (L (u^2)) x) s := by
    simp_rw [freeze s]
    exact gen.evolve x hx _ (orbit _) s hs.1
  have li := gen.integrable x hx _ (orbit (t-s).toNNReal) s.toNNReal
    (Real.toNNReal_pos.mpr hs.1)
  have wi := w.integrable (P s.toNNReal x)
  have eq : (fun y => L (u^2) y + w y) =ᵐ[P s.toNNReal x]
      fun y => 2 * salezGamma L u y := by
    filter_upwards [support s, (dens s hs.1).ae_le ev] with y hy ey
    have ey' : v y = L u y := ey
    have eu : W s y = u y := rep _ hy
    change L (u^2) y + (-v y * W s y + W s y * -v y) = _
    rw [ey', eu, salezGamma]
    ring
  have combo : Integrable (fun y => L (u^2) y + w y) (P s.toNNReal x) := li.add wi
  have gi : Integrable (salezGamma L u) (P s.toNNReal x) := by
    refine (combo.div_const 2).congr ?_
    filter_upwards [eq] with y hy
    change (L (u^2) y + w y)/2 = _
    rw [hy]
    ring
  have value : salezApply P s.toNNReal (L (u^2)) x + salezApply P s.toNNReal w x =
      2 * salezApply P s.toNNReal (salezGamma L u) x := by
    unfold salezApply
    rw [← integral_add li wi, ← integral_const_mul]
    exact integral_congr_ae eq
  exact ⟨gi, value ▸ salez_moving_deriv spec fixed df frozen⟩

/-- At lag zero the bounded representative agrees with the original
observable on the body. This also bounds the product f Lf in L¹. -/
theorem SalezGenerator.integrability (gen : SalezGenerator P b D L)
    (spec : NeumannSpec k b P) {x : V k} (hx : x ∈ relativeBody k b)
    (hf : f ∈ D) (hs : f^2 ∈ D) {s : ℝ≥0} (hp : 0 < s) :
    Integrable f (P s x) ∧ Integrable (f^2) (P s x) ∧
      Integrable (salezGamma L f) (P s x) := by
  have := spec.markov s
  obtain ⟨U,_,rep,_⟩ := gen.orbit f hf
  have eq : (U 0 : V k → ℝ) =ᵐ[P s x] f := by
    filter_upwards [show ∀ᵐ y ∂P s x, y ∈ relativeBody k b from spec.supported _ _ hx] with y hy
    rw [rep 0 hy, salezApply, Real.toNNReal_zero, spec.zero y hy, integral_dirac]
  have fi := ((U 0).integrable (P s x)).congr eq
  refine ⟨fi, ((U 0 * U 0).integrable (P s x)).congr ?_, ?_⟩
  · filter_upwards [eq] with y hy
    change U 0 y * U 0 y = f y ^ 2
    rw [hy, pow_two]
  have prod := (gen.integrable x hx f hf s hp).bdd_mul fi.aestronglyMeasurable
    (c := ‖U 0‖) (eq.mono fun y hy => by rw [← hy]; exact (U 0).norm_coe_le_norm y)
  refine (((gen.integrable x hx _ hs s hp).sub (prod.const_mul 2)).div_const 2).congr ?_
  exact ae_of_all _ fun y => by
    change (L (f^2) y - 2*(f y * L f y))/2 = _
    rw [salezGamma, mul_assoc]

theorem SalezGenerator.expRule (gen : SalezGenerator P b D L)
    (hf : f ∈ D) (hs : f^2 ∈ D) :
    (fun y => Real.exp (f y)) ∈ D ∧
    ∀ᵐ y ∂relativeUniform k b, L (fun z => Real.exp (f z)) y =
      Real.exp (f y) * (L f y + salezGamma L f y) := by
  simpa using gen.exponential f hf hs 1

/-- Invariance transports the mean of Lf to time one. At this positive
time the orbit has a uniform derivative, so its mean is the derivative
of the constant spatial mean. No differentiability at zero is needed. -/
theorem SalezGenerator.conservative [IsProbabilityMeasure (relativeUniform k b)]
    (gen : SalezGenerator P b D L) (spec : NeumannSpec k b P)
    (stat : ∀ s, P s ∘ₘ relativeUniform k b = relativeUniform k b)
    (hf : f ∈ D) (hi : Integrable (L f) (relativeUniform k b)) :
    (∫ y, L f y ∂relativeUniform k b) = 0 := by
  let ν := relativeUniform k b
  have support : ∀ᵐ y ∂ν, y ∈ relativeBody k b :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
  have mean (a : ℝ) (q : V k → ℝ) (hq : Integrable q ν) :
      (∫ y, salezApply P a.toNNReal q y ∂ν) = ∫ y, q y ∂ν := by
    have := spec.markov a.toNNReal
    have st : P a.toNNReal ∘ₘ ν = ν := stat _
    have hq' : Integrable q ((P a.toNNReal ∘ₖ Kernel.const Unit ν) ()) := by
      rw [← Measure.comp_eq_comp_const_apply, st]
      exact hq
    have eq := Kernel.integral_comp hq'
    rw [← Measure.comp_eq_comp_const_apply, st] at eq
    exact eq.symm
  obtain ⟨U,_,rep,der⟩ := gen.orbit f hf
  obtain ⟨v,dv,_⟩ := der 1 one_pos
  have fi : Integrable f ν := by
    apply ((U 0).integrable ν).congr
    filter_upwards [support] with y hy
    rw [rep 0 hy, salezApply, Real.toNNReal_zero, spec.zero y hy, integral_dirac]
  have const (r : ℝ) : (∫ y, U r y ∂ν) = ∫ y, f y ∂ν :=
    (integral_congr_ae (support.mono (rep r))).trans (mean r f fi)
  have lim : Tendsto (fun a : ℝ => ∫ y, slope U 1 a y ∂ν) (𝓝[≠] 1)
      (𝓝 (∫ y, v y ∂ν)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp dv.tendsto_slope)
    rw [← integral_sub ((slope U 1 a).integrable ν) (v.integrable ν)]
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun y => (slope U 1 a - v).norm_coe_le_norm y)).trans (by simp)
  have zero : (∫ y, v y ∂ν) = 0 := by
    apply tendsto_nhds_unique lim
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun a => ?_)
    simp only [slope_def_module, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    rw [integral_const_mul, integral_sub ((U a).integrable ν) ((U 1).integrable ν),
      const, const, sub_self, mul_zero]
  refine (mean 1 (L f) hi).symm.trans ((integral_congr_ae ?_).trans zero)
  filter_upwards [support] with y hy
  let E : BoundedContinuousFunction (V k) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ y
  have eval : HasDerivAt (fun r => U r y) (v y) 1 := by
    change HasDerivAt (E ∘ U) (E v) 1
    exact E.hasFDerivAt.comp_hasDerivAt 1 dv
  simp_rw [fun r => rep r hy] at eval
  exact (gen.evolve y hy f hf 1 one_pos).unique eval

theorem SalezGenerator.mass [IsProbabilityMeasure (relativeUniform k b)]
    (gen : SalezGenerator P b D L) (spec : NeumannSpec k b P)
    (stat : ∀ s, P s ∘ₘ relativeUniform k b = relativeUniform k b)
    (hi : Integrable (fun y => L f y + salezGamma L f y) μ)
    (hf : f ∈ D) (hs : f^2 ∈ D) (meas : Measurable f)
    (density : μ = (relativeUniform k b).withDensity
      (fun y => ENNReal.ofReal (Real.exp (f y)))) :
    (∫ y, L f y + salezGamma L f y ∂μ) = 0 := by
  obtain ⟨hd,rule⟩ := gen.expRule hf hs
  rw [density, integrable_withDensity_iff_integrable_smul' meas.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [density, integral_withDensity_eq_integral_toReal_smul meas.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have eq : (fun y => (ENNReal.ofReal (Real.exp (f y))).toReal •
      (L f y + salezGamma L f y)) =ᵐ[relativeUniform k b] L (fun z => Real.exp (f z)) := by
    filter_upwards [rule] with y hy
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hy]
  exact (integral_congr_ae eq).trans (gen.conservative spec stat hd (hi.congr eq))

theorem SalezGenerator.sqrtEnergy (gen : SalezGenerator P b D L)
    (hf : f ∈ D) (hs : f^2 ∈ D) (meas : Measurable f)
    (density : μ = (relativeUniform k b).withDensity
      (fun y => ENNReal.ofReal (Real.exp (f y)))) :
    4 * (∫ y, salezGamma L (fun z => Real.exp (f z / 2)) y ∂relativeUniform k b) =
      ∫ y, salezGamma L f y ∂μ := by
  let u := fun y => Real.exp (f y / 2)
  have sq : u^2 = fun y => Real.exp (f y) := by
    ext y
    simp only [Pi.pow_apply, u, pow_two, ← Real.exp_add, add_halves]
  have half : ∀ᵐ y ∂relativeUniform k b, L u y =
      u y * (1/2 * L f y + (1/2 : ℝ)^2 * salezGamma L f y) := by
    simpa only [u, one_div, inv_mul_eq_div] using (gen.exponential f hf hs (1/2)).2
  rw [density, integral_withDensity_eq_integral_toReal_smul meas.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [half, (gen.expRule hf hs).2] with y hhalf hfull
  change 4 * ((L (u^2) y - 2*u y*L u y)/2) = _
  rw [sq, hfull, hhalf, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have ey : Real.exp (f y) = u y ^ 2 := (congrFun sq y).symm
  rw [ey]
  ring

theorem SalezGenerator.gap [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (relativeUniform k b)] (gen : SalezGenerator P b D L)
    (pc : SalezPoincare b C D L) (hf : f ∈ D) (hs : f^2 ∈ D) (meas : Measurable f)
    (density : μ = (relativeUniform k b).withDensity
      (fun y => ENNReal.ofReal (Real.exp (f y)))) :
    4*(tv μ (relativeUniform k b))^2 ≤ C * ∫ y, salezGamma L f y ∂μ := by
  let u := fun y => Real.exp (f y / 2)
  have hu : u ∈ D := by
    simpa only [u, one_div, inv_mul_eq_div] using (gen.exponential f hf hs (1/2)).1
  have sq : u^2 = fun y => Real.exp (f y) := by
    ext y
    simp only [Pi.pow_apply, u, pow_two, ← Real.exp_add, add_halves]
  have pc' := pc u hu (sq.symm ▸ (gen.expRule hf hs).1)
  have norm : (∫ y, u y ^ 2 ∂relativeUniform k b) = 1 := by
    change (∫ y, (u^2) y ∂relativeUniform k b) = 1
    rw [sq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le)
      meas.exp.aestronglyMeasurable, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← density]
    simp
  rw [norm] at pc'
  rw [← gen.sqrtEnergy hf hs meas density]
  exact (mul_le_mul_of_nonneg_left ((salez_affinity meas density).trans pc')
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

open Filter Asymptotics
open scoped Topology

/-- Freezing the logarithm at a nearby time incurs a quadratic error.
Both densities have mass one, so the first order term integrates to zero. -/
theorem salez_log_change {α : Type*} [MeasurableSpace α] {μ ν ρ : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {f g : α → ℝ}
    (mf : Measurable f) (mg : Measurable g) (fi : Integrable f μ)
    (df : μ = ν.withDensity (fun y => ENNReal.ofReal (Real.exp (f y))))
    (dg : ρ = ν.withDensity (fun y => ENNReal.ofReal (Real.exp (g y))))
    {r : ℝ} (hr : r ≤ 1) (bound : ∀ᵐ y ∂μ, |g y - f y| ≤ r) :
    |(∫ y, f y ∂μ) - ∫ y, g y ∂μ| ≤ r^2 := by
  have one : (∫ y, Real.exp (g y - f y) ∂μ) = 1 := by
    rw [df, integral_withDensity_eq_integral_toReal_smul mf.exp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
      ← Real.exp_add, add_sub_cancel]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le)
      mg.exp.aestronglyMeasurable, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← dg]
    simp
  have ei : Integrable (fun y => Real.exp (g y - f y)) μ := by
    by_contra hn
    rw [integral_undef hn] at one
    norm_num at one
  have sub : Integrable (fun y => g y - f y) μ := by
    refine (integrable_const r).mono' (mg.sub mf).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using bound
  have gi : Integrable g μ := by
    convert sub.add fi using 1
    ext y
    simp
  have e1 : Integrable (fun y => Real.exp (g y - f y) - 1) μ :=
    ei.sub (integrable_const _)
  have err : ‖∫ y, Real.exp (g y - f y) - 1 - (g y - f y) ∂μ‖ ≤ r^2 := by
    apply (norm_integral_le_of_norm_le_const (C := r^2) ?_).trans
    · simp
    filter_upwards [bound] with y hy
    rw [Real.norm_eq_abs]
    exact (Real.abs_exp_sub_one_sub_id_le (hy.trans hr)).trans (by
      nlinarith [sq_abs (g y - f y), abs_nonneg (g y - f y)])
  rw [integral_sub e1 sub, integral_sub ei (integrable_const _), one, integral_const,
    probReal_univ, one_smul, integral_sub gi fi, sub_self, zero_sub, neg_sub,
    Real.norm_eq_abs] at err
  exact err

theorem salez_freeze {H F : ℝ → ℝ} {t v M : ℝ} (hf : HasDerivAt F v t)
    (same : H t = F t) (err : ∀ᶠ s in 𝓝 t, |H s - F s| ≤ (M * |s-t|)^2) :
    HasDerivAt H v t := by
  have quad : HasDerivAt (fun s : ℝ => M^2*(s-t)^2) 0 t := by
    have lin := (hasDerivAt_id' t).sub_const t
    simpa [pow_two] using (lin.mul lin).const_mul (M*M)
  have zero : HasDerivAt (fun s => H s - F s) 0 t := by
    apply HasDerivAt.of_isLittleO
    refine IsBigO.trans_isLittleO ?_ quad.isLittleO
    apply isBigO_iff.mpr
    refine ⟨1, ?_⟩
    filter_upwards [err] with s hs
    simp only [same, sub_self, smul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, one_mul, Real.norm_eq_abs]
    rw [mul_pow, sq_abs] at hs
    exact hs.trans (le_abs_self _)
  change HasDerivAt (H - F) 0 t at zero
  simpa using zero.add hf

/-- Positive-time regularity only. The temporal Lipschitz constant can
depend on the starting point and time and need not stay bounded at zero. -/
structure SalezCalculus (P : HeatKernel k) (x : V k) (g : ℝ → V k → ℝ) : Prop where
  time : ∀ t > 0, ∃ M : ℝ, ∀ᶠ s in 𝓝 t,
    ∀ᵐ y ∂P s.toNNReal x, |g t y - g s y| ≤ M * |s-t|
  measurable : ∀ t > 0, Measurable (g t)

/-- Reversibility tested on positive densities in the domain. -/
def SalezReversible (P : HeatKernel k) (b : ℝ) (D : Set (V k → ℝ)) : Prop :=
  ∀ r : ℝ≥0, ∀ p ∈ D, Measurable p → (∀ y, 0 ≤ p y) →
    P r ∘ₘ ((relativeUniform k b).withDensity (fun y => ENNReal.ofReal (p y))) =
      (relativeUniform k b).withDensity (fun y => ENNReal.ofReal (salezApply P r p y))

open scoped InnerProductSpace

/-- The Hilbert-space action is identified only on bounded continuous
tests. The domain derivative below is the right derivative in L². -/
structure SalezL2 (P : HeatKernel k) (b : ℝ) (D : Set (V k → ℝ))
    (L : (V k → ℝ) → V k → ℝ)
    (S : ℝ≥0 → Lp ℝ 2 (relativeUniform k b) →L[ℝ] Lp ℝ 2 (relativeUniform k b)) : Prop where
  action : ∀ p : BoundedContinuousFunction (V k) ℝ,
    ∀ hp : MemLp (⇑p) 2 (relativeUniform k b), ∀ t,
      salezApply P t p =ᵐ[relativeUniform k b] S t (hp.toLp p)
  symmetric : ∀ t u v, ⟪S t u, v⟫_ℝ = ⟪u, S t v⟫_ℝ
  domain : ∀ f ∈ D, ∃ u v : Lp ℝ 2 (relativeUniform k b),
    f =ᵐ[relativeUniform k b] u ∧ L f =ᵐ[relativeUniform k b] v ∧
    HasDerivWithinAt (fun r : ℝ => S r.toNNReal u) v (Ici 0) 0

variable {S : ℝ≥0 → Lp ℝ 2 (relativeUniform k b) →L[ℝ] Lp ℝ 2 (relativeUniform k b)}

theorem SalezL2.domainAction [IsProbabilityMeasure (relativeUniform k b)]
    (h : SalezL2 P b D L S) (spec : NeumannSpec k b P) (core : SalezCore P b D L)
    (hf : f ∈ D) {u : Lp ℝ 2 (relativeUniform k b)} (hu : f =ᵐ[relativeUniform k b] u)
    (r : ℝ≥0) : salezApply P r f =ᵐ[relativeUniform k b] S r u := by
  obtain ⟨U,_,rep,_⟩ := core.orbit f hf
  have eq : EqOn (U 0) f (relativeBody k b) := by
    intro y hy
    rw [rep 0 hy, salezApply, Real.toNNReal_zero, spec.zero y hy, integral_dirac]
  have support : ∀ᵐ y ∂relativeUniform k b, y ∈ relativeBody k b :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
  have hm : MemLp (⇑(U 0)) 2 (relativeUniform k b) :=
    (U 0).memLp_top.mono_exponent (by simp)
  have id : hm.toLp (U 0) = u :=
    Lp.ext (hm.coeFn_toLp.trans (EventuallyEq.trans (show (⇑(U 0)) =ᵐ[relativeUniform k b] f from
      support.mono eq) hu))
  rw [← id]
  refine EventuallyEq.trans ?_ (h.action (U 0) hm r)
  filter_upwards [support] with x hx
  apply integral_congr_ae
  exact (show ∀ᵐ y ∂P r x, y ∈ relativeBody k b from spec.supported _ _ hx).mono
    (fun y hy => (eq hy).symm)

theorem SalezL2.weakGenerator [IsProbabilityMeasure (relativeUniform k b)]
    (h : SalezL2 P b D L S) (spec : NeumannSpec k b P) (core : SalezCore P b D L) :
    SalezWeakGenerator P b D L where
  toSalezCore := core
  volume := by
    intro f hf
    obtain ⟨_,v,_,hv,_⟩ := h.domain f hf
    exact ((Lp.memLp v).integrable (by norm_num)).congr hv.symm
  weak := by
    intro f hf p
    obtain ⟨u,v,hu,hv,hd⟩ := h.domain f hf
    have hp : MemLp (⇑p) 2 (relativeUniform k b) :=
      p.memLp_top.mono_exponent (by simp)
    have pair (q : V k → ℝ) (w : Lp ℝ 2 (relativeUniform k b))
        (hw : q =ᵐ[relativeUniform k b] w) :
        (∫ y, p y * q y ∂relativeUniform k b) = ⟪w, hp.toLp p⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw,hp.coeFn_toLp] with y hy he
      simp [hy, he, mul_comm]
    have d := HasDerivWithinAt.inner ℝ hd
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (hp.toLp p))
    rw [inner_zero_right, zero_add] at d
    rw [pair _ _ hv]
    exact d.congr_of_mem (fun r _ => pair _ _ (h.domainAction spec core hf hu _)) self_mem_Ici

/-- The diagonal weak Neumann identity is enough to convert the
smooth-core estimate of ticket 12 to the generator normalization. -/
theorem SalezL2.poincare [IsProbabilityMeasure (relativeUniform k b)]
    (h : SalezL2 P b D L S) (spec : NeumannSpec k b P) (gen : SalezGenerator P b D L)
    (stat : ∀ s, P s ∘ₘ relativeUniform k b = relativeUniform k b)
    (form : ∀ u ∈ D, ∃ v, HeatSobolev b u v ∧
      (∫ y, u y * L u y ∂relativeUniform k b) = -(∫ y, ‖v y‖^2 ∂relativeUniform k b))
    (pi : ∀ u v, SmoothGradient u v →
      (∫ x, (u x - ∫ y, u y ∂relativeUniform k b)^2 ∂relativeUniform k b) ≤
        C * ∫ x, ‖v x‖^2 ∂relativeUniform k b) : SalezPoincare b C D L := by
  intro f hf hs
  obtain ⟨g,hg,energy⟩ := form f hf
  obtain ⟨_,v,_,ev,_⟩ := h.domain f hf
  have li : MemLp (L f) 2 (relativeUniform k b) := (Lp.memLp v).ae_eq ev.symm
  have si := (h.weakGenerator spec gen.toSalezCore).volume _ hs
  have zero := gen.conservative spec stat hs si
  have prod : Integrable (fun y => 2*f y*L f y) (relativeUniform k b) :=
    (hg.1.const_mul 2).integrable_mul li
  have gamma : (∫ y, salezGamma L f y ∂relativeUniform k b) =
      ∫ y, ‖g y‖ ^ 2 ∂relativeUniform k b := by
    unfold salezGamma
    rw [integral_div, integral_sub si prod, zero]
    simp_rw [mul_assoc (2:ℝ)]
    rw [integral_const_mul, energy]
    ring
  rw [gamma]
  exact hg.salezPoincare pi

private theorem salez_symmetric_density [IsProbabilityMeasure (relativeUniform k b)]
    (spec : NeumannSpec k b P)
    (action : ∀ p : BoundedContinuousFunction (V k) ℝ,
      ∀ hp : MemLp (⇑p) 2 (relativeUniform k b), ∀ t,
        salezApply P t p =ᵐ[relativeUniform k b] S t (hp.toLp p))
    (symmetric : ∀ t u v, ⟪S t u, v⟫_ℝ = ⟪u, S t v⟫_ℝ)
    {r : ℝ≥0} {u : Lp ℝ 2 (relativeUniform k b)}
    (mf : Measurable f) (pos : ∀ y, 0 ≤ f y) (hu : f =ᵐ[relativeUniform k b] u)
    (act : salezApply P r f =ᵐ[relativeUniform k b] S r u) :
    P r ∘ₘ ((relativeUniform k b).withDensity (fun y => ENNReal.ofReal (f y))) =
      (relativeUniform k b).withDensity (fun y => ENNReal.ofReal (salezApply P r f y)) := by
  have := spec.markov r
  have fi := ((Lp.memLp u).integrable (by norm_num)).congr hu.symm
  have ri := ((Lp.memLp (S r u)).integrable (by norm_num)).congr act.symm
  have rp (y) : 0 ≤ salezApply P r f y := integral_nonneg pos
  have := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable fi.aestronglyMeasurable (ae_of_all _ pos)).mpr fi)
  have := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable ri.aestronglyMeasurable (ae_of_all _ rp)).mpr ri)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro p
  have hp : MemLp (⇑p) 2 (relativeUniform k b) := p.memLp_top.mono_exponent (by simp)
  have mr : Measurable (salezApply P r f) := mf.stronglyMeasurable.integral_kernel.measurable
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · rw [Kernel.const_apply, integral_withDensity_eq_integral_toReal_smul mf.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul mr.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have sym := symmetric r (hp.toLp p) u
    rw [L2.inner_def, L2.inner_def] at sym
    refine Eq.trans ?_ (sym.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hu,action p hp r] with y hy he
      rw [ENNReal.toReal_ofReal (pos y), smul_eq_mul, hy, ← he]
      simp [salezApply]
    · apply integral_congr_ae
      filter_upwards [act,hp.coeFn_toLp] with y hy he
      rw [ENNReal.toReal_ofReal (rp y), smul_eq_mul, he, ← hy]
      simp
  · rw [← Measure.comp_eq_comp_const_apply]
    exact p.integrable _

theorem SalezL2.reversible [IsProbabilityMeasure (relativeUniform k b)]
    (h : SalezL2 P b D L S) (spec : NeumannSpec k b P) (core : SalezCore P b D L) :
    SalezReversible P b D := by
  intro r f hf mf pos
  obtain ⟨u,_,hu,_,_⟩ := h.domain f hf
  have act := h.domainAction spec core hf hu r
  exact salez_symmetric_density spec h.action h.symmetric mf pos hu act

theorem salez_log_bound {a b c : ℝ} (ha : c ≤ Real.exp a) (hb : c ≤ Real.exp b) :
    c * |a-b| ≤ |Real.exp a - Real.exp b| := by
  have aux (x y : ℝ) (hy : c ≤ Real.exp y) (h : y ≤ x) :
      c * (x-y) ≤ Real.exp x - Real.exp y := by
    have d := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
    rw [← Real.exp_add, sub_add_cancel] at d
    nlinarith only [d, mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h)]
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (aux a b hb h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (Real.exp a)]
    exact (aux b a ha h).trans (le_abs_self _)

/-- Factor at a strictly positive time u. The same bounded continuous
orbit represents all later densities, up to volume-null sets. -/
theorem SalezReversible.later {x : V k} {g : ℝ → V k → ℝ}
    [IsProbabilityMeasure (relativeUniform k b)]
    (rev : SalezReversible P b D) (spec : NeumannSpec k b P) (hx : x ∈ relativeBody k b)
    (meas : ∀ t > 0, Measurable (g t))
    (density : ∀ t > 0, P t.toNNReal x = (relativeUniform k b).withDensity
      (fun y => ENNReal.ofReal (Real.exp (g t y))))
    {u : ℝ} (hu : 0 < u) (hd : (fun y => Real.exp (g u y)) ∈ D)
    {s : ℝ} (hs : u < s) :
    (fun y => Real.exp (g s y)) =ᵐ[relativeUniform k b]
      salezApply P (s-u).toNNReal (fun y => Real.exp (g u y)) := by
  let r := (s-u).toNNReal
  let p := fun y => Real.exp (g u y)
  have := spec.markov r
  have mp : Measurable p := (meas u hu).exp
  have mq : Measurable (salezApply P r p) :=
    mp.stronglyMeasurable.integral_kernel.measurable
  have eq : P s.toNNReal x = P r ∘ₘ P u.toNNReal x := by
    have add : u.toNNReal + r = s.toNNReal := by
      rw [← Real.toNNReal_add hu.le (sub_nonneg.mpr hs.le), add_sub_cancel]
    rw [← add, spec.semigroup _ _ x hx, Kernel.comp_apply]
  rw [density s (hu.trans hs), density u hu, rev r p hd mp (fun y => (Real.exp_pos _).le)] at eq
  have ae := (withDensity_eq_iff_of_sigmaFinite
    (meas s (hu.trans hs)).exp.ennreal_ofReal.aemeasurable
    mq.ennreal_ofReal.aemeasurable).mp eq
  filter_upwards [ae] with y hy
  have pos : 0 ≤ salezApply P r p y := integral_nonneg fun _ => (Real.exp_pos _).le
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal pos]
    using congrArg ENNReal.toReal hy

theorem SalezReversible.calculus {x : V k} {g : ℝ → V k → ℝ}
    [IsProbabilityMeasure (relativeUniform k b)]
    (rev : SalezReversible P b D) (spec : NeumannSpec k b P) (hx : x ∈ relativeBody k b)
    (gen : SalezGenerator P b D L) (meas : ∀ t > 0, Measurable (g t))
    (density : ∀ t > 0, P t.toNNReal x = (relativeUniform k b).withDensity
      (fun y => ENNReal.ofReal (Real.exp (g t y))))
    (logs : ∀ t > 0, SalezLog P b D L (g t)) : SalezCalculus P x g := by
  refine ⟨?_,meas⟩
  intro t ht
  let u := t/2
  have hu : 0 < u := half_pos ht
  have hut : u < t := half_lt_self ht
  have hd := (gen.expRule (logs u hu).domain.1 (logs u hu).domain.2).1
  obtain ⟨U,_,rep,der⟩ := gen.orbit _ hd
  obtain ⟨v,dv,_⟩ := der (t-u) (sub_pos.mpr hut)
  obtain ⟨M,lip⟩ := isBigO_iff.mp (dv.scomp t ((hasDerivAt_id' t).sub_const u)).isBigO_sub
  obtain ⟨B,_,br,_⟩ := gen.orbit _ (logs t ht).domain.1
  let c := Real.exp (-‖B 0‖) / 2
  have cp : 0 < c := half_pos (Real.exp_pos _)
  have close : ∀ᶠ s in 𝓝 t, M * |s-t| < c :=
    (show Continuous (fun s : ℝ => M * |s-t|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using cp))
  refine ⟨M/c, ?_⟩
  filter_upwards [lip, close, lt_mem_nhds hut] with s hs small us
  have ac : P s.toNNReal x ≪ relativeUniform k b := by
    rw [density s (hu.trans us)]
    exact withDensity_absolutelyContinuous _ _
  apply ac.ae_le
  have support : ∀ᵐ y ∂relativeUniform k b, y ∈ relativeBody k b :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
  filter_upwards [support, rev.later spec hx meas density hu hd us,
    rev.later spec hx meas density hu hd hut] with y hy es et
  have lower : 2*c ≤ Real.exp (g t y) := by
    have eq := br 0 hy
    rw [salezApply, Real.toNNReal_zero, spec.zero y hy, integral_dirac] at eq
    unfold c
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← eq]
    exact Real.exp_le_exp.mpr (abs_le.mp ((B 0).norm_coe_le_norm y)).1
  have bound : |Real.exp (g t y) - Real.exp (g s y)| ≤ M * |s-t| := by
    rw [abs_sub_comm, es, et, ← rep (s-u) hy, ← rep (t-u) hy]
    exact ((U (s-u) - U (t-u)).norm_coe_le_norm y).trans hs
  have lo : c ≤ Real.exp (g s y) := by linarith [le_abs_self (Real.exp (g t y) - Real.exp (g s y))]
  rw [div_mul_eq_mul_div, le_div_iff₀ cp, mul_comm _ c]
  exact (salez_log_bound (by linarith : c ≤ Real.exp (g t y)) lo).trans bound

theorem SalezCalculus.estimates {P : HeatKernel k} {x : V k} {g : ℝ → V k → ℝ}
    {L : (V k → ℝ) → V k → ℝ} {C b : ℝ} {D : Set (V k → ℝ)}
    (h : SalezCalculus P x g) (spec : NeumannSpec k b P) (hx : x ∈ relativeBody k b)
    (stat : ∀ s, P s ∘ₘ relativeUniform k b = relativeUniform k b)
    [IsProbabilityMeasure (relativeUniform k b)]
    (density : ∀ t > 0, P t.toNNReal x = (relativeUniform k b).withDensity
      (fun y => ENNReal.ofReal (Real.exp (g t y))))
    (gen : SalezGenerator P b D L)
    (pc : SalezPoincare b C D L)
    (logs : ∀ t > 0, SalezLog P b D L (g t)) :
    SalezEstimates (salezTV P b x) (salezEntropy P x g) (salezInfo P x g L)
      (salezVariance P x g) C := by
  have dens (t : ℝ) (ht : 0 < t) : P t.toNNReal x ≪ relativeUniform k b := by
    rw [density t ht]
    exact withDensity_absolutelyContinuous _ _
  have ints (t : ℝ) (ht : 0 < t) :=
    gen.integrability spec hx (logs t ht).domain.1 (logs t ht).domain.2 (Real.toNNReal_pos.mpr ht)
  have gap (t : ℝ) (ht : 0 < t) : 4*(salezTV P b x t)^2 ≤ C*salezInfo P x g L t := by
    have := spec.markov t.toNNReal
    exact gen.gap pc (logs t ht).domain.1 (logs t ht).domain.2 (h.measurable t ht) (density t ht)
  have ent (t : ℝ) (ht : 0 < t) : 0 ≤ salezEntropy P x g t := by
    have := spec.markov t.toNNReal
    exact salez_entropy_nonneg (h.measurable t ht) (ints t ht).1 (density t ht)
  have diss (t : ℝ) (ht : 0 < t) :
      HasDerivAt (salezEntropy P x g) (-salezInfo P x g L t) t := by
    have li := gen.integrable x hx _ (logs t ht).domain.1 _ (Real.toNNReal_pos.mpr ht)
    have zero := gen.mass spec stat (li.add (ints t ht).2.2) (logs t ht).domain.1 (logs t ht).domain.2
      (h.measurable t ht) (density t ht)
    rw [integral_add li (ints t ht).2.2] at zero
    have eq : salezApply P t.toNNReal (L (g t)) x = -salezInfo P x g L t :=
      eq_neg_of_add_eq_zero_left zero
    rw [← eq]
    obtain ⟨M,hm⟩ := h.time t ht
    refine salez_freeze (M := M) (gen.evolve x hx (g t) (logs t ht).domain.1 t ht) rfl ?_
    have close : ∀ᶠ s in 𝓝 t, M * |s-t| < 1 :=
      (show Continuous (fun s : ℝ => M * |s-t|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp))
    filter_upwards [hm, close, lt_mem_nhds ht] with s bound small hs
    have := spec.markov s.toNNReal
    have := spec.markov t.toNNReal
    exact salez_log_change (h.measurable s hs) (h.measurable t ht) (ints s hs).1
      (density s hs) (density t ht) small.le bound
  refine ⟨fun t ht => ⟨ent t ht, diss t ht⟩, ?_, gap, ?_⟩
  case refine_2 =>
    intro t ht a ha hd he
    have := spec.markov t.toNNReal
    obtain ⟨fi,fi2,_⟩ := ints t ht
    exact salez_overlap (h.measurable t ht) fi fi2 (density t ht) ha.1 hd he
  intro t ht
  obtain ⟨cont,chain⟩ := gen.interpolation (t := t) spec hx dens (logs t ht).domain.1
    (fun r => ((logs t ht).orbit r).2)
  refine ⟨salezPath P x (g t) t, fun s => 2*salezApply P s.toNNReal
    (salezGamma L (salezApply P (t-s).toNNReal (g t))) x, cont.continuousOn, ?_, ?_⟩
  · have z (y : V k) (hy : y ∈ relativeBody k b) : salezApply P 0 (g t) y = g t y := by
      rw [salezApply, spec.zero y hy, integral_dirac]
    simp only [salezVariance, salezEntropy, salezPath, sub_self, sub_zero, Real.toNNReal_zero]
    congr 1
    · apply integral_congr_ae
      filter_upwards [show ∀ᵐ y ∂P t.toNNReal x, y ∈ relativeBody k b from
        spec.supported _ _ hx] with y hy
      simp only [Pi.pow_apply, z y hy]
    · unfold salezApply; rw [spec.zero x hx, integral_dirac, Pi.pow_apply]
  intro s hs
  refine ⟨(chain s hs).2, mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩
  have := spec.markov s.toNNReal
  have := spec.markov (t-s).toNNReal
  have eq : P t.toNNReal x = (P (t-s).toNNReal ∘ₖ P s.toNNReal) x := by
    rw [← spec.semigroup _ _ x hx, ← Real.toNNReal_add hs.1.le (sub_nonneg.mpr hs.2.le),
      add_sub_cancel]
  have hi := (ints t ht).2.2
  rw [eq] at hi
  unfold salezInfo salezApply
  rw [eq, Kernel.integral_comp hi]
  exact integral_mono_ae (chain s hs).1 hi.integral_comp
    ((dens s hs.1).ae_le ((logs t ht).curvature _))

/-- A generator in L² cannot distinguish two representatives of the
same class. This applies to the square as well as the original test. -/
theorem SalezL2.congr (h : SalezL2 P b D L S) {u v : V k → ℝ}
    (hu : u ∈ D) (hv : v ∈ D) (eq : u =ᵐ[relativeUniform k b] v) :
    L u =ᵐ[relativeUniform k b] L v := by
  obtain ⟨a,a',ha,ha',da⟩ := h.domain u hu
  obtain ⟨c,c',hc,hc',dc⟩ := h.domain v hv
  have ac : a = c := Lp.ext (ha.symm.trans (eq.trans hc))
  subst c
  have same : a' = c' := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ da dc
  subst c'
  exact ha'.trans hc'.symm

/-- At zero lag curvature is equality. Both orbit domain checks at zero
are explicit because the chosen representatives may differ off the body. -/
theorem SalezL2.logOfPositiveCurvature (h : SalezL2 P b D L S)
    (spec : NeumannSpec k b P) {g : V k → ℝ}
    (domain : g ∈ D ∧ g^2 ∈ D)
    (tests : ∀ r : ℝ≥0, salezApply P r g ∈ D ∧ (salezApply P r g)^2 ∈ D)
    (curv : ∀ r : ℝ≥0, 0 < r → ∀ᵐ y ∂relativeUniform k b,
      salezGamma L (salezApply P r g) y ≤ salezApply P r (salezGamma L g) y) :
    SalezLog P b D L g := by
  refine ⟨domain,tests,?_⟩
  intro r
  rcases eq_or_lt_of_le (show 0 ≤ r from bot_le) with e|hr
  · subst r
    have support : ∀ᵐ y ∂relativeUniform k b, y ∈ relativeBody k b :=
      Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
    have initial (q : V k → ℝ) : salezApply P 0 q =ᵐ[relativeUniform k b] q := by
      filter_upwards [support] with y hy
      rw [salezApply, spec.zero y hy, integral_dirac]
    have sq : (salezApply P 0 g)^2 =ᵐ[relativeUniform k b] g^2 := by
      filter_upwards [initial g] with y hy
      simp only [Pi.pow_apply, hy]
    filter_upwards [initial (salezGamma L g),initial g,
      h.congr (tests 0).1 domain.1 (initial g),h.congr (tests 0).2 domain.2 sq]
      with y hΓ hy hl hs
    rw [hΓ, salezGamma, salezGamma, hs, hy, hl]
  · exact curv r hr

/-- Inputs for ticket 37. The same Poincaré constant and generator serve
all starts and positive times. No initial density is required. -/
structure RegularCurvedDiffusion (P : HeatKernel k) (b C : ℝ) : Prop where
  spec : NeumannSpec k b P
  dimension : 0 < k
  scale : 0 < b
  positive : 0 < C
  analytic : ∃ (D : Set (V k → ℝ)) (L : (V k → ℝ) → V k → ℝ),
    SalezGenerator P b D L ∧ SalezPoincare b C D L ∧
    ∀ x ∈ relativeBody k b, ∃ g : ℝ → V k → ℝ,
      (∀ t > 0, P t.toNNReal x = (relativeUniform k b).withDensity
        (fun y => ENNReal.ofReal (Real.exp (g t y))) ∧ SalezLog P b D L (g t)) ∧
      SalezCalculus P x g

/-- For reversible kernels ticket 37 only needs spatial regularity of
each log density. Temporal regularity follows after a positive half step. -/
theorem SalezReversible.regular (rev : SalezReversible P b D)
    (spec : NeumannSpec k b P) (hk : 0 < k) (hb : 0 < b) (hc : 0 < C)
    (gen : SalezGenerator P b D L) (pc : SalezPoincare b C D L)
    (data : ∀ x ∈ relativeBody k b, ∃ g : ℝ → V k → ℝ, ∀ t > 0,
      Measurable (g t) ∧ P t.toNNReal x = (relativeUniform k b).withDensity
        (fun y => ENNReal.ofReal (Real.exp (g t y))) ∧ SalezLog P b D L (g t)) :
    RegularCurvedDiffusion P b C := by
  have := relativeUniform_prob hk hb
  refine ⟨spec,hk,hb,hc,D,L,gen,pc,?_⟩
  intro x hx
  obtain ⟨g,hg⟩ := data x hx
  exact ⟨g,fun t ht => (hg t ht).2,rev.calculus spec hx gen (fun t ht => (hg t ht).1)
    (fun t ht => (hg t ht).2.1) (fun t ht => (hg t ht).2.2)⟩

/-- Entry point for the L² Neumann realization. The semigroup is only
compared in volume. The conclusion includes boundary starting points. -/
theorem SalezL2.regular (h : SalezL2 P b D L S)
    (spec : NeumannSpec k b P) (hk : 0 < k) (hb : 0 < b) (hc : 0 < C)
    (core : SalezCore P b D L) (pc : SalezPoincare b C D L)
    (data : ∀ x ∈ relativeBody k b, ∃ g : ℝ → V k → ℝ, ∀ t > 0,
      Measurable (g t) ∧ P t.toNNReal x = (relativeUniform k b).withDensity
        (fun y => ENNReal.ofReal (Real.exp (g t y))) ∧ SalezLog P b D L (g t)) :
    RegularCurvedDiffusion P b C := by
  have := relativeUniform_prob hk hb
  have hd : SalezBoundedDensity P b := by
    apply core.boundedDensity spec
    intro x hx s hs
    obtain ⟨g,hg⟩ := data x hx
    obtain ⟨_,eq,log⟩ := hg s hs
    rw [Real.toNNReal_coe] at eq
    exact ⟨g s,log.domain.1,eq⟩
  exact (h.reversible spec core).regular spec hk hb hc
    ((h.weakGenerator spec core).toGenerator spec hd) pc data

theorem RegularCurvedDiffusion.pointWindowBound {P : HeatKernel k} {b C : ℝ}
    (h : RegularCurvedDiffusion P b C) : PointWindowBound P b C := by
  intro x hx a ha
  obtain ⟨D,L,gen,pc,H⟩ := h.analytic
  obtain ⟨g,reg,calcH⟩ := H x hx
  have := relativeUniform_prob h.dimension h.scale
  have stat := h.spec.stationary h.dimension h.scale
  have est := calcH.estimates h.spec hx stat
    (fun t ht => (reg t ht).1) gen pc (fun t ht => (reg t ht).2)
  exact est.window h.positive ha (h.spec.salez_antitone stat hx)
    (est.reaches h.positive (by linarith [ha.2]))

/-- The smooth inequality and the diagonal weak form suffice for all
starts, including points on the boundary. -/
theorem SalezL2.pointWindowBound (h : SalezL2 P b D L S)
    (spec : NeumannSpec k b P) (hk : 0 < k) (hb : 0 < b) (hc : 0 < C)
    (core : SalezCore P b D L)
    (form : ∀ u ∈ D, ∃ v, HeatSobolev b u v ∧
      (∫ y, u y * L u y ∂relativeUniform k b) = -(∫ y, ‖v y‖^2 ∂relativeUniform k b))
    (pi : ∀ u v, SmoothGradient u v →
      (∫ x, (u x - ∫ y, u y ∂relativeUniform k b)^2 ∂relativeUniform k b) ≤
        C * ∫ x, ‖v x‖^2 ∂relativeUniform k b)
    (data : ∀ x ∈ relativeBody k b, ∃ g : ℝ → V k → ℝ, ∀ t > 0,
      Measurable (g t) ∧ P t.toNNReal x = (relativeUniform k b).withDensity
        (fun y => ENNReal.ofReal (Real.exp (g t y))) ∧ SalezLog P b D L (g t)) :
    PointWindowBound P b C := by
  have := relativeUniform_prob hk hb
  have hd : SalezBoundedDensity P b := by
    apply core.boundedDensity spec
    intro x hx s hs
    obtain ⟨g,hg⟩ := data x hx
    obtain ⟨_,eq,log⟩ := hg s hs
    rw [Real.toNNReal_coe] at eq
    exact ⟨g s,log.domain.1,eq⟩
  have gen := (h.weakGenerator spec core).toGenerator spec hd
  have pc := h.poincare spec gen (spec.stationary hk hb) form pi
  exact ((h.reversible spec core).regular spec hk hb hc gen pc data).pointWindowBound

set_option backward.isDefEq.respectTransparency false

/-- Membership of the selected tests in the actual Neumann graph.
No separate kernel symmetry or time-derivative assumption is required. -/
def SalezNeumannGraph (hk : 0 < k) (hb : 0 < b) (D : Set (V k → ℝ))
    (L : (V k → ℝ) → V k → ℝ) : Prop :=
  ∀ f ∈ D, ∃ u : (neumannGeneratorL2 hk hb).domain,
    f =ᵐ[relativeUniform k b] (u : HeatL2 k b) ∧
      L f =ᵐ[relativeUniform k b] neumannGeneratorL2 hk hb u

theorem NeumannSpec.salezAction (spec : NeumannSpec k b P) (hk : 0 < k) (hb : 0 < b)
    (p : BoundedContinuousFunction (V k) ℝ) (hp : MemLp (⇑p) 2 (relativeUniform k b))
    (t : ℝ≥0) :
    salezApply P t p =ᵐ[relativeUniform k b] neumannSemigroupL2 hk hb t (hp.toLp p) := by
  have eq := (spec.weak p).ae_eq_semigroupL2 hk hb hp (t : ℝ) t.property
  rw [Real.toNNReal_coe] at eq
  exact eq

/-- Positive lag uses L² smoothing. Zero lag retains the original graph
witness, with equality of representatives only on the body. -/
theorem NeumannSpec.salezOrbitDomain (spec : NeumannSpec k b P) (hk : 0 < k) (hb : 0 < b)
    (p : BoundedContinuousFunction (V k) ℝ)
    (initial : ∃ u : (neumannGeneratorL2 hk hb).domain,
      (⇑p) =ᵐ[relativeUniform k b] (u : HeatL2 k b)) (s : ℝ≥0) :
    ∃ u : (neumannGeneratorL2 hk hb).domain,
      salezApply P s p =ᵐ[relativeUniform k b] (u : HeatL2 k b) := by
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with e|hs
  · subst s
    obtain ⟨u,hu⟩ := initial
    refine ⟨u, EventuallyEq.trans ?_ hu⟩
    have support : ∀ᵐ y ∂relativeUniform k b, y ∈ relativeBody k b :=
      Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
    filter_upwards [support] with y hy
    rw [salezApply, spec.zero y hy, integral_dirac]
  have := relativeUniform_prob hk hb
  have hp : MemLp (⇑p) 2 (relativeUniform k b) := p.memLp_top.mono_exponent (by simp)
  obtain ⟨mem,_⟩ := neumannSemigroupL2_smoothing hk hb
    (show 0 < (s : ℝ) from hs) (hp.toLp p)
  rw [Real.toNNReal_coe] at mem
  exact ⟨⟨_,mem⟩,spec.salezAction hk hb p hp s⟩

/-- A continuous bounded density at the half step suffices to put the
terminal density into the generator domain, even for a singular start.
The initial density at time zero never enters this statement. -/
theorem NeumannSpec.salezDensityDomain (spec : NeumannSpec k b P) (hk : 0 < k) (hb : 0 < b)
    {x : V k} (hx : x ∈ relativeBody k b) {t : ℝ} (ht : 0 < t)
    (p : BoundedContinuousFunction (V k) ℝ) (hp : ∀ y, 0 ≤ p y)
    (half : P (t/2).toNNReal x = (relativeUniform k b).withDensity
      (fun y => ENNReal.ofReal (p y)))
    (mf : Measurable f) (pos : ∀ y, 0 ≤ f y)
    (full : P t.toNNReal x = (relativeUniform k b).withDensity
      (fun y => ENNReal.ofReal (f y))) :
    ∃ u : (neumannGeneratorL2 hk hb).domain, f =ᵐ[relativeUniform k b] (u : HeatL2 k b) := by
  have := relativeUniform_prob hk hb
  let r := (t/2).toNNReal
  have := spec.markov r
  have mp : MemLp (⇑p) 2 (relativeUniform k b) := p.memLp_top.mono_exponent (by simp)
  have act := spec.salezAction hk hb p mp r
  have rev := salez_symmetric_density (S := fun s => neumannSemigroupL2 hk hb s)
    spec (spec.salezAction hk hb) (neumannSemigroupL2_symmetric hk hb)
    p.continuous.measurable hp mp.coeFn_toLp.symm act
  have eq : P t.toNNReal x = P r ∘ₘ P r x := by
    have sum : r + r = t.toNNReal := by
      rw [← Real.toNNReal_add (half_pos ht).le (half_pos ht).le, add_halves]
    rw [← sum, spec.semigroup _ _ x hx, Kernel.comp_apply]
  rw [full, half, rev] at eq
  have mq : Measurable (salezApply P r p) :=
    p.continuous.stronglyMeasurable.integral_kernel.measurable
  have ae := (withDensity_eq_iff_of_sigmaFinite mf.ennreal_ofReal.aemeasurable
    mq.ennreal_ofReal.aemeasurable).mp eq
  obtain ⟨mem,_⟩ := neumannSemigroupL2_smoothing hk hb (half_pos ht) (mp.toLp p)
  refine ⟨⟨_,mem⟩,EventuallyEq.trans ?_ act⟩
  filter_upwards [ae] with y hy
  have nonneg : 0 ≤ salezApply P r p y := integral_nonneg hp
  simpa only [ENNReal.toReal_ofReal (pos y), ENNReal.toReal_ofReal nonneg]
    using congrArg ENNReal.toReal hy

theorem NeumannSpec.salezL2 (spec : NeumannSpec k b P) {hk : 0 < k} {hb : 0 < b}
    (graph : SalezNeumannGraph hk hb D L) :
    SalezL2 P b D L (fun t => neumannSemigroupL2 hk hb t) where
  action := spec.salezAction hk hb
  symmetric := neumannSemigroupL2_symmetric hk hb
  domain := by
    intro f hf
    obtain ⟨u,hu,hL⟩ := graph f hf
    refine ⟨u, neumannGeneratorL2 hk hb u, hu, hL, ?_⟩
    let T := (neumannSemigroupL2 hk hb).toStronglyContinuousSemigroup
    have eq : T.generator = neumannGeneratorL2 hk hb := neumannSemigroupL2_generator hk hb
    have mem : (u : HeatL2 k b) ∈ T.domain := by
      rw [← T.generator_domain, eq]
      exact u.property
    have app {A B : HeatL2 k b →ₗ.[ℝ] HeatL2 k b} (h : A = B)
        (z : HeatL2 k b) (a : z ∈ A.domain) (b' : z ∈ B.domain) :
        A ⟨z,a⟩ = B ⟨z,b'⟩ := by subst B; rfl
    have der := (T.realOperator_hasDerivWithinAt_zero_iff u
      (neumannGeneratorL2 hk hb u)).mpr ⟨mem,app eq _ _ u.property⟩
    simpa only [T, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] using der

theorem SalezNeumannGraph.form {hk : 0 < k} {hb : 0 < b}
    (graph : SalezNeumannGraph hk hb D L) (f : V k → ℝ) (hf : f ∈ D) :
    ∃ g, HeatSobolev b f g ∧
      (∫ y, f y * L f y ∂relativeUniform k b) = -(∫ y, ‖g y‖^2 ∂relativeUniform k b) := by
  obtain ⟨⟨u,hu⟩,ef,el⟩ := graph f hf
  obtain ⟨z,hz⟩ : u ∈ (neumannResolventL2 k b).range := hu
  subst u
  let w := neumannResolventPair k b z
  have ef' : f =ᵐ[relativeUniform k b] w.fst := ef
  let a := neumannLaplacianL2 hk hb ⟨neumannResolventL2 k b z, ⟨z,rfl⟩⟩
  have el' : L f =ᵐ[relativeUniform k b] a := el
  refine ⟨w.snd,?_,?_⟩
  · have fi := (Lp.memLp w.fst).ae_eq ef'.symm
    apply (neumannGraph_mem_iff_heatSobolev hk hb fi (Lp.memLp w.snd)).mp
    have eq : fi.toLp f = w.fst := Lp.ext (fi.coeFn_toLp.trans ef')
    change WithLp.toLp 2 (fi.toLp f,(Lp.memLp w.snd).toLp w.snd) ∈ neumannGraph k b
    rw [eq,Lp.toLp_coeFn]
    exact neumannResolventPair_mem z
  · have form : ⟪a, w.fst⟫_ℝ = -⟪w.snd,w.snd⟫_ℝ :=
      neumannLaplacianL2_form hk hb z (neumannResolventPair_mem z)
    rw [L2.inner_def, L2.inner_def] at form
    refine Eq.trans ?_ (form.trans ?_)
    · apply integral_congr_ae
      filter_upwards [ef',el'] with y ey ly
      simp [ey,ly]
    · simp only [real_inner_self_eq_norm_sq]

/-- Ticket 37 may supply the smooth inequality from ticket 12 directly.
The generator and the heat flow are those of the same Neumann graph. -/
theorem SalezNeumannGraph.pointWindowBound {hk : 0 < k} {hb : 0 < b}
    (graph : SalezNeumannGraph hk hb D L) (spec : NeumannSpec k b P)
    (hc : 0 < C) (core : SalezCore P b D L)
    (pi : ∀ u v, SmoothGradient u v →
      (∫ x, (u x - ∫ y, u y ∂relativeUniform k b)^2 ∂relativeUniform k b) ≤
        C * ∫ x, ‖v x‖^2 ∂relativeUniform k b)
    (data : ∀ x ∈ relativeBody k b, ∃ g : ℝ → V k → ℝ, ∀ t > 0,
      Measurable (g t) ∧ P t.toNNReal x = (relativeUniform k b).withDensity
        (fun y => ENNReal.ofReal (Real.exp (g t y))) ∧ SalezLog P b D L (g t)) :
    PointWindowBound P b C := by
  exact (spec.salezL2 graph).pointWindowBound spec hk hb hc core graph.form pi data

namespace SalezOrbit

variable (hk : 0 < k) (hb : 0 < b)

private def retract (hk : 0 < k) (hb : 0 < b) : V k → V k :=
  Skorokhod.project (K := relativeBody k b)
    ⟨0,interior_subset (zero_mem_interior_relativeBody hk hb)⟩
    (compact_relativeBody k b).isComplete (convex_relativeBody k b)

private theorem inside (x : V k) : retract hk hb x ∈ relativeBody k b :=
  Skorokhod.project_mem _ _ _ x

private theorem fixed {x : V k} (hx : x ∈ relativeBody k b) : retract hk hb x = x :=
  Skorokhod.project_eq_self _ _ _ hx

private theorem retract_cont : Continuous (retract hk hb) :=
  (Skorokhod.project_lipschitz _ _ _).continuous

/-- Extend by the same nearest-point projection at every time. -/
private def lift (f : V k → ℝ) (hf : ContinuousOn f (relativeBody k b)) :
    BoundedContinuousFunction (V k) ℝ :=
  ⟨⟨f ∘ retract hk hb, hf.comp_continuous (retract_cont hk hb) (inside hk hb)⟩, by
    obtain ⟨M,hM⟩ := (compact_relativeBody k b).exists_bound_of_continuousOn hf
    refine ⟨M+M, fun x y => (dist_le_norm_add_norm _ _).trans ?_⟩
    exact add_le_add (hM _ (inside hk hb x)) (hM _ (inside hk hb y))⟩

private theorem lift_eq {f : V k → ℝ} (hf : ContinuousOn f (relativeBody k b)) :
    EqOn (lift hk hb f hf) f (relativeBody k b) := by
  intro x hx
  exact congrArg f (fixed hk hb hx)

variable (spec : NeumannSpec k b P)

include spec in
private theorem spatial (r : ℝ≥0) (f : BoundedContinuousFunction (V k) ℝ) :
    ContinuousOn (salezApply P r f) (relativeBody k b) := by
  have h := (spec.weak f).spatial r r.property
  rw [Real.toNNReal_coe] at h
  exact h

private def heat (r : ℝ≥0) :
    BoundedContinuousFunction (V k) ℝ →ₗ[ℝ] BoundedContinuousFunction (V k) ℝ where
  toFun p := lift hk hb _ (spatial spec r p)
  map_add' p q := by
    have := spec.markov r
    ext x
    exact integral_add (p.integrable _) (q.integrable _)
  map_smul' c p := by
    ext x
    exact integral_const_mul c (⇑p)

private theorem heat_apply (r : ℝ≥0) (p : BoundedContinuousFunction (V k) ℝ) (x : V k) :
    heat hk hb spec r p x = salezApply P r p (retract hk hb x) := rfl

private theorem heat_eq (r : ℝ≥0) (p : BoundedContinuousFunction (V k) ℝ) :
    EqOn (heat hk hb spec r p) (salezApply P r p) (relativeBody k b) :=
  lift_eq hk hb (spatial spec r p)

private theorem heat_add (r s : ℝ≥0) (p : BoundedContinuousFunction (V k) ℝ) :
    heat hk hb spec r (heat hk hb spec s p) = heat hk hb spec (r+s) p := by
  have := spec.markov r
  have := spec.markov s
  ext x
  have hx := inside hk hb x
  have hi := p.integrable ((P s ∘ₖ P r) (retract hk hb x))
  rw [heat_apply, heat_apply]
  unfold salezApply
  rw [spec.semigroup _ _ _ hx, Kernel.integral_comp hi]
  apply integral_congr_ae
  exact (show ∀ᵐ y ∂P r (retract hk hb x), y ∈ relativeBody k b from
    spec.supported _ _ hx).mono (heat_eq hk hb spec s p)

private def embed : BoundedContinuousFunction (V k) ℝ →L[ℝ] HeatL2 k b := by
  have := relativeUniform_prob hk hb
  exact BoundedContinuousFunction.toLp 2 (relativeUniform k b) ℝ

private theorem embed_coe (p : BoundedContinuousFunction (V k) ℝ) :
    embed hk hb p =ᵐ[relativeUniform k b] p := by
  have := relativeUniform_prob hk hb
  exact BoundedContinuousFunction.coeFn_toLp 2 (relativeUniform k b) ℝ p

private theorem support : ∀ᵐ y ∂relativeUniform k b, y ∈ relativeBody k b :=
  Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _

private theorem heat_embed (r : ℝ≥0) (p : BoundedContinuousFunction (V k) ℝ) :
    embed hk hb (heat hk hb spec r p) = neumannSemigroupL2 hk hb r (embed hk hb p) := by
  have := relativeUniform_prob hk hb
  have hp : MemLp (⇑p) 2 (relativeUniform k b) := p.memLp_top.mono_exponent (by simp)
  have id : embed hk hb p = hp.toLp p :=
    Lp.ext ((embed_coe hk hb p).trans hp.coeFn_toLp.symm)
  rw [id]
  apply Lp.ext
  refine (embed_coe hk hb _).trans (EventuallyEq.trans ?_ (spec.salezAction hk hb p hp r))
  exact support.mono (heat_eq hk hb spec r p)

private theorem smooth_bound (har : DimensionFreeHarnack b P) {r : ℝ≥0} (hr : 0 < r) :
    ∃ M : ℝ, ∀ p, ‖heat hk hb spec r p‖ ≤ M * ‖embed hk hb p‖ := by
  let ν := relativeUniform k b
  have := relativeUniform_prob hk hb
  have := spec.markov r
  let K := Real.exp (2 * Metric.diam (relativeBody k b)^2 / (4 * (2-1) * (r:ℝ)))
  have kp : 0 < K := Real.exp_pos _
  refine ⟨Real.sqrt K, fun p => (BoundedContinuousFunction.norm_le (by positivity)).mpr ?_⟩
  intro x
  let z := retract hk hb x
  have hz := inside hk hb x
  have sq : Integrable (fun y => p y ^ 2) ν :=
    (show MemLp (⇑p) 2 ν from p.memLp_top.mono_exponent (by simp)).integrable_sq
  have hi : Integrable (fun y => p y ^ 2) ((P r ∘ₖ Kernel.const Unit ν) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, spec.stationary hk hb]
    exact sq
  have avg : (∫ y, salezApply P r (fun w => p w ^ 2) y ∂ν) = ‖embed hk hb p‖^2 := by
    have eq := Kernel.integral_comp hi
    rw [← Measure.comp_eq_comp_const_apply, spec.stationary hk hb] at eq
    refine eq.symm.trans ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [embed_coe hk hb p] with y hy
    rw [real_inner_self_eq_norm_sq,hy,Real.norm_eq_abs,sq_abs]
  have le : ‖salezApply P r p z‖^2 ≤ K * ‖embed hk hb p‖^2 := by
    rw [← avg, ← integral_const_mul]
    have ri : Integrable (fun y => salezApply P r (fun w => p w ^ 2) y) ν := hi.integral_comp
    refine le_trans (le_of_eq (show ‖salezApply P r p z‖^2 =
        ∫ _ : V k, ‖salezApply P r p z‖^2 ∂ν by simp [ν]))
      (integral_mono_ae (integrable_const _) (ri.const_mul K) ?_)
    filter_upwards [support (k := k) (b := b)] with y hy
    have hh := har r hr 2 (by norm_num) z hz y hy (fun w => |p w|)
      p.continuous.norm.measurable (fun _ => abs_nonneg _) ⟨‖p‖, fun w => p.norm_coe_le_norm w⟩
    simp only [Real.rpow_two, sq_abs] at hh
    have ab := norm_integral_le_integral_norm (μ := P r z) (fun w => p w)
    simp only [Real.norm_eq_abs] at ab
    have ck : Real.exp (2 * dist z y ^ 2 / (4 * (2-1) * (r:ℝ))) ≤ K := by
      unfold K
      have dd := Metric.dist_le_diam_of_mem (compact_relativeBody k b).isBounded hz hy
      gcongr
    change ‖salezApply P r p z‖ ^ 2 ≤ K * (∫ w, p w ^ 2 ∂P r y)
    rw [mul_comm K, Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ab 2).trans
      (hh.trans (mul_le_mul_of_nonneg_left ck (integral_nonneg fun _ => sq_nonneg _)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt kp.le]
  exact le

private theorem smoothing (har : DimensionFreeHarnack b P) {r : ℝ≥0} (hr : 0 < r) :
    ∃ A : HeatL2 k b →L[ℝ] BoundedContinuousFunction (V k) ℝ,
      ∀ p, A (embed hk hb p) = heat hk hb spec r p := by
  have := relativeUniform_prob hk hb
  have dense : DenseRange (embed hk hb).toLinearMap :=
    BoundedContinuousFunction.toLp_denseRange ℝ (relativeUniform k b) ℝ (by simp)
  exact ⟨(heat hk hb spec r).extendOfNorm (embed hk hb).toLinearMap,
    LinearMap.extendOfNorm_eq dense (smooth_bound hk hb spec har hr)⟩

include spec hk hb in
/-- Upgrade the L² displacement estimate to every starting point using
the continuous representative and full support on the body. -/
theorem displacement (r : ℝ≥0) {x : V k} (hx : x ∈ relativeBody k b) :
    (∫ y, dist y x ^ 2 ∂P r x) ≤ 2 * d k * (r : ℝ) := by
  have := relativeUniform_prob hk hb
  let q : V k → ℝ := fun y => ‖y - x‖^2
  have qc : Continuous q := by unfold q; fun_prop
  let p := lift hk hb q qc.continuousOn
  have pq : EqOn p q (relativeBody k b) := lift_eq hk hb _
  have hp : MemLp (⇑p) 2 (relativeUniform k b) := p.memLp_top.mono_exponent (by simp)
  have ae : (⇑p) =ᵐ[relativeUniform k b] q := support.mono pq
  have hq := hp.ae_eq ae
  have eq : hp.toLp p = hq.toLp q :=
    Lp.ext (hp.coeFn_toLp.trans (ae.trans hq.coeFn_toLp.symm))
  have act := spec.salezAction hk hb p hp r
  rw [eq] at act
  let F := salezApply P r p
  let G := fun y => q y + 2 * d k * (r:ℝ)
  have fc : ContinuousOn F (relativeBody k b) := spatial spec r p
  have gc : Continuous G := qc.add continuous_const
  have mn : (fun y => min (F y) (G y)) =ᵐ[relativeUniform k b] F := by
    filter_upwards [act, neumannSemigroupL2_dist_sq_le hk hb hx r hq] with y he h
    exact min_eq_left (he.le.trans h)
  have point := relativeUniform_eqOn_of_ae_eq hk hb (fc.inf gc.continuousOn) fc mn hx
  have le : F x ≤ G x := inf_eq_left.mp point
  have value : (∫ y, dist y x ^ 2 ∂P r x) = F x := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ y ∂P r x, y ∈ relativeBody k b from spec.supported r x hx] with y hy
    rw [dist_eq_norm, pq hy]
  rw [value]
  simpa [G,q] using le

private theorem heat_zero (p : BoundedContinuousFunction (V k) ℝ) :
    ContinuousAt (fun t : ℝ => heat hk hb spec t.toNNReal p) 0 := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,modulus⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_relativeBody k b).uniformContinuousOn_of_continuous p.continuous.continuousOn)
    (ε/3) (by positivity)
  let M := 2*‖p‖/δ^2
  have mp : 0 ≤ M := by unfold M; positivity
  have close : ∀ᶠ t : ℝ in 𝓝 0, M * (2 * d k * (t.toNNReal : ℝ)) < ε/3 :=
    (show Continuous (fun t : ℝ => M * (2 * d k * (t.toNNReal : ℝ))) by
      fun_prop).continuousAt.eventually (gt_mem_nhds (by simp; positivity))
  filter_upwards [close] with t ht
  have := spec.markov t.toNNReal
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le
    (show (0:ℝ) ≤ ε/3 + M * (2 * d k * (t.toNNReal : ℝ)) by positivity)).mpr ?_) (by linarith)
  intro z
  let x := retract hk hb z
  have hx := inside hk hb z
  let μ := P t.toNNReal x
  have prob : IsProbabilityMeasure μ := by unfold μ; infer_instance
  rw [heat_apply, heat_apply, Real.toNNReal_zero, salezApply, salezApply, spec.zero _ hx,
    integral_dirac, dist_eq_norm]
  have supp : ∀ᵐ y ∂μ, y ∈ relativeBody k b := spec.supported _ _ hx
  have di : Integrable (fun y => dist y x ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) (Metric.diam (relativeBody k b)^2) ?_
    filter_upwards [supp] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ dist_nonneg
      (Metric.dist_le_diam_of_mem (compact_relativeBody k b).isBounded hy hx) 2
  have pi : Integrable (fun y => p y - p x) μ :=
    (p.integrable μ).sub (integrable_const _)
  have main : ‖∫ y, p y - p x ∂μ‖ ≤ ∫ y, ε/3 + M * dist y x ^ 2 ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae pi.norm
      ((integrable_const _).add (di.const_mul _)) ?_)
    filter_upwards [supp] with y hy
    change ‖p y - p x‖ ≤ ε/3 + M * dist y x ^ 2
    rw [← dist_eq_norm]
    rcases lt_or_ge (dist y x) δ with h|h
    · exact (modulus y hy x hx h).le.trans (le_add_of_nonneg_right (by positivity))
    have large : 2*‖p‖ ≤ M * dist y x ^ 2 := by
      unfold M
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < δ^2)]
      gcongr
    exact (dist_le_norm_add_norm _ _).trans (by
      linarith [p.norm_coe_le_norm y,p.norm_coe_le_norm x])
  have dc : Integrable (fun y => M * dist y x ^ 2) μ := di.const_mul M
  rw [integral_sub (p.integrable μ) (integrable_const _),
    integral_add (integrable_const _) dc, integral_const_mul, integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at main
  exact main.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (displacement hk hb spec t.toNNReal hx) mp))

private theorem heat_derivative (har : DimensionFreeHarnack b P)
    (p : BoundedContinuousFunction (V k) ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ v, HasDerivAt (fun s : ℝ => heat hk hb spec s.toNNReal p) v t := by
  let a := t/2
  have ha : 0 < a := half_pos ht
  have at' : a < t := half_lt_self ht
  obtain ⟨A,ext⟩ := smoothing hk hb spec har (Real.toNNReal_pos.mpr ha)
  obtain ⟨mem,_⟩ := neumannSemigroupL2_smoothing hk hb (sub_pos.mpr at') (embed hk hb p)
  have der := neumannSemigroupL2_hasDerivAt hk hb (sub_pos.mpr at') (embed hk hb p) mem
  have d := A.hasFDerivAt.comp_hasDerivAt t (der.comp_sub_const t a)
  refine ⟨_,d.congr_of_eventuallyEq ?_⟩
  filter_upwards [lt_mem_nhds at'] with s hs
  change heat hk hb spec s.toNNReal p =
    A (neumannSemigroupL2 hk hb (s-a).toNNReal (embed hk hb p))
  rw [← heat_embed hk hb spec, ext, heat_add, ← Real.toNNReal_add ha.le
    (sub_nonneg.mpr hs.le), add_sub_cancel]

private theorem heat_continuous (har : DimensionFreeHarnack b P)
    (p : BoundedContinuousFunction (V k) ℝ) :
    Continuous (fun s : ℝ => heat hk hb spec s.toNNReal p) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · refine (continuousAt_const (y := heat hk hb spec 0 p)).congr ?_
    filter_upwards [gt_mem_nhds hs] with t ht
    rw [Real.toNNReal_of_nonpos ht.le]
  · exact heat_zero hk hb spec p
  · obtain ⟨_,d⟩ := heat_derivative hk hb spec har p hs
    exact d.continuousAt

include spec hk hb in
/-- A half-step L² estimate gives differentiability in the uniform norm.
Equality with the selected generator is only asserted in normalized volume. -/
theorem regular (har : DimensionFreeHarnack b P) (graph : SalezNeumannGraph hk hb D L)
    {f : V k → ℝ} (cf : ContinuousOn f (relativeBody k b))
    (dom : ∀ r : ℝ≥0, 0 < r → salezApply P r f ∈ D) :
    ∃ U : ℝ → BoundedContinuousFunction (V k) ℝ,
      Continuous U ∧ (∀ r : ℝ, EqOn (U r) (salezApply P r.toNNReal f) (relativeBody k b)) ∧
      ∀ r > 0, ∃ v : BoundedContinuousFunction (V k) ℝ, HasDerivAt U v r ∧
        v =ᵐ[relativeUniform k b] L (salezApply P r.toNNReal f) := by
  let p := lift hk hb f cf
  let U := fun s : ℝ => heat hk hb spec s.toNNReal p
  have rep (s : ℝ) : EqOn (U s) (salezApply P s.toNNReal f) (relativeBody k b) := by
    intro x hx
    refine (heat_eq hk hb spec s.toNNReal p hx).trans (integral_congr_ae ?_)
    exact (show ∀ᵐ y ∂P s.toNNReal x, y ∈ relativeBody k b from
      spec.supported _ _ hx).mono (lift_eq hk hb cf)
  refine ⟨U, heat_continuous hk hb spec har p,rep,?_⟩
  intro t ht
  obtain ⟨v,dv⟩ := heat_derivative hk hb spec har p ht
  refine ⟨v,dv,?_⟩
  let J := embed hk hb
  obtain ⟨w,hw,hl⟩ := graph _ (dom _ (Real.toNNReal_pos.mpr ht))
  have heq (r : ℝ) : J (U r) = neumannSemigroupL2 hk hb r.toNNReal (J p) :=
    heat_embed hk hb spec _ p
  have ew : neumannSemigroupL2 hk hb t.toNNReal (J p) = (w : HeatL2 k b) := by
    rw [← heq]
    apply Lp.ext
    exact (embed_coe hk hb _).trans (EventuallyEq.trans (support.mono (rep t)) hw)
  have mem : neumannSemigroupL2 hk hb t.toNNReal (J p) ∈ (neumannGeneratorL2 hk hb).domain :=
    ew.symm ▸ w.property
  have d := neumannSemigroupL2_hasDerivAt hk hb ht (J p) mem
  have dj : HasDerivAt (fun r => J (U r)) (J v) t :=
    J.hasFDerivAt.comp_hasDerivAt t dv
  simp_rw [heq] at dj
  have id : J v = neumannGeneratorL2 hk hb w :=
    (dj.unique d).trans (congrArg (neumannGeneratorL2 hk hb) (Subtype.ext ew))
  have ev : J v =ᵐ[relativeUniform k b] v := embed_coe hk hb v
  rw [id] at ev
  exact ev.symm.trans hl.symm


private theorem pairing (p q : BoundedContinuousFunction (V k) ℝ) :
    ⟪embed hk hb p,embed hk hb q⟫_ℝ = ∫ y, p y * q y ∂relativeUniform k b := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_coe hk hb p,embed_coe hk hb q] with y hy he
  simp [hy,he,mul_comm]

include spec hk hb in
/-- Represent the evaluation at time r by its Riesz vector, then smooth
the vector for another r units of time. -/
theorem density (har : DimensionFreeHarnack b P) {x : V k} (hx : x ∈ relativeBody k b)
    {t : ℝ} (ht : 0 < t) :
    ∃ p : BoundedContinuousFunction (V k) ℝ, (∀ y, 0 ≤ p y) ∧
      ∀ q : BoundedContinuousFunction (V k) ℝ,
        salezApply P t.toNNReal q x = ∫ y, p y * q y ∂relativeUniform k b := by
  have := relativeUniform_prob hk hb
  have := spec.markov t.toNNReal
  let r := (t/2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos ht)
  have add : r+r = t.toNNReal := by
    rw [← Real.toNNReal_add (half_pos ht).le (half_pos ht).le, add_halves]
  obtain ⟨A,ext⟩ := smoothing hk hb spec har hr
  let J := embed hk hb
  let E : BoundedContinuousFunction (V k) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  let u := (InnerProductSpace.toDual ℝ (HeatL2 k b)).symm (E.comp A)
  let p := A u
  have dense : DenseRange J := BoundedContinuousFunction.toLp_denseRange ℝ
    (relativeUniform k b) ℝ (by simp)
  have agree (w : HeatL2 k b) : J (A w) = neumannSemigroupL2 hk hb r w := by
    refine dense.induction_on w (isClosed_eq (J.continuous.comp A.continuous)
      (neumannSemigroupL2 hk hb r).continuous) ?_
    intro q
    change J (A (embed hk hb q)) = _
    rw [ext]
    exact heat_embed hk hb spec r q
  have test (q : BoundedContinuousFunction (V k) ℝ) :
      salezApply P t.toNNReal q x = ∫ y, p y * q y ∂relativeUniform k b := by
    rw [← pairing hk hb]
    change _ = ⟪J (A u),J q⟫_ℝ
    rw [agree,neumannSemigroupL2_symmetric,InnerProductSpace.toDual_symm_apply]
    change _ = A (neumannSemigroupL2 hk hb r (embed hk hb q)) x
    rw [← heat_embed hk hb spec, ext, heat_add, add]
    exact (heat_eq hk hb spec _ q hx).symm
  let q := lift hk hb (fun y => min (p y) 0) (p.continuous.inf continuous_const).continuousOn
  have eq (y : V k) (hy : y ∈ relativeBody k b) : q y = min (p y) 0 :=
    lift_eq hk hb _ hy
  have neg : salezApply P t.toNNReal q x ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [show ∀ᵐ y ∂P t.toNNReal x, y ∈ relativeBody k b from
      spec.supported _ _ hx] with y hy
    exact (eq y hy).le.trans (min_le_right _ _)
  rw [test q, ← pairing hk hb] at neg
  have same : ⟪J p,J q⟫_ℝ = ⟪J q,J q⟫_ℝ := by
    rw [pairing hk hb, pairing hk hb]
    apply integral_congr_ae
    filter_upwards [support (k := k) (b := b)] with y hy
    rw [eq y hy]
    rcases le_total (p y) 0 with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,mul_zero,mul_zero]
  rw [same,real_inner_self_eq_norm_sq] at neg
  have zero : J q = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (J q)])
  have ae : (⇑q) =ᵐ[relativeUniform k b] fun _ => 0 := by
    have h : J q =ᵐ[relativeUniform k b] q := embed_coe hk hb q
    rw [zero] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 _)
  have nonneg (y : V k) (hy : y ∈ relativeBody k b) : 0 ≤ p y := by
    have e := relativeUniform_eqOn_of_ae_eq hk hb q.continuous.continuousOn
      continuousOn_const ae hy
    exact (show 0 = min (p y) 0 from e.symm.trans (eq y hy)).le.trans (min_le_left _ _)
  let p' := lift hk hb p p.continuous.continuousOn
  refine ⟨p',fun y => nonneg _ (inside hk hb y),fun f => (test f).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [support (k := k) (b := b)] with y hy
  exact congrArg (fun a : ℝ => a * f y) (lift_eq hk hb p.continuous.continuousOn hy).symm

private theorem shifted_bound {a b M d R c : ℝ} (hd : 0 < d) (dr : d ≤ R)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (am : a ≤ M)
    (h : (1+d*a)^2 ≤ (1+2*d*b+d^2*M^2)*Real.exp (c*d^2)) :
    a-b ≤ ((M^2 + c*(1+2*R*M))/2)*d := by
  have first : (1+2*d*a)*(1-c*d^2) ≤ 1+2*d*b+d^2*M^2 := by
    calc
      _ ≤ (1+d*a)^2 * Real.exp (-(c*d^2)) := by
        have le : 1-c*d^2 ≤ Real.exp (-(c*d^2)) := by
          linarith [Real.add_one_le_exp (-(c*d^2))]
        exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 1+2*d*a)).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (d*a)]) (Real.exp_pos _).le)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(c*d^2))).le
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hh
  have large : 1+2*d*a ≤ 1+2*R*M := by gcongr; linarith
  apply le_of_mul_le_mul_left _ hd
  linarith only [first,mul_le_mul_of_nonneg_left large (show 0 ≤ c*d^2 by positivity)]

include spec in
/-- Test Harnack on 1 + dist(x,y) p. The shift reduces the loss in the
comparison to second order before dividing by the distance. -/
theorem lipschitz_nonneg (har : DimensionFreeHarnack b P)
    {r : ℝ≥0} (hr : 0 < r) (p : BoundedContinuousFunction (V k) ℝ) (hp : ∀ y, 0 ≤ p y) :
    ∃ K : ℝ≥0, LipschitzOnWith K (salezApply P r p) (relativeBody k b) := by
  have := spec.markov r
  let M := ‖p‖
  let R := Metric.diam (relativeBody k b)
  let c := 2/(4*(2-1)*(r:ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hm : 0 ≤ M := norm_nonneg _
  have hR : 0 ≤ R := Metric.diam_nonneg
  let K : ℝ≥0 := ⟨(M^2+c*(1+2*R*M))/2, by positivity⟩
  have step (x : V k) (hx : x ∈ relativeBody k b) (y : V k) (hy : y ∈ relativeBody k b) :
      salezApply P r p x - salezApply P r p y ≤ K * dist x y := by
    by_cases eq : x = y
    · simp [eq]
    let d := dist x y
    have hd : 0 < d := dist_pos.mpr eq
    have ha : 0 ≤ salezApply P r p x := integral_nonneg hp
    have am : salezApply P r p x ≤ M := by
      have le := norm_integral_le_of_norm_le_const (μ := P r x) (f := ⇑p)
        (ae_of_all _ p.norm_coe_le_norm)
      rw [probReal_univ,mul_one] at le
      exact (le_abs_self _).trans le
    apply shifted_bound hd (Metric.dist_le_diam_of_mem
      (compact_relativeBody k b).isBounded hx hy) hc ha am
    let F := fun z => 1+d*p z
    have hh := har r hr 2 (by norm_num) x hx y hy F
      (measurable_const.add (measurable_const.mul p.continuous.measurable))
      (fun z => add_nonneg zero_le_one (mul_nonneg hd.le (hp z)))
      ⟨1+d*M,fun z => add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (p.apply_le_norm z) hd.le)⟩
    have hF : (∫ z, F z ∂P r x) = 1+d*salezApply P r p x := by
      unfold F salezApply
      rw [integral_add (integrable_const _) ((p.integrable _).const_mul d),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    have h2 : (∫ z, F z ^ 2 ∂P r y) ≤ 1 + 2*d*salezApply P r p y + d^2*M^2 := by
      have i : Integrable (fun z => 1 + 2*d*p z) (P r y) :=
        (integrable_const _).add ((p.integrable _).const_mul _)
      have j : Integrable (fun z => F z ^ 2) (P r y) := by
        have m : MemLp (⇑p) 2 (P r y) := p.memLp_top.mono_exponent (by simp)
        exact ((memLp_const (1:ℝ)).add (m.const_mul d)).integrable_sq
      have le : (∫ z, F z ^ 2 ∂P r y) ≤ ∫ z, 1+2*d*p z+d^2*M^2 ∂P r y := by
        refine integral_mono j (i.add (integrable_const _)) (fun z => ?_)
        change (1+d*p z)^2 ≤ 1+2*d*p z+d^2*M^2
        nlinarith only [mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hp z) (p.apply_le_norm z) 2) (sq_nonneg d)]
      rw [integral_add i (integrable_const _),
        integral_add (integrable_const _) ((p.integrable _).const_mul _),
        integral_const_mul, integral_const, integral_const, probReal_univ,one_smul,one_smul] at le
      exact le
    simp only [Real.rpow_two,sq_abs,hF] at hh
    have e : c*d^2 = 2*dist x y ^ 2 / (4*(2-1)*(r:ℝ)) := by
      unfold c d
      rw [div_mul_eq_mul_div]
    rw [e]
    exact hh.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [step y hy x hx,dist_comm x y,
    congrArg (fun a : ℝ => (K:ℝ)*a) (dist_comm y x)],step x hx y hy⟩

include spec hk hb in
private theorem law {x : V k} {t : ℝ≥0}
    {p : BoundedContinuousFunction (V k) ℝ} (hp : ∀ y, 0 ≤ p y)
    (test : ∀ q : BoundedContinuousFunction (V k) ℝ,
      salezApply P t q x = ∫ y, p y * q y ∂relativeUniform k b) :
    P t x = (relativeUniform k b).withDensity (fun y => ENNReal.ofReal (p y)) := by
  have := relativeUniform_prob hk hb
  have := spec.markov t
  have fi := p.integrable (relativeUniform k b)
  have := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable fi.aestronglyMeasurable (ae_of_all _ hp)).mpr fi)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro q
  rw [integral_withDensity_eq_integral_toReal_smul p.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
  exact test q

include spec hk hb in
/-- The second half step is strictly positive everywhere by Harnack.
Compactness gives a single positive lower bound for each fixed time
and start. The same density belongs to the Neumann generator domain. -/
theorem positiveDensity (har : DimensionFreeHarnack b P) {x : V k} (hx : x ∈ relativeBody k b)
    {t : ℝ} (ht : 0 < t) :
    ∃ q : BoundedContinuousFunction (V k) ℝ,
      (∃ c > 0, ∀ y, c ≤ q y) ∧ (∃ K : ℝ≥0, LipschitzOnWith K q (relativeBody k b)) ∧
      P t.toNNReal x = (relativeUniform k b).withDensity (fun y => ENNReal.ofReal (q y)) ∧
      ∃ u : (neumannGeneratorL2 hk hb).domain, (⇑q) =ᵐ[relativeUniform k b] (u : HeatL2 k b) := by
  have := relativeUniform_prob hk hb
  let r := (t/2).toNNReal
  have hr := Real.toNNReal_pos.mpr (half_pos ht)
  have := spec.markov r
  have := spec.markov t.toNNReal
  have add : r+r = t.toNNReal := by
    rw [← Real.toNNReal_add (half_pos ht).le (half_pos ht).le, add_halves]
  obtain ⟨p,hp,test⟩ := density hk hb spec har hx (half_pos ht)
  let q := heat hk hb spec r p
  have test' (f : BoundedContinuousFunction (V k) ℝ) :
      salezApply P t.toNNReal f x = ∫ y, q y * f y ∂relativeUniform k b := by
    rw [← pairing hk hb]
    unfold q
    rw [heat_embed, neumannSemigroupL2_symmetric, ← heat_embed hk hb spec r f, pairing, ← test,
      ← heat_eq hk hb spec r (heat hk hb spec r f) hx, heat_add, add]
    exact (heat_eq hk hb spec _ _ hx).symm
  have mass : (∫ y, q y ∂relativeUniform k b) = 1 := by
    have m := test' (BoundedContinuousFunction.const (V k) (1 : ℝ))
    simpa [salezApply, BoundedContinuousFunction.const_apply] using m.symm
  have pos (y : V k) (hy : y ∈ relativeBody k b) : 0 < salezApply P r p y := by
    by_contra! bad
    have zero : (∫ z, p z ∂P r y) = 0 := le_antisymm bad (integral_nonneg hp)
    have ae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ hp) (p.integrable (P r y))).mp zero
    have sq : (∫ z, p z^2 ∂P r y) = 0 := by
      rw [← integral_zero (μ := P r y) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [ae] with z hz
      simp [hz]
    have all : (⇑q) =ᵐ[relativeUniform k b] fun _ => 0 := by
      filter_upwards [support (k := k) (b := b)] with z hz
      have hh := har r hr 2 (by norm_num) z hz y hy p p.continuous.measurable hp
        ⟨‖p‖,fun w => p.apply_le_norm w⟩
      simp only [Real.rpow_two, sq, zero_mul, sq_abs] at hh
      change heat hk hb spec r p z = 0
      rw [heat_eq hk hb spec r p hz]
      unfold salezApply
      nlinarith [sq_nonneg (∫ w, p w ∂P r z)]
    rw [integral_congr_ae all, integral_zero] at mass
    norm_num at mass
  obtain ⟨c,hc,low⟩ := (compact_relativeBody k b).exists_forall_le'
    (spatial spec r p) pos
  have lower (y : V k) : c ≤ q y := low _ (inside hk hb y)
  have nonneg (y : V k) := hc.le.trans (lower y)
  have full := law hk hb spec nonneg test'
  obtain ⟨K,hK⟩ := lipschitz_nonneg spec har hr p hp
  have lip : LipschitzOnWith K q (relativeBody k b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [show q y = _ from heat_eq hk hb spec r p hy,show q z = _ from heat_eq hk hb spec r p hz]
    exact hK.dist_le_mul y hy z hz
  exact ⟨q,⟨c,hc,lower⟩,⟨K,lip⟩,full,spec.salezDensityDomain hk hb hx ht p hp
    (law hk hb spec hp test) q.continuous.measurable nonneg full⟩

include spec in
theorem lipschitz (har : DimensionFreeHarnack b P) {r : ℝ≥0} (hr : 0 < r)
    (p : BoundedContinuousFunction (V k) ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (salezApply P r p) (relativeBody k b) := by
  have := spec.markov r
  let q := p + BoundedContinuousFunction.const (V k) ‖p‖
  have hp (y : V k) : 0 ≤ q y := by
    change 0 ≤ p y + ‖p‖
    linarith [p.neg_norm_le_apply y]
  obtain ⟨K,hl⟩ := lipschitz_nonneg spec har hr q hp
  have val (x) : salezApply P r q x = salezApply P r p x + ‖p‖ := by
    change (∫ y, p y + ‖p‖ ∂P r x) = _
    rw [integral_add (p.integrable _) (integrable_const _), integral_const, probReal_univ,one_smul]
    rfl
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have bound := hl.dist_le_mul x hx y hy
  rwa [val,val,dist_add_right] at bound

end SalezOrbit -- spatial regularity

namespace Salez

variable (hk : 0 < k) (hb : 0 < b)

/-- The representatives used for the spatial calculus are Lipschitz on
the body and belong to the L² Neumann generator domain. -/
def tests : Set (V k → ℝ) :=
  {f | (∃ K : ℝ≥0, LipschitzOnWith K f (relativeBody k b)) ∧
    ∃ u : (neumannGeneratorL2 hk hb).domain, f =ᵐ[relativeUniform k b] (u : HeatL2 k b)}

open Classical in
def laplacian (f : V k → ℝ) : V k → ℝ :=
  if h : f ∈ tests hk hb then
    neumannGeneratorL2 hk hb (Classical.choose h.2)
  else 0

theorem graph : SalezNeumannGraph hk hb (tests hk hb) (laplacian hk hb) := by
  classical
  intro f hf
  refine ⟨Classical.choose hf.2,Classical.choose_spec hf.2,?_⟩
  rw [laplacian,dite_eq_left hf]

variable {hk hb}

theorem orbit_mem (spec : NeumannSpec k b P) (har : DimensionFreeHarnack b P)
    {f : V k → ℝ} (hf : f ∈ tests hk hb) (r : ℝ≥0) :
    salezApply P r f ∈ tests hk hb := by
  obtain ⟨⟨K,hK⟩,u,hu⟩ := hf
  let p := SalezOrbit.lift hk hb f hK.continuousOn
  have eq : EqOn p f (relativeBody k b) := SalezOrbit.lift_eq hk hb _
  have act : EqOn (salezApply P r p) (salezApply P r f) (relativeBody k b) := by
    intro x hx
    apply integral_congr_ae
    exact (show ∀ᵐ y ∂P r x, y ∈ relativeBody k b from spec.supported _ _ hx).mono eq
  have support : ∀ᵐ y ∂relativeUniform k b, y ∈ relativeBody k b := SalezOrbit.support
  have ae : (⇑p) =ᵐ[relativeUniform k b] f := support.mono eq
  obtain ⟨w,hw⟩ := spec.salezOrbitDomain hk hb p ⟨u,ae.trans hu⟩ r
  have same : salezApply P r p =ᵐ[relativeUniform k b] salezApply P r f := support.mono act
  refine ⟨?_,w,same.symm.trans hw⟩
  rcases eq_or_lt_of_le (show 0 ≤ r from bot_le) with e|hr
  · subst r
    refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    rw [salezApply,spec.zero _ hx,integral_dirac,salezApply,spec.zero _ hy,integral_dirac]
    exact hK.dist_le_mul x hx y hy
  · obtain ⟨M,hM⟩ := SalezOrbit.lipschitz spec har hr p
    refine ⟨M,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    rw [← act hx,← act hy]
    exact hM.dist_le_mul x hx y hy

variable (hk hb)

/-- A one-variable chain rule near the range of each test. Only the
restriction to the body matters, e.g. for the logarithm. -/
def Chain : Prop :=
  ∀ f ∈ tests hk hb, ∀ Φ dΦ ddΦ : ℝ → ℝ,
    (∀ x ∈ relativeBody k b, HasDerivAt Φ (dΦ (f x)) (f x)) →
    (∀ x ∈ relativeBody k b, HasDerivAt dΦ (ddΦ (f x)) (f x)) →
    ContinuousOn ddΦ (f '' relativeBody k b) →
    (Φ ∘ f) ∈ tests hk hb ∧
    ∀ᵐ y ∂relativeUniform k b, laplacian hk hb (Φ ∘ f) y =
      dΦ (f y) * laplacian hk hb f y + ddΦ (f y) * ‖fderiv ℝ f y‖^2

variable {hk hb}

theorem Chain.square (ch : Chain hk hb) {f : V k → ℝ} (hf : f ∈ tests hk hb) :
    f^2 ∈ tests hk hb ∧
    salezGamma (laplacian hk hb) f =ᵐ[relativeUniform k b] fun y => ‖fderiv ℝ f y‖^2 := by
  have d (x : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*x) x := by
    simpa [pow_two,two_mul] using! (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  obtain ⟨sq,rule⟩ := ch f hf (fun r => r^2) (fun r => 2*r) (fun _ => 2)
    (fun x _ => d _) (fun x _ => by simpa using (hasDerivAt_id' (f x)).const_mul 2)
    continuousOn_const
  refine ⟨sq,?_⟩
  filter_upwards [rule] with y hy
  change laplacian hk hb (f^2) y = 2*f y * laplacian hk hb f y + 2*‖fderiv ℝ f y‖^2 at hy
  rw [salezGamma,hy]
  ring

theorem Chain.log (ch : Chain hk hb) {f : V k → ℝ} (hf : f ∈ tests hk hb)
    (pos : ∀ y, 0 < f y) : (Real.log ∘ f) ∈ tests hk hb := by
  refine (ch f hf Real.log (fun r => r⁻¹) (fun r => -(1/r^2))
    (fun y _ => Real.hasDerivAt_log (pos y).ne') ?_ ?_).1
  · intro y _
    simpa [neg_div] using! ((hasDerivAt_id' (f y)).inv (pos y).ne')
  · exact (continuousOn_const.div (continuousOn_id.pow 2) (by
      rintro _ ⟨y,_,rfl⟩
      exact pow_ne_zero _ (pos y).ne')).neg

theorem Chain.core (ch : Chain hk hb) (spec : NeumannSpec k b P)
    (har : DimensionFreeHarnack b P) :
    SalezCore P b (tests hk hb) (laplacian hk hb) where
  exponential := by
    intro f hf _ c
    have d (x : ℝ) : HasDerivAt (fun r => Real.exp (c*r)) (Real.exp (c*x)*c) x := by
      simpa using ((hasDerivAt_id' x).const_mul c).exp
    obtain ⟨mem,rule⟩ := ch f hf (fun r => Real.exp (c*r))
      (fun r => Real.exp (c*r)*c) (fun r => Real.exp (c*r)*c*c)
      (fun _ _ => d _) (fun _ _ => (d _).mul_const c)
      (by fun_prop)
    refine ⟨mem,?_⟩
    filter_upwards [rule,(ch.square hf).2] with y hy he
    rw [he]
    exact hy.trans (by ring)
  orbit := by
    intro f hf
    exact SalezOrbit.regular hk hb spec har (graph hk hb)
      hf.1.choose_spec.continuousOn (fun r _ => orbit_mem spec har hf r)

/-- Squared gradient contraction on the Lipschitz Neumann domain. -/
def GradientBound (hk : 0 < k) (hb : 0 < b) (P : HeatKernel k) : Prop :=
  ∀ f ∈ tests hk hb, ∀ r : ℝ≥0, 0 < r → ∀ᵐ y ∂relativeUniform k b,
    ‖fderiv ℝ (salezApply P r f) y‖^2 ≤ salezApply P r (fun z => ‖fderiv ℝ f z‖^2) y

theorem Chain.logTest (ch : Chain hk hb) (spec : NeumannSpec k b P)
    (har : DimensionFreeHarnack b P) (grad : GradientBound hk hb P)
    {f : V k → ℝ} (hf : f ∈ tests hk hb) :
    SalezLog P b (tests hk hb) (laplacian hk hb) f := by
  have mem := orbit_mem spec har hf
  refine (spec.salezL2 (graph hk hb)).logOfPositiveCurvature spec ⟨hf,(ch.square hf).1⟩
    (fun r => ⟨mem r,(ch.square (mem r)).1⟩) ?_
  intro r hr
  have support : ∀ᵐ y ∂relativeUniform k b, y ∈ relativeBody k b := SalezOrbit.support
  filter_upwards [support,grad f hf r hr,(ch.square (mem r)).2] with y hy bound eq
  obtain ⟨q,_,_,law,_⟩ := SalezOrbit.positiveDensity hk hb spec har hy
    (show 0 < (r : ℝ) from hr)
  have ac : P r y ≪ relativeUniform k b := by
    rw [Real.toNNReal_coe] at law
    rw [law]
    exact withDensity_absolutelyContinuous _ _
  rw [eq]
  exact bound.trans_eq (integral_congr_ae (ac.ae_le (ch.square hf).2.symm))

/-- No assumptions on point-source densities or time derivatives are
needed once the spatial estimates and the smooth Poincaré inequality hold. -/
theorem pointWindowBound (spec : NeumannSpec k b P)
    (har : DimensionFreeHarnack b P) (ch : Chain hk hb) (grad : GradientBound hk hb P)
    (hc : 0 < C)
    (pi : ∀ u v, SmoothGradient u v →
      (∫ x, (u x - ∫ y, u y ∂relativeUniform k b)^2 ∂relativeUniform k b) ≤
        C * ∫ x, ‖v x‖^2 ∂relativeUniform k b) :
    PointWindowBound P b C := by
  apply (graph hk hb).pointWindowBound spec hc (ch.core spec har) pi
  intro x hx
  have each (t : ℝ) (ht : 0 < t) : ∃ g : V k → ℝ, Measurable g ∧
      P t.toNNReal x = (relativeUniform k b).withDensity
        (fun y => ENNReal.ofReal (Real.exp (g y))) ∧
      SalezLog P b (tests hk hb) (laplacian hk hb) g := by
    obtain ⟨q,⟨c,hc',low⟩,lip,law,dom⟩ := SalezOrbit.positiveDensity hk hb spec har hx ht
    have pos (y) := hc'.trans_le (low y)
    have mem : (⇑q) ∈ tests hk hb := ⟨lip,dom⟩
    refine ⟨Real.log ∘ q,q.continuous.measurable.log,?_,
      ch.logTest spec har grad (ch.log mem pos)⟩
    simpa only [Function.comp_apply,Real.exp_log (pos _)] using law
  choose! g hg using each
  exact ⟨g,hg⟩

end Salez

end BirkhoffMix
