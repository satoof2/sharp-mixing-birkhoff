module
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import BirkhoffMix.Noise
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory ProbabilityTheory Set Filter Real Topology
open scoped ENNReal NNReal NNRat

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The argument B is standard Brownian motion. Evaluating it at twice the grid
time gives the variance rate two convention of the paper. -/
def gridScore (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (a : ℝ≥0) (ω : Ω) :=
  B (a * 2) ω - c * a

def gridMax (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) (ω : Ω) :=
  if h : F.Nonempty then F.sup' h (fun a => gridScore B c a ω) else 0

def gridWin (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) (a : ℝ≥0) : Set Ω :=
  {ω | ∀ b ∈ F, gridScore B c b ω ≤ gridScore B c a ω}

def gridGain (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) :=
  ∫ ω, gridMax B c F ω ∂P

def gridLength (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) :=
  ∑ a ∈ F, (a : ℝ) * P.real (gridWin B c F a)

variable {c : ℝ} {F : Finset ℝ≥0}

omit [MeasurableSpace Ω] in
theorem gridScore_le_max (B : ℝ≥0 → Ω → ℝ) (c : ℝ) {a : ℝ≥0} (ha : a ∈ F) (ω : Ω) :
    gridScore B c a ω ≤ gridMax B c F ω := by
  rw [gridMax, dite_eq_left (show F.Nonempty from ⟨a,ha⟩)]
  exact Finset.le_sup' (fun b => gridScore B c b ω) ha

theorem integrable_gridMax (h : IsBrownianReal B P) (c : ℝ) (F : Finset ℝ≥0) :
    Integrable (gridMax B c F) P := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hi (a : ℝ≥0) : Integrable (gridScore B c a) P :=
    (h.integrable_eval _).sub (integrable_const _)
  induction F using Finset.induction_on with
  | empty => exact integrable_const 0
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [show gridMax B c {a} = gridScore B c a by ext; simp [gridMax]] using hi a
    have he : gridMax B c (insert a s) = gridScore B c a ⊔ gridMax B c s := by
      funext ω
      simp [gridMax, hs, Finset.sup'_insert]
    rw [he]
    exact (hi a).sup ih

theorem grid_no_tie (h : IsBrownianReal B P) (c : ℝ) {a b : ℝ≥0} (hab : a ≠ b) :
    ∀ᵐ ω ∂P, gridScore B c a ω ≠ gridScore B c b ω := by
  have hne : ((a * 2 : ℝ≥0) : ℝ) ≠ ((b * 2 : ℝ≥0) : ℝ) := by
    exact_mod_cast (mul_right_cancel₀ (by norm_num : (2 : ℝ≥0) ≠ 0)).mt hab
  have hv := mt nndist_eq_zero.mp hne
  have hl := h.hasLaw_sub (a * 2) (b * 2)
  have hz := hl.measure_eq (p := fun x => x = c * a - c * b)
    (measurableSet_singleton _)
  replace hz := hz.trans (gaussianReal_absolutelyContinuous 0 hv (measure_singleton _))
  apply ae_iff.mpr
  refine measure_mono_null (fun ω hw => ?_) hz
  change B (a * 2) ω - B (b * 2) ω = _
  simp only [mem_ofPred_eq, not_not, gridScore] at hw
  linarith

private lemma increment_pos (h : IsBrownianReal B P) {s t : ℝ≥0} (hst : s < t)
    (u ε : ℝ) (he : 0 < ε) :
    0 < P {ω | |B t ω - B s ω - u| < ε} := by
  have hv : nndist (t : ℝ) (s : ℝ) ≠ 0 :=
    mt nndist_eq_zero.mp (by exact_mod_cast hst.ne')
  have hm : IsOpen {x : ℝ | |x - u| < ε} := isOpen_lt (by fun_prop) continuous_const
  rw [show P {ω | |B t ω - B s ω - u| < ε} = _ from
    (h.hasLaw_sub t s).measure_eq (p := fun x => |x - u| < ε) hm.measurableSet]
  exact pos_iff_ne_zero.mpr fun hz =>
    (hm.measure_pos volume ⟨u, by simpa⟩).ne' (gaussianReal_absolutelyContinuous' 0 hv hz)

/-- Full support on every finite family of times, with the value at zero fixed. -/
theorem brownian_box_pos (h : IsBrownianReal B P) (g : ℝ≥0 → ℝ) (hg : g 0 = 0)
    (F : Finset ℝ≥0) (ε : ℝ) (he : 0 < ε) :
    0 < P {ω | ∀ a ∈ insert 0 F, |B (a * 2) ω - g a| < ε} := by
  have := h.isGaussianProcess.isProbabilityMeasure
  induction F using Finset.induction_on_max generalizing ε with
  | empty =>
    have ha : ∀ᵐ ω ∂P, ∀ a ∈ insert (0 : ℝ≥0) (∅ : Finset ℝ≥0),
        |B (a * 2) ω - g a| < ε := by
      filter_upwards [h.eval_zero_ae_eq_zero] with ω hw
      simp [hg, hw, he]
    exact (show 0 < P univ by simp).trans_le (measure_mono_ae (by
      filter_upwards [ha] with ω hw using fun _ => hw))
  | insert a s hmax ih =>
    by_cases ha : a = 0
    · simpa [ha] using ih ε he
    let T := insert (0 : ℝ≥0) s
    let b := T.max' (by simp [T])
    have hb : b ∈ T := Finset.max'_mem _ _
    have hba : b < a := by
      rcases Finset.mem_insert.mp hb with h0 | hs
      · rw [h0]; exact pos_iff_ne_zero.mpr ha
      · exact hmax b hs
    let t := b * 2
    let u := a * 2
    have htu : t < u := mul_lt_mul_of_pos_right hba (by norm_num)
    let idx : T → Iic t := fun i => ⟨i.val * 2,
      mul_le_mul_of_nonneg_right (Finset.le_max' T _ i.property) (by norm_num)⟩
    let past : Set (Iic t → ℝ) := {f | ∀ i : T, |f (idx i) - g i| < ε/2}
    let next : Set (ℝ≥0 → ℝ) := {f | |f (u-t) - (g a - g b)| < ε/2}
    have hp : MeasurableSet past := by
      simp only [past, ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
    have hn : MeasurableSet next := measurableSet_lt (by fun_prop) measurable_const
    have eq := (h.indepFun_shift t).measure_inter_preimage_eq_mul next past hn hp
    have hp' : 0 < P ((fun ω (i : Iic t) => B i ω) ⁻¹' past) :=
      (ih _ (half_pos he)).trans_le (measure_mono fun ω hw i => hw i i.property)
    have hn' : 0 < P ((fun ω r => B (t + r) ω - B t ω) ⁻¹' next) := by
      change 0 < P {ω | |B (t + (u-t)) ω - B t ω - (g a - g b)| < ε/2}
      rw [add_tsub_cancel_of_le htu.le]
      exact increment_pos h htu _ _ (half_pos he)
    have hpos := pos_iff_ne_zero.mpr (mul_ne_zero hn'.ne' hp'.ne')
    rw [← eq] at hpos
    apply hpos.trans_le
    apply measure_mono
    rintro ω ⟨hnext,hpast⟩ i hi
    have hprev (j) (hj : j ∈ T) : |B (j * 2) ω - g j| < ε/2 := hpast ⟨j,hj⟩
    by_cases hi' : i = a
    · subst i
      change |B (t + (u-t)) ω - B t ω - (g a - g b)| < ε/2 at hnext
      rw [add_tsub_cancel_of_le htu.le] at hnext
      change |B u ω - g a| < ε
      have hbp : |B t ω - g b| < ε/2 := hprev b hb
      exact abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp hnext).1,
        (abs_lt.mp hnext).2, (abs_lt.mp hbp).1, (abs_lt.mp hbp).2])
    · exact (hprev i (by simpa [T,hi'] using hi)).trans (half_lt_self he)

theorem gridWin_pos (h : IsBrownianReal B P) (c : ℝ) {a : ℝ≥0} (ha : a ∈ F) :
    0 < P.real (gridWin B c F a) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let g := fun t : ℝ≥0 => c * t + (if t = a then 2 else 0) - (if 0 = a then 2 else 0)
  have hp := brownian_box_pos h g (by simp [g]) F 1 (by norm_num)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  apply hp.trans_le
  apply measure_mono
  intro ω hw b hb
  by_cases he : b = a
  · exact he ▸ le_rfl
  have hu := (abs_lt.mp (hw b (Finset.mem_insert_of_mem hb))).2
  have hl := (abs_lt.mp (hw a (Finset.mem_insert_of_mem ha))).1
  simp [g, he] at hu hl
  unfold gridScore
  linarith

theorem gridWin_nullMeasurable (h : IsBrownianReal B P) (c : ℝ) (F : Finset ℝ≥0) (a : ℝ≥0) :
    NullMeasurableSet (gridWin B c F a) P := by
  have hm (b) : AEMeasurable (gridScore B c b) P := (h.aemeasurable _).sub_const _
  have he : gridWin B c F a = ⋂ b : F, {ω | gridScore B c b ω ≤ gridScore B c a ω} := by
    ext ω
    simp [gridWin]
  rw [he]
  apply NullMeasurableSet.iInter
  intro b
  exact ((hm b).prodMk (hm a)).nullMeasurableSet_preimage
    (show MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} from measurableSet_le measurable_fst measurable_snd)

def gridChoice (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Finset ℝ≥0) (hne : F.Nonempty) (ω : Ω) :=
  (F.exists_max_image (fun a => gridScore B c a ω) hne).choose

omit [MeasurableSpace Ω] in
theorem gridChoice_spec (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (hne : F.Nonempty) (ω : Ω) :
    gridChoice B c F hne ω ∈ F ∧ ω ∈ gridWin B c F (gridChoice B c F hne ω) :=
  (F.exists_max_image (fun a => gridScore B c a ω) hne).choose_spec

theorem gridWin_unique (h : IsBrownianReal B P) (c : ℝ) (hne : F.Nonempty) :
    ∀ᵐ ω ∂P, ∀ a ∈ F, ω ∈ gridWin B c F a ↔ a = gridChoice B c F hne ω := by
  have hn : ∀ᵐ ω ∂P, ∀ a ∈ F, ∀ b ∈ F, gridScore B c a ω = gridScore B c b ω → a = b := by
    refine (ae_ball_iff F.countable_toSet).mpr fun a _ =>
      (ae_ball_iff F.countable_toSet).mpr fun b _ => ?_
    by_cases hab : a = b
    · exact ae_of_all _ fun _ _ => hab
    filter_upwards [grid_no_tie h c hab] with ω hw using fun e => (hw e).elim
  filter_upwards [hn] with ω hw a ha
  obtain ⟨hm,hm'⟩ := gridChoice_spec B c hne ω
  exact ⟨fun w => hw a ha _ hm (le_antisymm (hm' a ha) (w _ hm)), fun e => e.symm ▸ hm'⟩

theorem grid_selected_mean (h : IsBrownianReal B P) (c : ℝ) (hne : F.Nonempty) :
    (∫ ω, B (gridChoice B c F hne ω * 2) ω ∂P) =
      gridGain P B c F + c * gridLength P B c F := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let L := fun a : ℝ≥0 => (gridWin B c F a).indicator (fun _ => (a : ℝ))
  have hi (a) : Integrable (L a) P :=
    (integrable_const _).indicator₀ (gridWin_nullMeasurable h c F a)
  have he : (fun ω => B (gridChoice B c F hne ω * 2) ω) =ᵐ[P]
      fun ω => gridMax B c F ω + c * ∑ a ∈ F, L a ω := by
    filter_upwards [gridWin_unique h c hne] with ω hw
    obtain ⟨hm,hm'⟩ := gridChoice_spec B c hne ω
    have hm₁ : gridMax B c F ω = gridScore B c (gridChoice B c F hne ω) ω := by
      apply le_antisymm _ (gridScore_le_max B c hm ω)
      rw [gridMax, dite_eq_left hne, Finset.sup'_le_iff]
      exact hm'
    rw [hm₁, Finset.sum_eq_single_of_mem _ hm]
    · simp [L, Set.indicator_of_mem hm', gridScore]
    · exact fun b hb hne' => Set.indicator_of_notMem (mt (hw b hb).mp hne') _
  rw [integral_congr_ae he, integral_add (integrable_gridMax h c F)
    ((integrable_finsetSum _ (fun a _ => hi a)).const_mul _), integral_const_mul,
    integral_finsetSum _ (fun a _ => hi a)]
  unfold gridGain gridLength
  congr 2
  exact Finset.sum_congr rfl fun a _ => by
    rw [show L a = _ from rfl, integral_indicator₀ (gridWin_nullMeasurable h c F a),
      setIntegral_const, smul_eq_mul, mul_comm]

/-- Exponential martingale stopped on hitting the upper barrier, capped at T.
The bounded-horizon identity is proved below in gridStoppedExp_of_brownian. -/
def gridStopped (B : ℝ≥0 → Ω → ℝ) (c y : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ∃ t ≤ T, y ≤ gridScore B c t ω then exp (c*y) else exp (c * gridScore B c T ω)

def GridStoppedExp (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ c y : ℝ, 0 < c → 0 < y → ∀ T : ℝ≥0, ∫ ω, gridStopped B c y T ω ∂P = 1

section Stopping
open TauCeti.Probability

/-- Choose measurable representatives on a countable dense set, then recover all
times on a single full-measure set. Use the zero path on its complement. -/
private theorem grid_version (h : IsBrownianReal B P) :
    ∃ W : ℝ≥0 → Ω → ℝ, (∀ t, StronglyMeasurable (W t)) ∧
      (∀ ω, Continuous (W · ω)) ∧ ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hD.to_subtype
  choose q hq hlim using fun t => mem_closure_iff_seq_limit.mp (hd t)
  let f := fun t => (h.aemeasurable t).mk (B t)
  let X := fun t ω => limUnder atTop (fun n => f (q t n) ω)
  have hx (t) : StronglyMeasurable (X t) :=
    StronglyMeasurable.limUnder fun n => (h.aemeasurable (q t n)).measurable_mk.stronglyMeasurable
  have hgood : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ ∀ t, X t ω = B t ω := by
    have he : ∀ᵐ ω ∂P, ∀ t : D, B t ω = f t ω :=
      ae_all_iff.mpr fun t => (h.aemeasurable _).ae_eq_mk
    filter_upwards [h.cont,he] with ω hc hw
    refine ⟨hc,fun t => ?_⟩
    have heq (n : ℕ) : f (q t n) ω = B (q t n) ω := (hw ⟨_,hq t n⟩).symm
    unfold X
    simp_rw [heq]
    exact (hc.continuousAt.tendsto.comp (hlim t)).limUnder_eq
  obtain ⟨N,hsub,hm,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨fun t => Nᶜ.indicator (X t), fun t => (hx t).indicator hm.compl, ?_, ?_⟩
  · intro ω
    by_cases hw : ω ∈ N
    · simp [hw,continuous_const]
    · obtain ⟨hc,he⟩ := not_not.mp (mt (@hsub ω) hw)
      simpa [hw,he] using hc
  · filter_upwards [hgood, show ∀ᵐ ω ∂P, ω ∉ N by simpa [ae_iff] using hzero] with ω hw hn t
    simp [hn,hw.2]

omit [MeasurableSpace Ω] in
private theorem grid_exp_score (W : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    exponentialMartingale c W (t*2) ω = exp (c * gridScore W c t ω) := by
  rw [exponentialMartingale_def, gridScore]
  push_cast
  congr 1
  ring

omit [MeasurableSpace Ω] in
private theorem grid_stop_eq (W : ℝ≥0 → Ω → ℝ) {ω : Ω} (h0 : W 0 ω = 0)
    (hc : 0 < c) {y : ℝ} (hy : 0 < y) (T : ℝ≥0)
    (hm : Continuous (fun t => exponentialMartingale c W t ω)) :
    gridStopped W c y T ω =
      stoppedValue (exponentialMartingale c W)
        (fun w => min (hittingAfter (exponentialMartingale c W) (Ici (exp (c*y))) 0 w)
          (↑(T*2) : WithTop ℝ≥0)) ω := by
  let M := exponentialMartingale c W
  let τ := hittingAfter M (Ici (exp (c*y))) 0
  have he : (∃ t ≤ T, y ≤ gridScore W c t ω) ↔ τ ω ≤ ↑(T*2) := by
    rw [show τ = _ from rfl, isClosed_Ici.hittingAfter_le_iff hm]
    constructor
    · rintro ⟨t,ht,hs⟩
      refine ⟨t*2,⟨zero_le,mul_le_mul_of_nonneg_right ht (by norm_num)⟩,?_⟩
      change exp (c*y) ≤ exponentialMartingale c W (t*2) ω
      rw [grid_exp_score]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hc.le)
    · rintro ⟨u,hu,hs⟩
      refine ⟨u/2,(div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr hu.2,?_⟩
      apply (mul_le_mul_iff_right₀ hc).mp
      apply exp_le_exp.mp
      rw [← grid_exp_score, div_mul_cancel₀ _ (by norm_num)]
      exact hs
  change gridStopped W c y T ω = M (min (τ ω) (↑(T*2) : WithTop ℝ≥0)).untopA ω
  unfold gridStopped
  split_ifs with hh
  · have hτ := he.mp hh
    rw [min_eq_left hτ]
    obtain ⟨t,ht,_,hmem⟩ := isClosed_Ici.exists_hittingAfter_eq hm
      (ne_top_of_le_ne_top WithTop.coe_ne_top hτ)
    change τ ω = ↑t at ht
    rw [ht]
    refine le_antisymm hmem (hm.le_of_le_hittingAfter_Ici zero_le ?_ ht.ge)
    simp [exponentialMartingale_def, h0, (mul_pos hc hy).le]
  · rw [min_eq_right (le_of_not_ge (mt he.mpr hh))]
    exact (grid_exp_score W c T ω).symm

/-- The bounded stopping identity needed for the rational-grid approximation.
The hitting time is taken in standard Brownian time, hence the cap at 2T. -/
theorem gridStoppedExp_of_brownian (h : IsBrownianReal B P) : GridStoppedExp P B := by
  obtain ⟨W,hw,hc,heq⟩ := grid_version h
  have hp : IsPreBrownianReal W P :=
    h.toIsPreBrownianReal.congr fun t => heq.mono fun _ he => (he t).symm
  have := (hp.hasLaw_eval 0).isProbabilityMeasure
  intro c y hpos hy T
  let M := exponentialMartingale c W
  have hm := (hp.isFilteredPreBrownianReal_natural hw).martingale_exponentialMartingale c
  have hmc (ω) : Continuous (fun t => M t ω) := by
    simp only [M, exponentialMartingale_def]
    exact ((continuous_const.mul (hc ω)).sub
      ((continuous_const.mul NNReal.continuous_coe).div_const 2)).rexp
  let τ := hittingAfter M (Ici (exp (c*y))) 0
  have ht : IsStoppingTime (Filtration.natural W hw) τ :=
    hm.stronglyAdapted.adapted.isStoppingTime_hittingAfter_of_isClosed hmc isClosed_Ici 0
  have hstop := hm.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous
    (hm.stronglyAdapted.isStronglyProgressive_of_continuous hmc)
    (ae_of_all _ fun ω => (hmc ω).isRightContinuous) (ht.min_const (T*2))
    (T := T*2) (fun _ => min_le_right _ _)
  have hg : gridStopped B c y T =ᵐ[P] stoppedValue M
      (fun ω => min (τ ω) (↑(T*2) : WithTop ℝ≥0)) := by
    filter_upwards [heq,hp.eval_zero_ae_eq_zero] with ω he hz
    have eq : gridStopped B c y T ω = gridStopped W c y T ω := by
      have he' (t) : gridScore W c t ω = gridScore B c t ω := by simp [gridScore, he]
      have heHit : (∃ t ≤ T, y ≤ gridScore W c t ω) ↔ ∃ t ≤ T, y ≤ gridScore B c t ω := by
        simp_rw [he']
      unfold gridStopped
      rw [he' T]
      split_ifs with hb hw hw
      · rfl
      · exact (hw (heHit.mpr hb)).elim
      · exact (hb (heHit.mp hw)).elim
      · rfl
    exact eq.trans (grid_stop_eq W hz hpos hy T (hmc ω))
  rw [integral_congr_ae (hg.trans hstop), integral_condExp]
  exact hp.integral_exponentialMartingale c (T*2)

end Stopping

private def ratTime (q : ℚ) := (q : ℝ).toNNReal

private def gridHit (B : ℝ≥0 → Ω → ℝ) (c x : ℝ) :=
  ⋃ q : ℚ, {ω | x < gridScore B c (ratTime q) ω}

private lemma hit_meas (h : IsBrownianReal B P) (c x : ℝ) :
    NullMeasurableSet (gridHit B c x) P := by
  apply NullMeasurableSet.iUnion
  intro q
  have hm : AEMeasurable (gridScore B c (ratTime q)) P := (h.aemeasurable _).sub_const _
  exact hm.nullMeasurableSet_preimage measurableSet_Ioi

omit [MeasurableSpace Ω] in
private lemma hit_dense {ω : Ω} (hw : Continuous (B · ω)) {x y : ℝ} (hxy : x < y)
    {t : ℝ≥0} (ht : y ≤ gridScore B c t ω) : ω ∈ gridHit B c x := by
  have hc : Continuous (fun u : ℝ => gridScore B c u.toNNReal ω) := by
    unfold gridScore
    exact (hw.comp (by fun_prop : Continuous (fun u : ℝ => u.toNNReal * 2))).sub (by fun_prop)
  have hn := (isOpen_lt (continuous_const (y := x)) hc).mem_nhds
    (show x < gridScore B c (t : ℝ).toNNReal ω by simpa using hxy.trans_le ht)
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt (continuous_const (y := x)) hc)
    ⟨t, mem_of_mem_nhds hn⟩
  exact mem_iUnion.mpr ⟨q,hq⟩

/-- On paths without a hit, bound the terminal exponential by its square root
times exp(cy/2). The Gaussian MGF gives exponential decay in T. -/
private lemma hit_bound (h : IsBrownianReal B P) (hx3 : GridStoppedExp P B)
    (hc : 0 < c) {x y : ℝ} (hy : 0 < y) (hxy : x < y) (T : ℝ≥0) :
    1 ≤ P.real (gridHit B c x) * exp (c*y) + exp (c*y/2) * exp ((-(c^2)/4) * T) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let A := gridHit B c x
  let U := A.indicator (fun _ => exp (c*y))
  let V := fun ω => exp (c*y/2) * (exp (-(c^2) * T / 2) * exp ((c/2) * B (T*2) ω))
  have hu : Integrable U P := (integrable_const _).indicator₀ (hit_meas h c x)
  have hl := h.hasLaw_eval (T*2)
  have hi : Integrable (fun ω => exp ((c/2) * B (T*2) ω)) P :=
    hl.integrable_comp (integrable_exp_mul_gaussianReal _)
  have hv : Integrable V P := (hi.const_mul _).const_mul _
  have hm := hx3 c y hc hy T
  have hs : Integrable (gridStopped B c y T) P := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact zero_ne_one hm
  have hb : gridStopped B c y T ≤ᵐ[P] fun ω => U ω + V ω := by
    filter_upwards [h.cont] with ω hw
    unfold gridStopped
    split_ifs with he
    · obtain ⟨t,_,ht⟩ := he
      have ha : ω ∈ A := hit_dense hw hxy ht
      rw [show U ω = exp (c*y) from indicator_of_mem ha _]
      exact le_add_of_nonneg_right (by unfold V; positivity)
    · have ht : gridScore B c T ω < y := lt_of_not_ge fun hg => he ⟨T,le_rfl,hg⟩
      have hu' : 0 ≤ U ω := indicator_nonneg (fun _ _ => (exp_pos _).le) _
      refine le_add_of_nonneg_of_le hu' ?_
      unfold V
      rw [← exp_add, ← exp_add, exp_le_exp]
      unfold gridScore at *
      nlinarith [mul_pos hc (sub_pos.mpr ht)]
  have hv' : ∫ ω, V ω ∂P = exp (c*y/2) * exp ((-(c^2)/4) * T) := by
    unfold V
    rw [integral_const_mul, integral_const_mul, show ∫ ω, exp (c / 2 * B (T * 2) ω) ∂P =
      _ from mgf_gaussianReal hl (c/2), ← exp_add]
    push_cast
    ring_nf
  have hh := integral_mono_ae hs (hu.add hv) hb
  simp only [Pi.add_apply] at hh
  rw [hm, integral_add hu hv, hv'] at hh
  simpa [U,A, integral_indicator₀ (hit_meas h c x), setIntegral_const, smul_eq_mul] using hh

private lemma hit_tail (h : IsBrownianReal B P) (hx3 : GridStoppedExp P B)
    (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (exp (-c*x)) ≤ P (gridHit B c x) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have he (y : ℝ) (hy : x < y) : 1 ≤ P.real (gridHit B c x) * exp (c*y) := by
    have ht : Tendsto (fun t : ℝ => exp ((-(c^2)/4) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hc)) (by norm_num)))
    have ht' := tendsto_const_nhds (x := P.real (gridHit B c x) * exp (c*y)) |>.add
      (ht.const_mul (exp (c*y/2)))
    rw [mul_zero, add_zero] at ht'
    apply ge_of_tendsto ht'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hit_bound h hx3 hc (hx.trans hy) hy ⟨t,ht⟩
  have hc' : Continuous (fun y : ℝ => P.real (gridHit B c x) * exp (c*y)) := by fun_prop
  have hh := ge_of_tendsto (hc'.continuousWithinAt (s := Ioi x) (x := x))
    (eventually_mem_nhdsWithin.mono fun y hy => he y hy)
  rw [neg_mul, exp_neg, ← one_div]
  exact ENNReal.ofReal_le_of_le_toReal ((div_le_iff₀ (exp_pos _)).mpr hh)

private def times (s : Finset ℚ) := insert (0 : ℝ≥0) (insert 1 (s.image ratTime))

private lemma times_zero (s : Finset ℚ) : 0 ∈ times s := by simp [times]

private lemma max_nonneg (h : IsBrownianReal B P) (c : ℝ) (s : Finset ℚ) :
    0 ≤ᵐ[P] gridMax B c (times s) := by
  filter_upwards [h.eval_zero_ae_eq_zero] with ω hw
  simpa [gridScore, hw] using gridScore_le_max B c (times_zero s) ω

omit [MeasurableSpace Ω] in
private lemma max_mono (B : ℝ≥0 → Ω → ℝ) (c : ℝ) {s t : Finset ℚ} (hst : s ⊆ t)
    (ω : Ω) : gridMax B c (times s) ω ≤ gridMax B c (times t) ω := by
  rw [gridMax, dite_eq_left (show (times s).Nonempty from ⟨0,times_zero s⟩),
    Finset.sup'_le_iff]
  intro a ha
  exact gridScore_le_max B c (Finset.insert_subset_insert 0
    (Finset.insert_subset_insert 1 (Finset.image_mono ratTime hst)) ha) ω

private lemma exists_gain (h : IsBrownianReal B P) (hx3 : GridStoppedExp P B)
    (hc : 0 < c) {r : ℝ} (hr : r < 1/c) :
    ∃ s : Finset ℚ, r < gridGain P B c (times s) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let f := fun (s : Finset ℚ) (x : ℝ) => P {ω | x < gridMax B c (times s) ω}
  have hm (s : Finset ℚ) : Measurable (f s) := by
    have ha : Antitone (f s) := fun _ _ hxy => measure_mono fun _ hw => lt_of_le_of_lt hxy hw
    exact ha.measurable
  have hmono : Monotone f := fun _ _ hst x =>
    measure_mono fun ω hw => lt_of_lt_of_le hw (max_mono B c hst ω)
  have hbound (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal (exp (-c*x)) ≤ ⨆ s, f s x := by
    apply (hit_tail h hx3 hc hx).trans
    have hd : Monotone (fun s => {ω | x < gridMax B c (times s) ω}) :=
      fun _ _ hst ω hw => lt_of_lt_of_le hw (max_mono B c hst ω)
    change _ ≤ ⨆ s, P {ω | x < gridMax B c (times s) ω}
    rw [← hd.measure_iUnion]
    apply measure_mono
    refine iUnion_subset fun q ω hw => mem_iUnion.mpr ⟨{q}, ?_⟩
    exact lt_of_lt_of_le hw (gridScore_le_max B c (show ratTime q ∈ times {q} by simp [times]) ω)
  have hlim : ENNReal.ofReal (1/c) ≤ ⨆ s, ∫⁻ x in Ioi (0 : ℝ), f s x := by
    rw [← lintegral_iSup_directed (fun s => (hm s).aemeasurable) hmono.directed_le]
    have he : ∫ x : ℝ in Ioi 0, exp (-c*x) = 1/c := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hc)]
      simp
    rw [← he, ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi
      (neg_neg_of_pos hc) 0) (ae_of_all _ fun _ => (exp_pos _).le)]
    exact setLIntegral_mono' measurableSet_Ioi hbound
  obtain ⟨s,hs⟩ := lt_iSup_iff.mp ((ENNReal.ofReal_lt_ofReal_iff
    (by positivity : 0 < 1/c)).mpr hr |>.trans_le hlim)
  have hi := integrable_gridMax h c (times s)
  have hn := max_nonneg h c s
  have he : ENNReal.ofReal (gridGain P B c (times s)) =
      ∫⁻ x in Ioi (0 : ℝ), f s x := by
    rw [gridGain, ofReal_integral_eq_lintegral_ofReal hi hn,
      lintegral_eq_lintegral_meas_lt P hn hi.aemeasurable]
  rw [← he] at hs
  exact ⟨s,lt_of_not_ge fun hle => hs.not_ge (ENNReal.ofReal_le_ofReal hle)⟩

/-- Public data for the fixed-grid estimates. -/
structure GridGain (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (c r : ℝ) (F : Finset ℝ≥0) : Prop where
  zero_mem : 0 ∈ F
  positive_time : ∃ a ∈ F, 0 < a
  rational : ∀ a ∈ F, ∃ q : ℚ, (a : ℝ) = q
  gain : r < gridGain P B c F
  prob_pos : ∀ a ∈ F, 0 < P.real (gridWin B c F a)
  length_pos : 0 < gridLength P B c F
  unique : ∀ᵐ ω ∂P, ∀ a ∈ F, ω ∈ gridWin B c F a ↔
    a = gridChoice B c F ⟨0,zero_mem⟩ ω
  selected_mean : (∫ ω, B (gridChoice B c F ⟨0,zero_mem⟩ ω * 2) ω ∂P) =
    gridGain P B c F + c * gridLength P B c F

theorem exists_gridGain (h : IsBrownianReal B P)
    (hc : 0 < c) {r : ℝ} (hr : r < 1/c) : ∃ F, GridGain P B c r F := by
  obtain ⟨s,hs⟩ := exists_gain h (gridStoppedExp_of_brownian h) hc hr
  have h1 : 1 ∈ times s := by simp [times]
  refine ⟨times s,times_zero s,⟨1,h1,one_pos⟩,?_,hs,fun _ ha => gridWin_pos h c ha,?_,
    gridWin_unique h c _,grid_selected_mean h c _⟩
  · intro a ha
    simp only [times, Finset.mem_insert, Finset.mem_image] at ha
    rcases ha with rfl | rfl | ⟨q,_,rfl⟩
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · by_cases hq : 0 ≤ (q : ℝ)
      · exact ⟨q,Real.coe_toNNReal _ hq⟩
      · exact ⟨0,by simp [ratTime,Real.toNNReal_of_nonpos (le_of_not_ge hq)]⟩
  · exact Finset.sum_pos' (fun a _ => mul_nonneg a.prop measureReal_nonneg)
      ⟨1,h1,mul_pos (by norm_num) (gridWin_pos h c h1)⟩

theorem RawBM.exists_gridGain {k : ℕ} {A : ℝ≥0 → Ω → E k} (h : RawBM P A) (p : Cell k)
    (hc : 0 < c) {r : ℝ} (hr : r < 1/c) :
    ∃ F, GridGain P (fun t ω => A (t/2) ω p) c r F :=
  BirkhoffMix.exists_gridGain (h.standard p) hc hr

end BirkhoffMix
