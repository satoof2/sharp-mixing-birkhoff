module
public import BirkhoffMix.Median
public import BirkhoffMix.Dyadic
public import BirkhoffMix.Global
import all BirkhoffMix.Uniform
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section
noncomputable section
namespace BirkhoffMix.Row
open MeasureTheory ProbabilityTheory Set Filter Reflection Real
open scoped NNReal ENNReal Topology Classical ProbabilityTheory

variable {k : ℕ} {μ : Measure (Driver k)} {F : Finset ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def coeff (P : Cell k → ℝ) (j : Fin k) := (∑ l, P (j,l)) / (k:ℝ)^2

lemma coeff_bound (hk : 0 < k) {P : Cell k → ℝ} {K : ℝ}
    (h : ∀ e, |P e| ≤ K) (j : Fin k) : |coeff P j| ≤ K/k := by
  rw [coeff,abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))]
  calc
    _ ≤ (∑ _l : Fin k, K) / (k:ℝ)^2 := by
      exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => h _)) (sq_nonneg _)
    _ = _ := by simp; field_simp

def centered (E : Fin k → Set Ω) (p : ℝ) (w : Ω) (j : Fin k) :=
  (E j).indicator (fun _ => (1 : ℝ)) w - p

omit [MeasurableSpace Ω] in
lemma centered_abs {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (E : Fin k → Set Ω) (w : Ω) (j : Fin k) :
    |centered E p w j| ≤ 1 := by
  unfold centered Set.indicator
  split <;> rw [abs_le] <;> constructor <;> linarith [hp.1,hp.2]

section Conditional
variable {Ξ : Type*} {ℋ : MeasurableSpace Ξ} [m : MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]

/-- Intersection form of the conditional tail on every event in the revealed
information. There are k independent trials, even though each weight averages k entries. -/
theorem conditional_tail (hk : 0 < k) {K z p : ℝ} (hK : 0 < K) (hz : 0 ≤ z)
    (sample : Ξ → Ω) (hs : Measurable sample)
    (hi : Indep ℋ (MeasurableSpace.comap sample inferInstance) ρ)
    (hn : ∀ D, MeasurableSet[ℋ] D → NullMeasurableSet D ρ)
    (E : Fin k → Set Ω) (hm : ∀ j, MeasurableSet (E j))
    (hind : iIndepSet E (ρ.map sample)) (hp : ∀ j, (ρ.map sample).real (E j) = p)
    (b : Ξ → Fin k → ℝ) (mb : Measurable[ℋ] b) (hb : ∀ w j, |b w j| ≤ K/k)
    {D : Set Ξ} (hD : MeasurableSet[ℋ] D) :
    ρ.real {w | w ∈ D ∧ z < |∑ j, b w j * centered E p (sample w) j|} ≤
      ρ.real D * (2 * exp (-2*k*z^2/K^2)) := by
  let f (w : Ξ) := (b w,D.indicator (fun _ => (1 : ℝ)) w)
  have mf : Measurable[ℋ] f := by
    let : MeasurableSpace Ξ := ℋ
    exact mb.prodMk (measurable_const.indicator hD)
  have af : AEMeasurable f ρ := NullMeasurable.aemeasurable fun _ h => hn _ (mf h)
  have hf : IndepFun f sample ρ := indep_of_indep_of_le_left hi (Measurable.comap_le mf)
  let A : Set ((Fin k → ℝ) × ℝ) := {y | y.2 = 1}
  have ma : MeasurableSet A := measurableSet_eq_fun measurable_snd measurable_const
  have hsum : ∀ᵐ y ∂ρ.map f, ∑ j, y.1 j ^ 2 ≤ K^2 / k := by
    have ms : Measurable (fun y : (Fin k → ℝ) × ℝ => ∑ j, y.1 j ^ 2) := by fun_prop
    rw [ae_map_iff af (measurableSet_le ms measurable_const)]
    refine .of_forall fun w => ?_
    calc
      _ ≤ ∑ _j : Fin k, (K/(k:ℝ))^2 := Finset.sum_le_sum fun j _ => by
        change b w j ^ 2 ≤ _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb w j) _
      _ = _ := by simp; field_simp
  have H := conditionalWeightedBernoulliTail_of_independent af hs.aemeasurable hf hind hm
    (fun j y => y.1 j) (by intro j; fun_prop) hsum (by positivity) hz ma
  have he (w : Ξ) : f w ∈ A ↔ w ∈ D := by simp [A,f,Set.indicator]
  have he' : f ⁻¹' A = D := Set.ext he
  rw [he', show -2*z^2/(K^2/k) = -2*(k:ℝ)*z^2/K^2 by field_simp] at H
  simp only [he,hp] at H
  exact H
end Conditional

def rev (u h : ℝ≥0) (i j : Fin k) : ℝ≥0 → Driver k → ℝ :=
  Global.revBM (fun t w => w (t/2) (i,j)) ((u+h)*2)

lemma rev_standard (ha : RawBM μ (fun t w => w t)) (u h : ℝ≥0) (i j : Fin k) :
    Matching.Standard μ (rev u h i j) := by
  refine ⟨(Global.rev_brownian (ha.standard (i,j)) _).toIsPreBrownianReal,?_,?_⟩
  · intro t
    apply Continuous.measurable
    unfold rev Global.revBM
    fun_prop
  · intro w
    unfold rev Global.revBM
    fun_prop

lemma rev_eval {h a : ℝ≥0} (ha : a ≤ h) (u : ℝ≥0) (i j : Fin k) (w : Driver k) :
    rev u h i j (a*2) w = w (u+h) (i,j) - w (u+(h-a)) (i,j) := by
  have he : ((u+h)*2-a*2)/2 = u+(h-a) := by
    rw [← tsub_mul,mul_div_cancel_right₀ _ (by norm_num),add_tsub_assoc_of_le ha]
  simp [rev,Global.revBM,he,max_eq_left (mul_le_mul_of_nonneg_right
    (ha.trans le_add_self) (by norm_num : (0:ℝ≥0) ≤ 2))]

def win (F : Finset ℝ≥0) (c : ℝ) (h a : ℝ≥0) (i j : Fin k) :
    Set (Cell k → Copy.Trace) :=
  {g | ∀ d ∈ F, g (i,j) h - g (i,j) (h-d) - c*d ≤ g (i,j) h - g (i,j) (h-a) - c*a}

lemma win_meas (F : Finset ℝ≥0) (c : ℝ) (h a : ℝ≥0) (i j : Fin k) :
    MeasurableSet (win F c h a i j) := by
  unfold win
  simp only [ofPred_forall]
  exact MeasurableSet.biInter F.countable_toSet fun d _ => measurableSet_le (by fun_prop) (by fun_prop)

lemma win_eq {a h : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (ha : a ∈ F)
    (c : ℝ) (u : ℝ≥0) (i j : Fin k) :
    Copy.row i u h ⁻¹' win F c h a i j = gridWin (rev u h i j) c F a := by
  ext w
  simp only [mem_preimage,win,gridWin,mem_ofPred,gridScore]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  simp [Copy.row,Copy.target,Copy.window,Copy.cells,rev_eval (hf d hd),rev_eval (hf a ha)]

lemma win_prob (ha : RawBM μ (fun t w => w t)) (hb : Matching.Standard ν B)
    (c : ℝ) (F : Finset ℝ≥0) (u h a : ℝ≥0) (i j : Fin k) :
    μ.real (gridWin (rev u h i j) c F a) = ν.real (gridWin B c F a) := by
  let E := gridWin (fun t (g : Copy.Trace) => g t) c F a
  have me : MeasurableSet E := by
    simp only [E,gridWin,ofPred_forall]
    exact MeasurableSet.biInter F.countable_toSet fun d _ =>
      measurableSet_le (by unfold gridScore; fun_prop) (by unfold gridScore; fun_prop)
  have hs := rev_standard ha u h i j
  have he := congrArg (fun m : Measure Copy.Trace => m.real E) (hs.path_law hb)
  rw [map_measureReal_apply (Measurable.of_eval hs.meas) me,
    map_measureReal_apply (Measurable.of_eval hb.meas) me] at he
  exact he

def sample (i : Fin k) (u h : ℝ≥0) (w : Copy.Pair k) := Copy.row i u h w.1

lemma sample_meas (i : Fin k) (u h : ℝ≥0) : Measurable (sample i u h) :=
  (Copy.row_meas i u h).comp measurable_fst

lemma sample_win [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t))
    (hb : Matching.Standard ν B) {h a : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (ha' : a ∈ F)
    (c : ℝ) (u : ℝ≥0) (i : Fin k) :
    let ρ := (μ.prod μ).map (sample i u h)
    iIndepSet (win F c h a i) ρ ∧
      ∀ j, ρ.real (win F c h a i j) = ν.real (gridWin B c F a) := by
  intro ρ
  have mp : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have eq (s) (hs : MeasurableSet s) : ρ s = μ (Copy.row i u h ⁻¹' s) := by
    rw [show ρ = (μ.prod μ).map (sample i u h) from rfl]
    rw [Measure.map_apply (sample_meas i u h) hs]
    exact mp.measure_preimage ((Copy.row_meas i u h) hs).nullMeasurableSet
  have mw := win_meas F c h a i
  constructor
  · apply (iIndepSet_iff_meas_biInter mw).mpr
    intro s
    rw [eq (⋂ j ∈ s, win F c h a i j) (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => mw j)]
    simp_rw [fun j => eq _ (mw j), preimage_iInter]
    have H := ha.indep.precomp (g := fun j => (i,j)) (by intro x y e; exact congrArg Prod.snd e)
    apply H.meas_biInter
    intro j _
    let f := fun w : Driver k => fun t => w t (i,j)
    let : MeasurableSpace (Driver k) := MeasurableSpace.comap f inferInstance
    have m : Measurable f := Measurable.of_comap_le le_rfl
    have m' : Measurable (fun w : Driver k => Copy.row i u h w (i,j)) := by
      have e : (fun w : Driver k => Copy.row i u h w (i,j)) = Copy.window u h ∘ f := by
        ext w t; simp [Copy.row,Copy.target,f]; rfl
      rw [e]
      exact (show Measurable (Copy.window u h) by unfold Copy.window; fun_prop).comp m
    simp only [win,preimage_iInter,ofPred_forall]
    exact MeasurableSet.biInter F.countable_toSet fun d _ => measurableSet_le
      ((((measurable_pi_apply h).comp m').sub ((measurable_pi_apply (h-d)).comp m')).sub_const (c*d))
      ((((measurable_pi_apply h).comp m').sub ((measurable_pi_apply (h-a)).comp m')).sub_const (c*a))
  · intro j
    rw [measureReal_def,eq _ (mw j),win_eq hf ha']
    exact win_prob ha hb c F u h a i j

def zeta (k : ℕ) := (k:ℝ)^(-1/4:ℝ)

def weight (i : Fin k) (u h : ℝ≥0) (K : ℝ) (S : NormalMap k k) (x : V k)
    (a : ℝ≥0) (w : Copy.Pair k) :=
  coeff (fun e => Median.proxy i u h K S x a e w)

lemma weight_meas (μ : Measure (Driver k)) (i : Fin k) (u h : ℝ≥0) (K : ℝ)
    (S : NormalMap k k) (x : V k) (a : ℝ≥0) :
    Measurable[Copy.info i u h μ] (weight i u h K S x a) := by
  let : MeasurableSpace (Copy.Pair k) := Copy.info i u h μ
  exact Measurable.of_eval fun j =>
    (Finset.measurable_sum Finset.univ fun l _ => Median.proxy_meas i u h K S x μ a (j,l)).div_const _

lemma info_null (μ : Measure (Driver k)) (i : Fin k) (u h : ℝ≥0) :
    ∀ D, MeasurableSet[Copy.info i u h μ] D → NullMeasurableSet D (μ.prod μ) := by
  rintro D ⟨t,⟨s,hs,rfl⟩,he⟩
  have mr : Measurable (Copy.reveal i u h) :=
    ((Copy.rest_meas i u h).comp measurable_fst).prodMk ((Copy.row_meas i u h).comp measurable_snd)
  exact (mr hs).nullMeasurableSet.congr he.symm

def wgt (i : Fin k) (u h : ℝ≥0) (F : Finset ℝ≥0) (c : ℝ) (a : ℝ≥0)
    (p : ℝ) (w : Driver k) := centered (win F c h a i) p (Copy.row i u h w)

theorem proxy_tail [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t))
    (hb : Matching.Standard ν B) {h a : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (ha' : a ∈ F)
    (c : ℝ) (u : ℝ≥0) (i : Fin k) (S : NormalMap k k) (x : V k)
    {K z : ℝ} (hK : 0 < K) (hz : 0 ≤ z) {D : Set (Copy.Pair k)}
    (hd : MeasurableSet[Copy.info i u h μ] D) :
    (μ.prod μ).real {w | w ∈ D ∧ z < |∑ j, weight i u h K S x a w j *
      wgt i u h F c a (ν.real (gridWin B c F a)) w.1 j|} ≤
      (μ.prod μ).real D * (2 * exp (-2*k*z^2/K^2)) := by
  obtain ⟨hi,hp⟩ := sample_win ha hb hf ha' c u i
  exact conditional_tail (Fin.pos i) hK hz _ (sample_meas i u h)
    (Copy.row_indep_info i u h ha).symm (info_null μ i u h) _ (win_meas F c h a i)
    hi hp _ (weight_meas μ i u h K S x a)
    (fun w => coeff_bound (Fin.pos i) (fun e => Median.proxy_abs a e w hK.le)) hd

/-- Any statistic with an exponential moment in a neighborhood of zero
has a one-sided exponential tail on averages of independent copies. -/
lemma tilt [IsProbabilityMeasure ν] (X : Ω → ℝ) (hx : 0 ∈ interior (integrableExpSet X ν))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun w => exp (t * X w)) ν ∧
      mgf X ν t ≤ exp (t * ((∫ w, X w ∂ν) + δ/2)) := by
  have h : HasDerivAt (mgf X ν) (∫ w, X w ∂ν) 0 := by simpa using hasDerivAt_mgf hx
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left
    (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ integrableExpSet X ν :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  have ht' : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨t,he,hi,hp⟩ := ((ht.eventually (gt_mem_nhds
    (show (∫ w, X w ∂ν) < (∫ w, X w ∂ν) + δ/2 by linarith))).and (hh.and ht')).exists
  have h0 : 0 < t := hp
  refine ⟨t,h0,hi,le_trans ?_ (add_one_le_exp _)⟩
  simp only [zero_add,mgf_zero,smul_eq_mul] at he
  have hle := (inv_mul_lt_iff₀ h0).mp he
  linarith

lemma iid_upper [IsProbabilityMeasure ν] (X : Ω → ℝ) (mx : Measurable X)
    {t δ : ℝ} (ht : 0 < t) (hi : Integrable (fun w => exp (t * X w)) ν)
    (hm : mgf X ν t ≤ exp (t * ((∫ w, X w ∂ν) + δ/2)))
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Y : Fin k → Ξ → ℝ} (hy : iIndepFun Y ρ) (my : ∀ j, Measurable (Y j))
    (he : ∀ j, ρ.map (Y j) = ν.map X) (hk : 0 < k) :
    ρ {w | (∫ v, X v ∂ν) + δ < (∑ j, Y j w) / k} ≤
      ENNReal.ofReal (exp (-(t*δ/2)*k)) := by
  let r := ((∫ v, X v ∂ν) + δ) * k
  have H (j : Fin k) : Integrable (fun w => exp (t * Y j w)) ρ ∧ mgf (Y j) ρ t = mgf X ν t := by
    let f := fun x : ℝ => exp (t*x)
    have mf : Measurable f := by unfold f; fun_prop
    have h1 := integrable_map_measure (μ := ρ) mf.aestronglyMeasurable (my j).aemeasurable
    rw [he j,integrable_map_measure mf.aestronglyMeasurable mx.aemeasurable] at h1
    refine ⟨h1.mp hi,?_⟩
    unfold mgf
    change (∫ w, f (Y j w) ∂ρ) = ∫ w, f (X w) ∂ν
    rw [← integral_map (my j).aemeasurable mf.aestronglyMeasurable,he j,
      integral_map mx.aemeasurable mf.aestronglyMeasurable]
  have hl := measure_ge_le_exp_mul_mgf r ht.le (hy.integrable_exp_mul_sum my
    (s := Finset.univ) (fun j _ => (H j).1))
  rw [hy.mgf_sum my] at hl
  suffices hsub : {w | (∫ v, X v ∂ν) + δ < (∑ j, Y j w) / k} ⊆ {w | r ≤ (∑ j, Y j) w} by
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
    apply ENNReal.ofReal_le_ofReal
    have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => mgf_nonneg (X := Y j) (μ := ρ))
      (fun j _ => (H j).2.le.trans hm)
    refine hl.trans ((mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_sum,← exp_add,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold r
    congr 1
    ring
  intro w hw
  rw [mem_ofPred,Finset.sum_apply]
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))).mp hw).le

lemma union_high {Start Space J : ℕ → Type*} [∀ n, MeasurableSpace (Space n)]
    [∀ n, Fintype (J n)] (P : (n : ℕ) → Start n → Measure (Space n))
    [∀ n z, IsProbabilityMeasure (P n z)] (G : (n : ℕ) → Start n → J n → Set (Space n))
    {D : ℝ} (card : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ) ≤ D*(n:ℝ)^2)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (lim : Tendsto (fun n : ℕ => (n:ℝ)^2 * b n) atTop (𝓝 0))
    (tail : ∀ᶠ n in atTop, ∀ z j, (P n z).real (G n z j)ᶜ ≤ b n) :
    HighProb P (fun n z => {w | ∀ j, w ∈ G n z j}) := by
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (D*(n:ℝ)^2*b n)) atTop (𝓝 0) := by
    simpa [mul_assoc] using ENNReal.tendsto_ofReal (lim.const_mul D)
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε),card,tail] with n hn hcard ht z
  refine le_trans ?_ hn.le
  rw [← ofReal_measureReal (μ := P n z) (s := {w | ∀ j, w ∈ G n z j}ᶜ)]
  apply ENNReal.ofReal_le_ofReal
  rw [show {w | ∀ j, w ∈ G n z j}ᶜ = ⋃ j, (G n z j)ᶜ by ext; simp]
  exact (Matching.union_bound _ (ht z)).trans (mul_le_mul_of_nonneg_right hcard (hb n))

lemma zeta_limit : Tendsto zeta atTop (𝓝 0) := by
  unfold zeta
  simpa only [Function.comp_def,neg_div] using
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop

lemma hoeffding_limit {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (2 * exp (-2*n*(zeta n)^2/K^2))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (2/K^2) (by positivity)).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h0 := ht.const_mul 2
  rw [mul_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : zeta n ^ 2 * n = (n:ℝ)^(1/2:ℝ) := by
    rw [zeta,← Real.rpow_mul_natCast (by positivity),← Real.rpow_add_one (by positivity)]
    norm_num
  simp only [Function.comp_apply,← Real.rpow_mul (Nat.cast_nonneg n)]
  rw [show (1/2:ℝ)*4 = 2 by norm_num, Real.rpow_two,← he,
    show -2*(n:ℝ)*(zeta n)^2/K^2 = -(2/K^2 * (zeta n ^ 2 * n)) by ring]
  rw [neg_mul, mul_left_comm]

lemma rev_indep (ha : RawBM μ (fun t w => w t)) (u h : ℝ≥0) (i : Fin k) :
    iIndepFun (fun j (w : Driver k) t => rev u h i j t w) μ := by
  have H := ha.indep.precomp (g := fun j => (i,j)) (by intro x y e; exact congrArg Prod.snd e)
  exact H.comp (fun _ f t => f (max ((u+h)*2) t /2) - f (((u+h)*2-t)/2)) (by intros; fun_prop)

def stat (g : Copy.Trace → ℝ) (i : Fin k) (u h : ℝ≥0) (w : Driver k) :=
  (∑ j, g (fun t => rev u h i j t w)) / k


section Uniform
variable {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (r : (n : ℕ) → J n → Fin n) (v : (n : ℕ) → J n → ℝ≥0)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    {D : ℝ} (card : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ) ≤ D*(n:ℝ)^2)
    [IsProbabilityMeasure ν] (hb : Matching.Standard ν B)
include noise card hb in
lemma stat_uniform (h : ℝ≥0) (g : Copy.Trace → ℝ) (mg : Measurable g)
    (hx : 0 ∈ interior (integrableExpSet (fun w => g (fun t => B t w)) ν))
    {δ : ℝ} (hd : 0 < δ) :
    HighProb P (fun n _ => {w | ∀ j, stat g (r n j) (v n j) h w ≤
      (∫ x, g (fun t => B t x) ∂ν) + δ}) := by
  obtain ⟨t,ht,hi,hm⟩ := tilt _ hx hd
  refine union_high P (J := J) (fun n _ j => {w | stat g (r n j) (v n j) h w ≤
    (∫ x, g (fun t => B t x) ∂ν) + δ}) card (fun n => exp (-(t*δ/2)*n))
    (fun _ => (exp_pos _).le) (Matching.poly_exp (by positivity)) ?_
  filter_upwards with n z j
  have H := rev_indep (noise n z) (v n j) h (r n j)
  have hs := rev_standard (noise n z) (v n j) h (r n j)
  have hu := iid_upper _ (mg.comp (Measurable.of_eval hb.meas)) ht hi hm
    (H.comp (fun _ => g) (fun _ => mg))
    (fun l => mg.comp (Measurable.of_eval (hs l).meas)) (by
      intro l
      rw [← Measure.map_map mg (Measurable.of_eval (hs l).meas), (hs l).path_law hb,
        Measure.map_map mg (Measurable.of_eval hb.meas)]) (Fin.pos (r n j))
  rw [← ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,ofReal_measureReal]
  simpa only [compl_ofPred,not_le,stat,Function.comp_apply] using hu
end Uniform

def size (F : Finset ℝ≥0) (f : Copy.Trace) :=
  ‖(F.image (· * 2)).restrict f‖

lemma size_meas (F : Finset ℝ≥0) : Measurable (size F) := by
  unfold size
  exact Measurable.norm (Measurable.of_eval fun _ => measurable_pi_apply _)

lemma le_size {a : ℝ≥0} (ha : a ∈ F) (f : Copy.Trace) : |f (a*2)| ≤ size F f := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm ((F.image (· * 2)).restrict f)
    ⟨a*2,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩

lemma moment (hb : Matching.Standard ν B) {g : Copy.Trace → ℝ} (mg : Measurable g)
    (F : Finset ℝ≥0) (d : ℝ) (hg : ∀ f, |g f| ≤ size F f ^ 2 + d) :
    0 ∈ interior (integrableExpSet (fun w => g (fun t => B t w)) ν) := by
  let I := F.image (· * 2)
  let Y := fun w => I.restrict (fun t => B t w)
  have my : Measurable Y := Measurable.of_eval fun i => hb.meas i
  have : IsGaussian (ν.map Y) := (hb.law.isGaussianProcess.hasGaussianLaw I).isGaussian_map
  obtain ⟨C,hC,hi⟩ := IsGaussian.exists_integrable_exp_sq (ν.map Y)
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Ioo_mem_nhds (neg_lt_zero.mpr hC) hC) ?_)
  intro t ht
  have h := (hi.comp_measurable my).const_mul (exp (C*d))
  refine h.mono' ((measurable_const.mul (mg.comp (Measurable.of_eval hb.meas))).exp.aestronglyMeasurable) ?_
  filter_upwards with w
  let f := fun t => B t w
  change ‖exp (t*g f)‖ ≤ exp (C*d) * exp (C * size F f ^ 2)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (abs_lt.mpr ht).le (hg f) (abs_nonneg _) hC.le).trans_eq (by ring)

def peakScore (c : ℝ) (F : Finset ℝ≥0) := gridMax (fun t (f : Copy.Trace) => f t) c F

lemma peak_meas (c : ℝ) (F : Finset ℝ≥0) : Measurable (peakScore c F) :=
  Global.measurable_peak (F := F) (X := fun a (f : Copy.Trace) => f (a*2) - c*a)
    fun _ _ => by fun_prop

lemma peak_bound (hne : F.Nonempty) {h : ℝ≥0} (hf : ∀ a ∈ F, a ≤ h) (c : ℝ)
    (f : Copy.Trace) : |peakScore c F f| ≤ size F f ^ 2 + (1 + |c| *h) := by
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup' hne
    (fun a => gridScore (fun t (f : Copy.Trace) => f t) c a f)
  rw [peakScore,gridMax,dite_eq_left hne,he,gridScore]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg a)]
  have hu := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hf a ha)) (abs_nonneg c)
  nlinarith [le_size ha f,sq_nonneg (size F f - 1/2)]

lemma fst_real [IsProbabilityMeasure μ] (E : Set (Driver k)) :
    (μ.prod μ).real {w | w.1 ∈ E} = μ.real E := by
  rw [measureReal_def,show {w : Copy.Pair k | w.1 ∈ E} = E ×ˢ (univ : Set (Driver k)) by
    ext; simp,Measure.prod_prod,measure_univ,mul_one]
  rfl

def avg (x : Fin k → ℝ) := (∑ j, x j) / k

lemma freq_tail [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t))
    (hb : Matching.Standard ν B) {h a : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (ha' : a ∈ F)
    (c : ℝ) (u : ℝ≥0) (i : Fin k) {z : ℝ} (hz : 0 ≤ z) :
    μ.real {w | z < |avg (wgt i u h F c a (ν.real (gridWin B c F a)) w)|} ≤
      2 * exp (-2*k*z^2/1^2) := by
  obtain ⟨hi,hp⟩ := sample_win ha hb hf ha' c u i
  have H := conditional_tail (Fin.pos i) zero_lt_one hz _ (sample_meas i u h)
    (Copy.row_indep_info i u h ha).symm (info_null μ i u h) _ (win_meas F c h a i)
    hi hp (fun _ _ => 1/(k:ℝ)) measurable_const
    (fun _ _ => le_of_eq (abs_of_nonneg (by positivity))) MeasurableSet.univ
  rw [← fst_real]
  simpa only [mem_univ,true_and,measureReal_def,measure_univ,ENNReal.toReal_one,Finset.sum_div,one_mul,← Finset.mul_sum,
    one_div,inv_mul_eq_div,avg,wgt,sample,mem_ofPred] using H

def pick (i : Fin k) (u h : ℝ≥0) (c : ℝ) (hne : F.Nonempty) (w : Driver k) (j : Fin k) :=
  gridChoice (rev u h i j) c F hne w

def freq (d : Fin k → ℝ≥0) (a : ℝ≥0) := avg (fun j => if a = d j then 1 else 0)

lemma freq_eq (ha : RawBM μ (fun t w => w t)) {h : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h)
    (c : ℝ) (u : ℝ≥0) (i : Fin k) (hne : F.Nonempty) :
    ∀ᵐ w ∂μ, ∀ a ∈ F, ∀ j, ∀ p : ℝ, wgt i u h F c a p w j =
      (if a = pick i u h c hne w j then 1 else 0) - p := by
  have hs := ae_all_iff.mpr (fun j => gridWin_unique
    (Global.rev_brownian (ha.standard (i,j)) ((u+h)*2)) c hne)
  filter_upwards [hs] with w hw a ha' j p
  have he : Copy.row i u h w ∈ win F c h a i j ↔ a = pick i u h c hne w j := by
    rw [← mem_preimage,win_eq hf ha']
    exact hw j a ha'
  simp [wgt,centered,indicator,he]
section Uniform
variable {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (r : (n : ℕ) → J n → Fin n) (v : (n : ℕ) → J n → ℝ≥0)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    {D : ℝ} (card : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ) ≤ D*(n:ℝ)^2)
    (hb : Matching.Standard ν B)
include noise card hb in
theorem freq_uniform {h : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (c : ℝ) (hne : F.Nonempty) :
    HighProb P (fun n _ => {w | ∀ j, ∀ a ∈ F,
      |freq (pick (r n j) (v n j) h c hne w) a - ν.real (gridWin B c F a)| ≤ zeta n ∧
      ∀ l, ∀ p : ℝ, wgt (r n j) (v n j) h F c a p w l =
        (if a = pick (r n j) (v n j) h c hne w l then 1 else 0) - p}) := by
  let G := fun a (n : ℕ) (_ : Start n) => {w : Driver n | ∀ j,
    |avg (wgt (r n j) (v n j) h F c a (ν.real (gridWin B c F a)) w)| ≤ zeta n}
  have H : ∀ a ∈ F, HighProb P (G a) := by
    intro a ha
    refine union_high P (J := J) (fun n _ j => {w |
      |avg (wgt (r n j) (v n j) h F c a (ν.real (gridWin B c F a)) w)| ≤ zeta n})
      card _ (fun _ => by positivity) (hoeffding_limit zero_lt_one) ?_
    filter_upwards with n z j
    simpa only [compl_ofPred,not_le] using freq_tail (noise n z) hb hf ha c (v n j)
      (r n j) (show 0 ≤ zeta n by unfold zeta; positivity)
  intro ε hε
  filter_upwards [highProb_finset F G H ε hε,eventually_gt_atTop 0] with n hn hn' z
  refine le_trans (measure_mono_ae ?_) (hn z)
  filter_upwards [ae_all_iff.mpr (fun j => freq_eq (noise n z) hf c (v n j) (r n j) hne)]
    with w hw
  apply mt
  intro he j a ha
  refine ⟨?_,hw j a ha⟩
  have hy : |avg (wgt (r n j) (v n j) h F c a (ν.real (gridWin B c F a)) w)| ≤ zeta n :=
    he a ha j
  simpa only [avg,hw j a ha,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr hn'.ne' : (n:ℝ) ≠ 0),freq] using hy

include noise card hb in
lemma proxy_uniform (A : (n : ℕ) → Start n → NormalMap n n) (y : (n : ℕ) → Start n → V n)
    {h : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (c : ℝ) {K : ℝ} (hk : 0 < K) :
    HighProb (fun n z => Copy.sampleLaw (P n z) (J n))
      (fun n z => {w | ∀ a ∈ F, ∀ j,
        |∑ l, weight (r n j) (v n j) h K (A n z) (y n z) a (Copy.select j w) l *
          wgt (r n j) (v n j) h F c a (ν.real (gridWin B c F a)) w.1 l| ≤ zeta n}) := by
  let E := fun a (n : ℕ) (z : Start n) (j : J n) => {w : Copy.Pair n |
    |∑ l, weight (r n j) (v n j) h K (A n z) (y n z) a w l *
      wgt (r n j) (v n j) h F c a (ν.real (gridWin B c F a)) w.1 l| ≤ zeta n}
  apply highProb_finset F (fun a n z => {w | ∀ j, Copy.select j w ∈ E a n z j})
  intro a ha
  refine union_high _ (fun n z j => Copy.select j ⁻¹' E a n z j) card _
    (fun _ => by positivity) (hoeffding_limit hk) ?_
  filter_upwards with n z j
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _)
    ((Copy.select_preserving (μ := P n z) j).measure_preimage_le (E a n z j)ᶜ)) ?_
  have H := proxy_tail (noise n z) hb hf ha c (v n j) (r n j) (A n z) (y n z)
    hk (show 0 ≤ zeta n by unfold zeta; positivity) MeasurableSet.univ
  simpa [E,compl_ofPred,measureReal_def] using H
end Uniform

/-- Extend the good-column load by zero. A pair outside the good square
then costs at most twice the cutoff. -/
def cut (S : Finset (Fin k)) (C : Fin k → ℝ) (j : Fin k) := if j ∈ S then C j else 0

lemma pair_error (hk : 0 < k) (S : Finset (Fin k)) (C w : Fin k → ℝ)
    (P : Cell k → ℝ) {K : ℝ} (hK : 0 ≤ K) (hp : ∀ e, |P e| ≤ K)
    (hc : ∀ j ∈ S, C j ∈ Icc (0:ℝ) K) (hw : ∀ j, |w j| ≤ 1) :
    |avg (fun j => w j * cut S C j) - avg w * avg (cut S C) - ∑ j, coeff P j * w j| ≤
      (∑ e ∈ S ×ˢ S, |P e - (C e.1 - C e.2)|) / (k:ℝ)^2 +
      4*K*(1 - S.card/(k:ℝ)) := by
  let X := cut S C
  let L := fun e : Cell k => w e.1 * (X e.1 - X e.2 - P e)
  have hx (j) : X j ∈ Icc (0:ℝ) K := by
    unfold X cut
    split
    · exact hc _ ‹_›
    · exact ⟨le_rfl,hK⟩
  have h1 : ∑ e ∈ S ×ˢ S, |L e| ≤ ∑ e ∈ S ×ˢ S, |P e - (C e.1 - C e.2)| := by
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp he
    rw [show L e = w e.1 * (C e.1 - C e.2 - P e) by simp [L,X,cut,ha,hb],
      abs_mul,abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw _)
  have h2 : ∑ e ∈ Finset.univ \ (S ×ˢ S), |L e| ≤
      ((k:ℝ)^2 - (S.card:ℝ)^2) * (2*K) := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => 2*K) ?_) ?_
    · intro e _
      unfold L
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw _)).trans ?_
      exact (abs_sub _ _).trans (by
        have ht := abs_le.mpr (show -K ≤ X e.1 - X e.2 ∧ X e.1 - X e.2 ≤ K by
          constructor <;> linarith [(hx e.1).1,(hx e.1).2,(hx e.2).1,(hx e.2).2])
        linarith [hp e])
    · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Nat.cast_sub (Finset.card_le_card (Finset.subset_univ _))]
      simp [sq]
  have he : avg (fun j => w j * cut S C j) - avg w * avg (cut S C) -
      ∑ j, coeff P j * w j = (∑ e, L e) / (k:ℝ)^2 := by
    simp only [avg,coeff,Fintype.sum_prod_type,L,X,← Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp_rw [mul_sub,Finset.sum_sub_distrib,← mul_assoc, mul_comm (w _) (k:ℝ),
      mul_assoc (k:ℝ),← Finset.mul_sum,← Finset.sum_mul,div_mul_eq_mul_div,
      ← Finset.sum_div,mul_comm (w _) (∑ _, _)]
    field_simp
  rw [he,abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [← Finset.sum_sdiff (Finset.subset_univ (S ×ˢ S)),add_comm,add_div]
  refine add_le_add (div_le_div_of_nonneg_right h1 (sq_nonneg _)) ?_
  refine (div_le_div_of_nonneg_right h2 (sq_nonneg _)).trans ?_
  field_simp
  nlinarith [mul_nonneg hK (sq_nonneg ((k:ℝ)-S.card))]

open Median


/-- The regulator can be chosen independently of the normal map used for
the copies. This lets the column estimate use the transpose of the very
same push, without assuming uniqueness of the individual boundary loads. -/
structure Flow (k : ℕ) where
  base : NormalMap k k
  L : Input k → ℝ≥0 → E k
  regulates : ∀ {x}, x ∈ relativeBody k k → ∀ w,
    Regulates k w (base.X (x,w)) (L (x,w))

instance : Coe (Flow k) (NormalMap k k) := ⟨Flow.base⟩

def native (S : NormalMap k k) : Flow k :=
  ⟨S,fun b t => S.L b t,fun hx w => S.regulates hx w⟩

/- The deterministic part of Median uses only Regulates on the original
path. Keep the copy statistic, exceptional cell counts and matching law
unchanged, and carry the specified regulator through its proof. -/
section Regulator
variable (i : Fin k) (u h : ℝ≥0) (K : ℝ) (S : Flow k) (x : V k)
def pushInc (w : Driver k) (s t : ℝ≥0) : E k := S.L (x,w) t - S.L (x,w) s
def full (w : Driver k) := pushInc S x w (u-1) (u+h)
def force (w : Driver k) (a : ℝ≥0) := C (pushInc S x w (u+(h-a)) (u+h))
def goodCols (w : Driver k) := Finset.univ.filter fun j => C (full u h S x w) j ≤ K
def excluded (w : Driver k) := Finset.univ.filter fun r => K < R (full u h S x w) r

variable {K u h S x} {w : Driver k} {ξ : ℝ}

lemma push_nonneg (hx : x ∈ relativeBody k k) {s t : ℝ≥0} (hst : s ≤ t) (c : Cell k) :
    0 ≤ pushInc S x w s t c :=
  sub_nonneg.mpr ((S.regulates hx w).mono c hst)

lemma loads (hx : x ∈ relativeBody k k) {s t : ℝ≥0} (hs : u-1 ≤ s)
    (hst : s ≤ t) (ht : t ≤ u+h) (r q : Fin k) :
    R (pushInc S x w s t) r ≤ R (full u h S x w) r ∧
    C (pushInc S x w s t) q ≤ C (full u h S x w) q ∧
    0 ≤ C (pushInc S x w s t) q ∧ 0 ≤ G (pushInc S x w s t) := by
  have hm (c : Cell k) : pushInc S x w s t c ≤ full u h S x w c :=
    sub_le_sub ((S.regulates hx w).mono c ht) ((S.regulates hx w).mono c hs)
  have hn := push_nonneg (S := S) (w := w) hx hst
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hm _) (by positivity),
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hm _) (by positivity),
    div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by positivity),
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _) (by positivity)⟩

lemma equation (hx : x ∈ relativeBody k k) (S : Flow k) (w : Driver k)
    (s t : ℝ≥0) (r q : Fin k) :
    translate k (S.base.X (x,w) t) (r,q) - translate k (S.base.X (x,w) s) (r,q) =
    «Π» k (w t - w s) (r,q) + pushInc S x w s t (r,q) -
    R (pushInc S x w s t) r - C (pushInc S x w s t) q + G (pushInc S x w s t) := by
  have e := congrArg (fun z : E k => z (r,q)) ((S.regulates hx w).inc s t)
  simp only [PiLp.sub_apply,PiLp.add_apply] at e
  rw [show «Π» k (S.L (x,w) t - S.L (x,w) s) (r,q) = _ from
    proj_apply (S.L (x,w) t - S.L (x,w) s) r q] at e
  simp only [translate,PiLp.add_apply,add_sub_add_left_eq_sub,e,R,C,G,pushInc,PiLp.sub_apply]
  ring

lemma no_push (hx : x ∈ relativeBody k k) (he : accurate u h ξ w)
    (hξ : ξ ≤ K) (hK : 0 < K) {r q : Fin k}
    (hr : r ∉ excluded u h K S x w) (hq : q ∈ goodCols u h K S x w)
    (hs : w ∈ tests u h K (r,q)) (a : ℝ≥0) :
    pushInc S x w (u+(h-a)) (u+h) (r,q) = 0 := by
  have hr' : R (full u h S x w) r ≤ K := by simpa [excluded] using hr
  have hq' : C (full u h S x w) q ≤ K := (Finset.mem_filter.mp hq).2
  obtain ⟨rise,hold⟩ := hs
  apply sub_eq_zero.mpr
  apply (S.regulates hx w).flat (r,q) _ _ (add_le_add_right tsub_le_self _)
  intro t ht
  have hut : u ≤ t := le_trans le_self_add ht.1.le
  have hst : u-1 ≤ t := le_trans tsub_le_self hut
  have nonneg := ((S.regulates hx w).inside (u-1)).1 (r,q)
  change 0 ≤ translate k (S.base.X (x,w) (u-1)) (r,q) at nonneg
  obtain ⟨hrb,hcb,_,hg⟩ := loads (S := S) (w := w) hx le_rfl hst ht.2 r q
  have hm := (abs_le.mp (he _ _ le_rfl hst ht.2 (r,q))).2
  have hd := (abs_le.mp (hold t ⟨hut,ht.2⟩)).1
  have hp := push_nonneg (S := S) (w := w) hx hst (r,q)
  dsimp only at rise hd
  exact ne_of_gt (by linarith [equation hx S w (u-1) t r q])

lemma excluded_small (hk : 0 < k) (hx : x ∈ relativeBody k k) {T : ℝ}
    (hg : G (full u h S x w) ≤ T) (hK : 0 < K) (ht : 10*T ≤ K) :
    10 * (excluded u h K S x w).card ≤ k := by
  let z := full u h S x w
  let E := excluded u h K S x w
  have hn (r : Fin k) : 0 ≤ R z r := div_nonneg
    (Finset.sum_nonneg fun _ _ => push_nonneg hx (le_trans tsub_le_self le_self_add) _) (by positivity)
  have hsum : (E.card : ℝ)*K ≤ k * G z := by
    calc
      _ = ∑ _r ∈ E, K := by simp
      _ ≤ ∑ r ∈ E, R z r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.le
      _ ≤ ∑ r, R z r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => hn r)
      _ = _ := by simp only [R,← Finset.sum_div,G,total]; field_simp
  have h : 10*(E.card : ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ hK
    change G z ≤ T at hg
    nlinarith [mul_le_mul_of_nonneg_left (show 10 * G z ≤ K by linarith) (Nat.cast_nonneg (α:=ℝ) k)]
  exact_mod_cast h

variable {b : Copy.Pair k} {a : ℝ≥0} {i : Fin k}

lemma reading_error (hx : x ∈ relativeBody k k) (he : accurate u h ξ b.1)
    (hξ : ξ ≤ K) (hK : 0 < K) {r q : Fin k}
    (hr : r ∉ excluded u h K S x b.1) (hq : q ∈ goodCols u h K S x b.1)
    (hs : b.1 ∈ tests u h K (r,q)) (hb : (r,q) ∉ badCells i u h S x b a ξ) :
    let z := pushInc S x b.1 (u+(h-a)) (u+h)
    |reading i u h S x a (r,q) b - (R z r + C z q - G z)| ≤ 3*ξ := by
  have hp := no_push hx he hξ hK hr hq hs a
  have hm := abs_le.mp (he (u+(h-a)) (u+h) (le_trans tsub_le_self le_self_add)
    (add_le_add_right tsub_le_self _) le_rfl (r,q))
  have hn := equation hx S b.1 (u+(h-a)) (u+h) r q
  rw [hp] at hn
  simp only [translate,PiLp.add_apply] at hn
  have h1 := abs_le.mp (le_of_not_gt (show ¬ ξ < |Copy.delta i u h S x h b (r,q)| from
    fun h1 => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h1⟩)))
  have h2 := abs_le.mp (le_of_not_gt (show ¬ ξ < |Copy.delta i u h S x (h-a) b (r,q)| from
    fun h2 => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h2⟩)))
  simp only [Copy.delta,PiLp.sub_apply] at h1 h2
  dsimp only [reading]
  rw [abs_le]
  constructor <;> linarith

lemma force_abs (hx : x ∈ relativeBody k k) {e : Cell k}
    (hgood : e ∈ goodCols u h K S x w ×ˢ goodCols u h K S x w) :
    |force u h S x w a e.1 - force u h S x w a e.2| ≤ K := by
  have hf (q) (hq : q ∈ goodCols u h K S x w) :
      0 ≤ force u h S x w a q ∧ force u h S x w a q ≤ K := by
    have H := loads (S := S) (w := w) (u := u) (h := h) hx
      (le_trans tsub_le_self le_self_add) (add_le_add_right (tsub_le_self (a := h) (b := a)) u)
      le_rfl q q
    exact ⟨H.2.2.1,H.2.1.trans (Finset.mem_filter.mp hq).2⟩
  obtain ⟨hj,hl⟩ := Finset.mem_product.mp hgood
  rw [abs_le]
  constructor <;> linarith [hf _ hj,hf _ hl]

def badPairs (i : Fin k) (u h : ℝ≥0) (K : ℝ) (S : Flow k) (x : V k)
    (b : Copy.Pair k) (a : ℝ≥0) (ξ p : ℝ) :=
  Matching.exceptional (tests u h K) i (excluded u h K S x b.1) b.1 ∪
    exceptions (badCells i u h S x b a ξ) p

variable {p : ℝ}

theorem proxy_error (hx : x ∈ relativeBody k k) (he : accurate u h ξ b.1)
    (hξ : ξ ≤ K) (h0 : 0 < ξ) (hK : 0 < K)
    (hm : b.1 ∈ Matching.good (tests u h K) p i (Matching.size k)) {e : Cell k}
    (hg : e ∈ goodCols u h K S x b.1 ×ˢ goodCols u h K S x b.1)
    (hb : e ∉ badPairs i u h K S x b a ξ p) :
    |proxy i u h K S x a e b - (force u h S x b.1 a e.1 - force u h S x b.1 a e.2)| ≤ 6*ξ := by
  by_cases hd : e.1 = e.2
  · simp [proxy,hd,h0.le]
  let s := rows i u h K e b.1
  let E := excluded u h K S x b.1
  let B := badCells i u h S x b a ξ
  let F := failures B e
  have h1 : 3*(s ∩ E).card < s.card := by
    apply lt_of_not_ge
    intro hh
    exact hb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hh⟩))
  have h2 : 6 * F.card < s.card := by
    by_contra! hn
    have hle : (s.card:ℝ) ≤ 6 * F.card := by exact_mod_cast hn
    have hlo : p * k / 2 ≤ (s.card:ℝ) := hm.1 e hd
    have hbad : p*k ≤ 12 * (F.card:ℝ) := by linarith
    exact hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩))
  let t := (s \ E) \ F
  have ht : t ∈ majority s := by
    refine (show t ∈ majority s ↔ t ⊆ s ∧ s.card < 2*t.card by simp [majority]).mpr ⟨Finset.sdiff_subset.trans Finset.sdiff_subset,?_⟩
    have := Finset.le_card_sdiff F (s \ E)
    unfold t
    have H := Finset.card_sdiff_add_card_inter (s := s) (t := E)
    omega
  rw [proxy,ite_eq_right hd]
  refine (clip_bound (force_abs hx hg)).trans (median_bound ht ?_)
  intro r hr
  obtain ⟨hr,hf⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hr,hE⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hj,hl⟩ := (Finset.mem_filter.mp hr).2
  have hb' : (r,e.1) ∉ B ∧ (r,e.2) ∉ B := by simpa [F, failures] using hf
  obtain ⟨gj,gl⟩ := Finset.mem_product.mp hg
  have hA := abs_le.mp (reading_error hx he hξ hK hE gj hj hb'.1)
  have hB := abs_le.mp (reading_error hx he hξ hK hE gl hl hb'.2)
  unfold force
  rw [abs_le]
  constructor <;> linarith

lemma badPairs_count (hk : 0 < k) (hx : x ∈ relativeBody k k) {T : ℝ}
    (hg : G (full u h S x b.1) ≤ T) (hK : 0 < K) (ht : 10*T ≤ K) (hp : 0 < p)
    (hm : b.1 ∈ Matching.good (tests u h K) p i (Matching.size k))
    (hc : ∀ t ≤ h, ‖Copy.delta i u h S x t b‖^2 ≤ Copy.threshold k) :
    ((badPairs i u h K S x b a (tol k) p).card : ℝ) ≤ (8+48/p) * (k:ℝ)^(17/10:ℝ) := by
  let B := badCells i u h S x b a (tol k)
  have hr : (k:ℝ) ^ (3/2:ℝ) ≤ (k:ℝ)^(17/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
  have h1 := hm.2 _ (excluded_small hk hx hg hK ht)
  have h2 : ((exceptions B p).card:ℝ) ≤ 48/p * (k:ℝ)^(17/10:ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    have hl : (B.card:ℝ) ≤ 2 * (k:ℝ)^(17/10:ℝ) := cells_scale hk hc
    have he := exception_count B (p := p) hk
    rw [mul_right_comm (48/p),div_mul_cancel₀ _ hp.ne']
    linarith
  have hs : Real.sqrt k * (k:ℝ) = (k:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one (by positivity)]
    norm_num
  unfold badPairs
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add,add_mul]
  refine add_le_add ?_ h2
  have hl := Matching.size_bound hk
  rw [mul_assoc (8:ℝ),hs] at hl
  exact (Nat.cast_le.mpr h1.le).trans (hl.trans (by gcongr))

def meanError (i : Fin k) (u h : ℝ≥0) (K : ℝ) (S : Flow k) (x : V k)
    (b : Copy.Pair k) (a : ℝ≥0) :=
  (∑ e ∈ goodCols u h K S x b.1 ×ˢ goodCols u h K S x b.1,
    |proxy i u h K S x a e b - (force u h S x b.1 a e.1 - force u h S x b.1 a e.2)|) / (k:ℝ)^2

theorem mean_bound (hk : 0 < k) (hx : x ∈ relativeBody k k) {T : ℝ}
    (hg : G (full u h S x b.1) ≤ T) (hK : 0 < K) (ht : 10*T ≤ K) (hp : 0 < p)
    (hm : b.1 ∈ Matching.good (tests u h K) p i (Matching.size k))
    (hc : ∀ t ≤ h, ‖Copy.delta i u h S x t b‖^2 ≤ Copy.threshold k)
    (he : accurate u h (tol k) b.1) (hξ : tol k ≤ K) (a : ℝ≥0) :
    meanError i u h K S x b a ≤ rate K p k := by
  let A := goodCols u h K S x b.1 ×ˢ goodCols u h K S x b.1
  let B := badPairs i u h K S x b a (tol k) p
  let f := fun e : Cell k => |proxy i u h K S x a e b -
    (force u h S x b.1 a e.1 - force u h S x b.1 a e.2)|
  have h0 := tol_pos hk
  have h1 : ∑ e ∈ A, f e ≤ ∑ e ∈ A, (6*tol k + if e ∈ B then 2*K else 0) := by
    refine Finset.sum_le_sum fun e he' => ?_
    split
    · exact (abs_sub _ _).trans ((add_le_add (proxy_abs _ _ _ hK.le)
        (force_abs hx he')).trans (by linarith))
    · rename_i hb
      rw [add_zero]
      exact proxy_error hx he hξ h0 hK hm he' hb
  have h2 : (A.card:ℝ) ≤ (k:ℝ)^2 := by
    have hh := Finset.card_le_univ A
    simp only [Fintype.card_prod,Fintype.card_fin] at hh
    rw [sq]; exact_mod_cast hh
  have h3 : ((A.filter fun e => e ∈ B).card:ℝ) ≤ (8+48/p)*(k:ℝ)^(17/10:ℝ) := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (t := B) ?_)).trans
      (badPairs_count hk hx hg hK ht hp hm hc)
    exact fun _ h => (Finset.mem_filter.mp h).2
  change (∑ e ∈ A, f e) / _ ≤ _
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 6*tol k))
    (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2*K))).trans_eq ?_
  have hpow : (k:ℝ)^(-3/10:ℝ) * (k:ℝ)^2 = (k:ℝ)^(17/10:ℝ) := by
    rw [show (k:ℝ)^2 = (k:ℝ)^(2:ℝ) by simp,← Real.rpow_add (by positivity)]
    norm_num
  unfold Median.rate
  rw [add_mul (6 * tol k), mul_assoc (2*K*(8+48/p)), hpow]
  ring

end Regulator
section Uniform
variable {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (A : (n : ℕ) → Start n → Flow n) (y : (n : ℕ) → Start n → V n)
    (r : (n : ℕ) → J n → Fin n) (v : (n : ℕ) → J n → ℝ≥0)

private lemma lift_first (E : (n : ℕ) → Start n → Set (Driver n)) (he : HighProb P E) :
    HighProb (fun n z => Copy.sampleLaw (P n z) (J n))
      (fun n z => {w | w.1 ∈ E n z}) := by
  intro ε hε
  filter_upwards [he ε hε] with n hn z
  have mp : MeasurePreserving Prod.fst (Copy.sampleLaw (P n z) (J n)) (P n z) :=
    measurePreserving_fst
  exact (mp.measure_preimage_le (E n z)ᶜ).trans (hn z)

private theorem matching_uniform (h : ℝ≥0) (hk : 0 < K)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    (hu : ∀ n j, 1 ≤ v n j) {D : ℝ}
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (n : ℝ)^2) :
    ∃ p : ℝ, 0 < p ∧ HighProb P (fun n _ => ⋂ j,
      Matching.good (tests (v n j) h K) p (r n j) (Matching.size n)) :=
  Matching.matching_brownian P (fun _ _ t w => w t) r v noise
    (by intros; fun_prop) (fun n _ c t =>
      (show Continuous (fun w : Driver n => w t c) by fun_prop).measurable) hu h hk card

set_option maxHeartbeats 250000 in
/-- The same event certifies every lag. Selection never uses the good-column set. -/
theorem medianMeanError {T K : ℝ} (hT : 0 < T) (hK : 10*T < K) (hh : 0 < h)
    (init : ∀ᶠ n in atTop, ∀ z, y n z ∈ relativeBody n n)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    (hu : ∀ n j, 1 ≤ v n j)
    {D : ℝ} (hd : 0 ≤ D)
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (n : ℝ)^2) :
    ∃ p : ℝ, 0 < p ∧ Tendsto (rate K p) atTop (𝓝 0) ∧
      HighProb (fun n z => Copy.sampleLaw (P n z) (J n))
        (fun n z => {w | ∀ j, G (full (v n j) h (A n z) (y n z) w.1) ≤ T →
          ∀ a : ℝ≥0, meanError (r n j) (v n j) h K (A n z) (y n z) (Copy.select j w) a
            ≤ rate K p n}) := by
  have hk : 0 < K := by linarith
  obtain ⟨p,hp,hm⟩ := matching_uniform P r v h hk noise hu card
  have hc := Copy.allCopiesClose h P (fun n z => (A n z).base) y r v hh hd card init (Eventually.of_forall noise)
  have he := projection_uniform P v h noise hu hd card
  have hw := highProb_inter hc (lift_first (J := J) P _ (highProb_inter hm he))
  refine ⟨p,hp,rate_limit _ _,?_⟩
  intro ε hε
  filter_upwards [hw ε hε,init,eventually_gt_atTop 0,tol_limit.eventually (gt_mem_nhds hk)]
    with n hn hx hn0 hξ z
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hn z)
  intro w hw' j hg a
  have hmatch := mem_iInter.mp hw'.2.1 j
  exact mean_bound (i := r n j) (u := v n j) (h := h) (S := A n z) (x := y n z)
    (b := Copy.select j w) hn0 (hx z) hg hk hK.le hp hmatch (hw'.1 j) (hw'.2.2 j) hξ.le a

end Uniform

lemma cut_bounds {u h : ℝ≥0} {S : Flow k} {x : V k} (hx : x ∈ relativeBody k k)
    (w : Driver k) (a : ℝ≥0) (K : ℝ) :
    ∀ j ∈ goodCols u h K S x w, force u h S x w a j ∈ Icc (0:ℝ) K := by
  intro j hj
  have H := loads (S := S) (w := w) hx
    (show u-1 ≤ u+(h-a) from (tsub_le_self).trans le_self_add)
    (add_le_add_right (tsub_le_self : h-a ≤ h) u) le_rfl j j
  exact ⟨H.2.2.1,H.2.1.trans (Finset.mem_filter.mp hj).2⟩

lemma avg_cut {S : Finset (Fin k)} {C : Fin k → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ j ∈ S, C j ∈ Icc (0:ℝ) K) : |avg (cut S C)| ≤ K := by
  by_cases hk : k = 0
  · simp [avg,hk,hK]
  rw [avg,abs_div,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (j : Fin k) (_ : j ∈ Finset.univ) : |cut S C j| ≤ K := by
    unfold cut
    split
    · rename_i hj
      rw [abs_of_nonneg (hc j hj).1]
      exact (hc j hj).2
    · simpa
  simpa [mul_comm] using Finset.sum_le_sum h

def weighted (i : Fin k) (u h : ℝ≥0) (S : Flow k) (x : V k)
    (F : Finset ℝ≥0) (c : ℝ) (p : ℝ≥0 → ℝ) (T K δ : ℝ) (w : Driver k) :=
  G (full u h S x w) ≤ T → ∀ a ∈ F,
    |avg (fun j => wgt i u h F c a (p a) w j *
      cut (goodCols u h K S x w) (force u h S x w a) j)| ≤
        4*K*Dyadic.badFrac (C (full u h S x w)) K + δ
section Uniform
variable {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (r : (n : ℕ) → J n → Fin n) (v : (n : ℕ) → J n → ℝ≥0)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    {D : ℝ} (card : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ) ≤ D*(n:ℝ)^2)
    [IsProbabilityMeasure ν] (hb : Matching.Standard ν B)
variable (A : (n : ℕ) → Start n → Flow n) (y : (n : ℕ) → Start n → V n)

lemma descend {E : (n : ℕ) → Start n → Set (Driver n)}
    (hh : HighProb (fun n z => Copy.sampleLaw (P n z) (J n))
      (fun n z => {w | w.1 ∈ E n z})) : HighProb P E := by
  intro ε hε
  filter_upwards [hh ε hε] with n hn z
  have H := hn z
  rw [Copy.sampleLaw,show {w : Copy.Samples n (J n) | w.1 ∈ E n z}ᶜ =
    (E n z)ᶜ ×ˢ univ by ext; simp,Measure.prod_prod,measure_univ,mul_one] at H
  exact H

include noise card hb in
theorem weighted_uniform {h : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (c : ℝ) (hne : F.Nonempty)
    {T K δ : ℝ} (hT : 0 < T) (hK : 10*T < K) (hh : 0 < h) (hδ : 0 < δ)
    (init : ∀ᶠ n in atTop, ∀ z, y n z ∈ relativeBody n n)
    (hu : ∀ n j, 1 ≤ v n j) (hd : 0 ≤ D) :
    HighProb P (fun n z => {w | ∀ j, weighted (r n j) (v n j) h (A n z) (y n z)
      F c (fun a => ν.real (gridWin B c F a)) T K δ w}) := by
  have hk : 0 < K := by linarith
  obtain ⟨p,_,hl,hm⟩ := medianMeanError P A y r v hT hK hh init noise hu hd card
  have hp := proxy_uniform P r v noise card hb (fun n z => (A n z).base) y hf c hk
  have he := freq_uniform P r v noise card hb hf c hne
  have ht : Tendsto (fun n => rate K p n + zeta n + zeta n * K) atTop (𝓝 0) := by
    simpa using (hl.add zeta_limit).add (zeta_limit.mul_const K)
  apply descend (J := J)
  intro ε hε
  have half := ENNReal.half_pos hε.ne'
  filter_upwards [he (ε/2) half, (highProb_inter hm hp) (ε/2) half,init,
    ht.eventually (gt_mem_nhds hδ)] with n hn hw hx ht' z
  have mp : MeasurePreserving Prod.fst (Copy.sampleLaw (P n z) (J n)) (P n z) :=
    measurePreserving_fst
  have h1 := (mp.measure_preimage_le _).trans (hn z)
  have h2 := hw z
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ε)))
  apply compl_subset_compl.mp
  simp only [compl_union,← preimage_compl,compl_compl]
  intro w H j hg a ha
  let q := ν.real (gridWin B c F a)
  let W := wgt (r n j) (v n j) h F c a q w.1
  have ht0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (r n j)).ne'
  have hw' : |avg W| ≤ zeta n := by
    have hp' := H.1 j a ha
    simpa only [W,avg,hp'.2,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ ht0,freq,q] using hp'.1
  have hc := cut_bounds (u := v n j) (h := h) (S := A n z) (hx z) w.1 a K
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,by simp [q]⟩
  have H0 := pair_error (Fin.pos (r n j)) _ _ W
    (fun e => proxy (r n j) (v n j) h K (A n z) (y n z) a e (Copy.select j w))
    hk.le (fun e => proxy_abs a e _ hk.le) hc (fun l => centered_abs hq _ _ l)
  have H1 := (abs_le.mp H0)
  have H2 := abs_le.mp (H.2.2 a ha j)
  have H3 := abs_le.mp ((abs_mul _ _).le.trans (mul_le_mul hw' (avg_cut hk.le hc)
    (abs_nonneg _) ((abs_nonneg _).trans hw')))
  have H4 := H.2.1 j hg a
  rw [Dyadic.badFrac_eq_one_sub (Fin.pos (r n j))]
  simp only [meanError,weight,goodCols,Copy.select,W,q] at H1 H2 H3 H4 ⊢
  have alg {a b d e f g z t : ℝ} (h1 : -(e+f) ≤ a-b-d ∧ a-b-d ≤ e+f)
      (h2 : -z ≤ d ∧ d ≤ z) (h3 : -g ≤ b ∧ b ≤ g) (h4 : e ≤ t)
      (h5 : t + z + g < δ) : |a| ≤ f + δ := by
    rw [abs_le]; constructor <;> linarith
  exact alg H1 H2 H3 H4 ht'
end Uniform

lemma avg_le {f g : Fin k → ℝ} (H : ∀ j, f j ≤ g j) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j _ => H j)) (Nat.cast_nonneg _)

lemma avg_add (f g : Fin k → ℝ) : avg (fun j => f j + g j) = avg f + avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

lemma avg_sub (f g : Fin k → ℝ) : avg (fun j => f j - g j) = avg f - avg g := by
  simp only [avg,Finset.sum_sub_distrib,sub_div]

lemma avg_mul (a : ℝ) (g : Fin k → ℝ) : avg (fun j => a * g j) = a * avg g := by
  simp only [avg,← Finset.mul_sum,mul_div_assoc]

lemma avg_const (hk : 0 < k) (a : ℝ) : avg (fun _ : Fin k => a) = a := by
  simp [avg,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne' : (k:ℝ) ≠ 0)]

lemma regroup (d : Fin k → ℝ≥0) (hd : ∀ j, d j ∈ F) (f : ℝ≥0 → Fin k → ℝ) :
    avg (fun j => f (d j) j) =
      ∑ a ∈ F, avg (fun j => (if a = d j then (1:ℝ) else 0) * f a j) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm (s := F)]
  simp [ite_mul,hd]

lemma regroup_const (d : Fin k → ℝ≥0) (hd : ∀ j, d j ∈ F) (f : ℝ≥0 → ℝ) :
    avg (fun j => f (d j)) = ∑ a ∈ F, freq d a * f a := by
  rw [regroup d hd (fun a _ => f a)]
  simp only [freq,avg,← Finset.sum_mul,div_mul_eq_mul_div]

def inc (i : Fin k) (u h : ℝ≥0) (w : Driver k) (j : Fin k) (a : ℝ≥0) :=
  «Π» k (w (u+h) - w (u+(h-a))) (i,j)

lemma close_inc (i : Fin k) {u h : ℝ≥0} {w : Driver k} (hw : accurate u h (tol k) w)
    (j : Fin k) {a : ℝ≥0} (ha : a ≤ h) :
    |rev u h i j (a*2) w - inc i u h w j a| ≤ tol k := by
  rw [rev_eval ha]
  exact hw _ _ (tsub_le_self.trans le_self_add) (add_le_add_right tsub_le_self _) le_rfl _

def gain (i : Fin k) (u h : ℝ≥0) (w : Driver k) (d : Fin k → ℝ≥0) :=
  avg (fun j => inc i u h w j (d j))

def second (i : Fin k) (u h : ℝ≥0) (w : Driver k) (F : Finset ℝ≥0) :=
  avg (fun j => Global.peak F fun a => (inc i u h w j a)^2)

lemma second_le (i : Fin k) {u h : ℝ≥0} {w : Driver k} (hw : accurate u h (tol k) w)
    (ht : tol k ≤ 1) (hne : F.Nonempty) (hf : ∀ a ∈ F, a ≤ h) :
    second i u h w F ≤ 2*stat (fun f => size F f ^ 2) i u h w + 2 := by
  change _ ≤ 2 * avg (fun j => size F (fun t => rev u h i j t w) ^ 2) + 2
  rw [← avg_mul]
  conv_rhs => rhs; rw [← avg_const (Fin.pos i) 2]
  rw [← avg_add]
  apply avg_le
  intro j
  rw [Global.peak,dite_eq_left hne,Finset.sup'_le_iff]
  intro a ha
  have he := (close_inc i hw j (hf a ha)).trans ht
  have ht' := le_size ha (fun t => rev u h i j t w)
  have hi := abs_le.mp he
  have hr := abs_le.mp ht'
  dsimp only at hr ⊢
  have h1 := sq_le_sq.mpr (show |inc i u h w j a| ≤ |size F (fun t => rev u h i j t w) + 1| by
    exact le_trans (abs_le.mpr (by constructor <;> linarith)) (le_abs_self _))
  nlinarith [sq_nonneg (size F (fun t => rev u h i j t w) - 1)]

lemma gain_bound (i : Fin k) {u h : ℝ≥0} {w : Driver k} (hw : accurate u h (tol k) w)
    (hne : F.Nonempty) (hf : ∀ a ∈ F, a ≤ h) (c : ℝ)
    (hp : ∀ a ∈ F, |freq (pick i u h c hne w) a - ν.real (gridWin B c F a)| ≤ zeta k)
    {δ : ℝ} (hs : |stat (peakScore c F) i u h w - gridGain ν B c F| ≤ δ) :
    |gain i u h w (pick i u h c hne w) -
      (gridGain ν B c F + c*gridLength ν B c F)| ≤
      tol k + δ + (∑ a ∈ F, |c*(a:ℝ)|) * zeta k := by
  let d := pick i u h c hne w
  have hd (j) : d j ∈ F := (gridChoice_spec (rev u h i j) c hne w).1
  have hm (j) : peakScore c F (fun t => rev u h i j t w) =
      rev u h i j (d j*2) w - c*d j := by
    change gridMax (rev u h i j) c F w = gridScore (rev u h i j) c (d j) w
    apply le_antisymm _ (gridScore_le_max _ _ (hd j) _)
    rw [gridMax,dite_eq_left hne,Finset.sup'_le_iff]
    exact (gridChoice_spec (rev u h i j) c hne w).2
  have he : |gain i u h w d - (stat (peakScore c F) i u h w +
      avg (fun j => c*(d j:ℝ)))| ≤ tol k := by
    change |avg _ - (avg (fun j => peakScore c F (fun t => rev u h i j t w)) + _)| ≤ _
    rw [← avg_add,← avg_sub]
    simp only [hm,sub_add_cancel,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hk := Fin.pos i
    rw [div_le_iff₀ (by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [abs_sub_comm,mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => close_inc i hw j (hf _ (hd j)))
  have hl : |avg (fun j => c*(d j:ℝ)) - c*gridLength ν B c F| ≤
      (∑ a ∈ F, |c*(a:ℝ)|) * zeta k := by
    rw [regroup_const d hd (fun a => c*(a:ℝ)),gridLength,Finset.mul_sum,← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro a ha
    convert mul_le_mul_of_nonneg_left (hp a ha) (abs_nonneg (c*(a:ℝ))) using 1
    rw [← abs_mul]
    unfold d
    congr 1
    ring
  change |gain i u h w d - _| ≤ _
  rw [abs_le] at *
  constructor <;> linarith
section Uniform
variable {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (r : (n : ℕ) → J n → Fin n) (v : (n : ℕ) → J n → ℝ≥0)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    {D : ℝ} (card : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ) ≤ D*(n:ℝ)^2)
    [IsProbabilityMeasure ν] (hb : Matching.Standard ν B)
include noise card hb in
theorem gain_uniform {h : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (c : ℝ) (hne : F.Nonempty)
    (hu : ∀ n j, 1 ≤ v n j) (hd : 0 ≤ D) {δ : ℝ} (hδ : 0 < δ) :
    HighProb P (fun n _ => {w | ∀ j,
      |gain (r n j) (v n j) h w (pick (r n j) (v n j) h c hne w) -
       (gridGain ν B c F + c*gridLength ν B c F)| ≤ δ}) := by
  have h1 := stat_uniform P r v noise card hb h _ (peak_meas c F)
    (moment hb (peak_meas c F) F _ (peak_bound hne hf c)) (half_pos hδ)
  have h2 := stat_uniform P r v noise card hb h (fun f => -peakScore c F f) (peak_meas c F).neg
    (moment hb (peak_meas c F).neg F (1 + |c| * h) (fun f => by
      simpa using peak_bound hne hf c f)) (half_pos hδ)
  have h3 := projection_uniform P v h noise hu hd card
  have h4 := freq_uniform P r v noise card hb hf c hne
  have ht : Tendsto (fun n => tol n + δ/2 + (∑ a ∈ F, |c*(a:ℝ)|) * zeta n) atTop (𝓝 (δ/2)) := by
    simpa using (tol_limit.add_const (δ/2)).add (zeta_limit.const_mul (∑ a ∈ F, |c*(a:ℝ)|))
  intro ε hε
  filter_upwards [(highProb_inter (highProb_inter h1 h2) (highProb_inter h3 h4)) ε hε,
    ht.eventually (gt_mem_nhds (half_lt_self hδ))] with n hn ht' z
  refine le_trans (measure_mono (compl_subset_compl.mpr ?_)) (hn z)
  intro w hw j
  refine (gain_bound (r n j) (hw.2.1 j) hne hf c (fun a ha => (hw.2.2 j a ha).1)
    (ν := ν) (B := B) (δ := δ/2) ?_).trans ht'.le
  have hi := hw.1.1 j
  have lo := hw.1.2 j
  simp only [stat,Finset.sum_neg_distrib,neg_div,integral_neg,peakScore] at hi lo
  change |stat (peakScore c F) (r n j) (v n j) h w - (∫ x, peakScore c F (fun t => B t x) ∂ν)| ≤ δ/2
  unfold stat peakScore
  rw [abs_le]
  constructor <;> linarith only [hi,lo]

include noise card hb in
theorem second_uniform (h : ℝ≥0) (hne : F.Nonempty) (hf : ∀ d ∈ F, d ≤ h)
    (hu : ∀ n j, 1 ≤ v n j) (hd : 0 ≤ D) :
    ∃ M : ℝ, 0 < M ∧ HighProb P (fun n _ => {w | ∀ j, second (r n j) (v n j) h w F ≤ M}) := by
  let g := fun f => size F f ^ 2
  have mg : Measurable g := (size_meas F).pow_const _
  have h1 := stat_uniform P r v noise card hb h g mg
    (moment hb mg F 0 (fun f => by simp [g,abs_of_nonneg (sq_nonneg (size F f))])) zero_lt_one
  have h2 := projection_uniform P v h noise hu hd card
  let m := ∫ x, g (fun t => B t x) ∂ν
  refine ⟨2*(|m|+1)+2,by positivity,?_⟩
  intro ε hε
  filter_upwards [(highProb_inter h1 h2) ε hε,tol_limit.eventually (gt_mem_nhds zero_lt_one)]
    with n hn ht z
  refine le_trans (measure_mono (compl_subset_compl.mpr ?_)) (hn z)
  intro w hw j
  refine (second_le (r n j) (hw.2 j) ht.le hne hf).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    ((hw.1 j).trans (add_le_add_left (le_abs_self m) 1)) (by norm_num)) _
end Uniform

lemma avg_C (z : E k) : avg (C z) = G z := by
  simp only [avg,C,G,← Finset.sum_div,sum_colSum,div_div,sq]

def lag (u h : ℝ≥0) (S : Flow k) (x : V k) (w : Driver k) (a : ℝ≥0) :=
  pushInc S x w (u+(h-a)) (u+h)

lemma lag_bounds {u h : ℝ≥0} {S : Flow k} {x : V k} (hx : x ∈ relativeBody k k)
    (w : Driver k) (a : ℝ≥0) (j : Fin k) :
    0 ≤ force u h S x w a j ∧ force u h S x w a j ≤ C (full u h S x w) j := by
  have H := loads (S := S) (w := w) hx
    (show u-1 ≤ u+(h-a) from tsub_le_self.trans le_self_add)
    (add_le_add_right (tsub_le_self : h-a ≤ h) u) le_rfl j j
  exact ⟨H.2.2.1,H.2.1⟩

lemma G_bounds {u h : ℝ≥0} {S : Flow k} {x : V k} (hx : x ∈ relativeBody k k)
    (w : Driver k) (a : ℝ≥0) {T : ℝ} (hg : G (full u h S x w) ≤ T) :
    G (lag u h S x w a) ∈ Icc (0:ℝ) T := by
  rw [← avg_C] at hg ⊢
  exact ⟨div_nonneg (Finset.sum_nonneg (fun j _ => (lag_bounds hx w a j).1))
    (Nat.cast_nonneg _), (avg_le (fun j => (lag_bounds hx w a j).2)).trans hg⟩

lemma centered_cost {d : Fin k → ℝ≥0} {a : ℝ≥0} {C : Fin k → ℝ} {S : Finset (Fin k)}
    {p T z b : ℝ} (hp : 0 ≤ p) (hc : ∀ j, 0 ≤ C j) (hg : avg C ≤ T)
    (hf : |freq d a - p| ≤ z)
    (hw : |avg (fun j => ((if a = d j then 1 else 0) - p) * cut S C j)| ≤ b) :
    avg (fun j => (if a = d j then 1 else 0) * (cut S C j - avg C)) ≤ b + z*T := by
  have he : avg (cut S C) ≤ avg C := avg_le (fun j => by
    unfold cut; split; exact le_rfl; exact hc j)
  have hn : 0 ≤ avg C := div_nonneg (Finset.sum_nonneg fun j _ => hc j) (Nat.cast_nonneg _)
  have ha := mul_le_mul (sub_le_comm.mp (by linarith [(abs_le.mp hf).1] :
    p - z ≤ freq d a)) hg hn ((abs_nonneg _).trans hf)
  simp only [sub_mul,avg_sub,avg_mul] at hw
  simp only [mul_sub,avg_sub]
  have hh := (abs_le.mp hw).2
  have hi := mul_le_mul_of_nonneg_left he hp
  simp only [freq,avg,← Finset.sum_mul,← div_mul_eq_mul_div] at ha hh hi ⊢
  linarith

def loss (z : Fin k → ℝ) (K : ℝ) (l j : Fin k) :=
  (if K < z j then (1:ℝ) else 0) + (if j = l then 1 else 0)

lemma avg_loss (z : Fin k → ℝ) (K : ℝ) (l : Fin k) :
    avg (loss z K l) = Dyadic.badFrac z K + 1/k := by
  simp [avg,loss,Finset.sum_add_distrib,add_div,Dyadic.badFrac]

def omitCol (Y : Fin k → ℝ) (l j : Fin k) := if j = l then 0 else Y j

lemma avg_omit {Y : Fin k → ℝ} (hy : ∑ j, Y j = k) (l : Fin k) :
    avg (omitCol Y l) = 1 - Y l / k := by
  have he (j) : omitCol Y l j = Y j - (if j = l then Y j else 0) := by
    unfold omitCol; split <;> simp
  simp [avg,he,Finset.sum_sub_distrib,hy,sub_div,
    div_self (Nat.cast_ne_zero.mpr (Fin.pos l).ne' : (k:ℝ) ≠ 0)]

lemma discard {Y z : Fin k → ℝ} {K T alpha B R C G : ℝ} {j l : Fin k}
    (hy : 0 ≤ Y j) (ht : 0 < T) (hl : 0 < alpha) (hr : 0 ≤ R) (hc : 0 ≤ C) (hg : G ≤ T)
    (he : B - R - C + G ≤ Y j) :
    B - R - ((if z j ≤ K then C else 0) - G) ≤
    omitCol Y l j + alpha * B^2 + (1/alpha + T) * loss z K l j := by
  have hb : B ≤ alpha*B^2 + 1/alpha := by
    field_simp
    nlinarith [sq_nonneg (alpha*B-1/2)]
  have h1 : 0 ≤ alpha*B^2 := by positivity
  have h2 : 0 ≤ 1/alpha + T := by positivity
  unfold omitCol loss
  by_cases hz : z j ≤ K <;> by_cases hj : j = l <;>
    simp only [hz,ite_true,ite_false,lt_iff_not_ge,not_true_eq_false,
      not_false_eq_true] <;> simp only [hj,ite_true,ite_false] <;> linarith

def rowCost (i : Fin k) (u h : ℝ≥0) (S : Flow k) (x : V k) (w : Driver k)
    (F : Finset ℝ≥0) (d : Fin k → ℝ≥0) :=
  ∑ a ∈ F, freq d a * R (lag u h S x w a) i

def offset (u h : ℝ≥0) (S : Flow k) (x : V k) (w : Driver k) (K : ℝ)
    (a : ℝ≥0) (j : Fin k) :=
  cut (goodCols u h K S x w) (force u h S x w a) j - G (lag u h S x w a)

lemma row_avg {u h : ℝ≥0} {S : Flow k} {x : V k} (hx : x ∈ relativeBody k k)
    (w : Driver k) (i l : Fin k) (d : Fin k → ℝ≥0) (hd : ∀ j, d j ∈ F)
    {T alpha : ℝ} (ht : 0 < T) (hl : 0 < alpha) (hg : G (full u h S x w) ≤ T) (K : ℝ) :
    gain i u h w d - rowCost i u h S x w F d - avg (fun j => offset u h S x w K (d j) j) ≤
      1 - translate k (S.base.X (x,w) (u+h)) (i,l)/k + alpha * second i u h w F +
        (1/alpha+T) * (Dyadic.badFrac (C (full u h S x w)) K + 1/k) := by
  let Y := fun j => translate k (S.base.X (x,w) (u+h)) (i,j)
  have hy : ∑ j, Y j = k := ((S.regulates hx w).inside (u+h)).2.1 i
  change _ ≤ 1 - Y l / k + _ + _
  rw [← avg_omit hy l,← avg_loss _ _ l,second,← avg_mul,← avg_mul,← avg_add,← avg_add,
    gain,rowCost,← regroup_const d hd (fun a => R (lag u h S x w a) i),← avg_sub,← avg_sub]
  apply avg_le
  intro j
  let s := u+(h-d j)
  have hs : s ≤ u+h := add_le_add_right tsub_le_self _
  have hr : 0 ≤ R (lag u h S x w (d j)) i := div_nonneg (Finset.sum_nonneg fun q _ =>
    push_nonneg (S := S) (w := w) hx hs (i,q)) (Nat.cast_nonneg _)
  have hc := (lag_bounds (u := u) (h := h) (S := S) hx w (d j) j).1
  have H := (G_bounds hx w (d j) hg).2
  have he : inc i u h w j (d j) - R (lag u h S x w (d j)) i - force u h S x w (d j) j +
      G (lag u h S x w (d j)) ≤ Y j := by
    have hn : 0 ≤ translate k (S.base.X (x,w) s) (i,j) := ((S.regulates hx w).inside s).1 _
    have he := equation hx S w s (u+h) i j
    have hp := push_nonneg (S := S) (w := w) hx hs (i,j)
    simp only [inc,lag,force,Y,s] at *
    linarith only [he,hn,hp]
  have hv := discard (Y := Y) (l := l) (z := C (full u h S x w)) (K := K)
    (j := j) (((S.regulates hx w).inside (u+h)).1 (i,j)) ht hl hr hc H he
  simp only [offset,cut,goodCols,Finset.mem_filter,Finset.mem_univ,true_and]
  exact hv.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (Global.le_peak (hd j) (fun a => inc i u h w j a ^ 2)) hl.le) _) _)

lemma offset_le {u h : ℝ≥0} {S : Flow k} {x : V k} (hx : x ∈ relativeBody k k)
    {w : Driver k} {i : Fin k} {d : Fin k → ℝ≥0} (hd : ∀ j, d j ∈ F)
    {T K δ c : ℝ} (hg : G (full u h S x w) ≤ T)
    {p : ℝ≥0 → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ a ∈ F, |freq d a - p a| ≤ zeta k ∧ ∀ l, ∀ q : ℝ,
      wgt i u h F c a q w l = (if a = d l then 1 else 0) - q)
    (hw : weighted i u h S x F c p T K δ w) :
    avg (fun j => offset u h S x w K (d j) j) ≤
      F.card * (4*K*Dyadic.badFrac (C (full u h S x w)) K + δ + zeta k*T) := by
  rw [regroup d hd (offset u h S x w K)]
  refine le_trans (Finset.sum_le_sum (g := fun _ => 4*K*Dyadic.badFrac
    (C (full u h S x w)) K + δ + zeta k*T) ?_) (by simp only [Finset.sum_const,nsmul_eq_mul,le_refl])
  intro a ha
  have he := hw hg a ha
  simp only [(hf a ha).2] at he
  have hl := (G_bounds hx w a hg).2
  rw [← avg_C] at hl
  simp only [offset,← avg_C]
  exact centered_cost (hp a) (fun j => (lag_bounds hx w a j).1) hl (hf a ha).1 he

def lower (i : Fin k) (u h : ℝ≥0) (S : Flow k) (x : V k)
    (hne : F.Nonempty) (c T η m : ℝ) (w : Driver k) :=
  G (full u h S x w) ≤ T → ∀ l,
    m - rowCost i u h S x w F (pick i u h c hne w) - η ≤
      1 - translate k (S.base.X (x,w) (u+h)) (i,l)/k

lemma budget {M T η : ℝ} (hM : 0 < M) (hT : 0 < T) (hη : 0 < η) (N : ℕ) :
    ∃ alpha δ : ℝ, 0 < alpha ∧ 0 < δ ∧ ∃ L : ℕ, 0 < L ∧ 2*T/L ≤ δ ∧
      δ + N*(4*δ+δ+δ*T) + alpha*M + (1/alpha+T)*(δ+δ) ≤ η := by
  let a := η/2/M
  have ha : 0 < a := by unfold a; positivity
  let b := 1 + N*(5+T) + 2*(1/a+T)
  have hb : 0 < b := by unfold b; positivity
  let δ := η/2/b
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (2*T/δ)
  have hl : 0 < (L:ℝ) := lt_trans (by positivity) hL
  refine ⟨a,δ,ha,hd,L,Nat.cast_pos.mp hl, (div_le_iff₀ hl).mpr
    (by linarith [(div_lt_iff₀ hd).mp hL]),?_⟩
  have he : δ*b = η/2 := div_mul_cancel₀ _ hb.ne'
  have he' : a*M = η/2 := div_mul_cancel₀ _ hM.ne'
  unfold b at he
  linarith

lemma combine {u h : ℝ≥0} {S : Flow k} {x : V k} (hx : x ∈ relativeBody k k)
    {w : Driver k} {i : Fin k} (hne : F.Nonempty) {T η M m c alpha δ : ℝ}
    (hT : 0 < T) (ha : 0 < alpha) {L : ℕ} (hL : 0 < L) (hl : 2*T/L ≤ δ)
    (hb : δ + F.card*(4*δ+δ+δ*T) + alpha*M + (1/alpha+T)*(δ+δ) ≤ η)
    (hz : zeta k ≤ δ) (hk : 1/(k:ℝ) ≤ δ)
    {p : ℝ≥0 → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ a ∈ F, |freq (pick i u h c hne w) a - p a| ≤ zeta k ∧ ∀ l, ∀ q : ℝ,
      wgt i u h F c a q w l = (if a = pick i u h c hne w l then 1 else 0) - q)
    (hg : |gain i u h w (pick i u h c hne w) - m| ≤ δ)
    (hs : second i u h w F ≤ M)
    (hw : ∀ b ∈ Finset.range L, weighted i u h S x F c p T (Dyadic.threshold (10*T+1) b) δ w) :
    lower i u h S x hne c T η m w := by
  intro H l
  let z := C (full u h S x w)
  have hn (j) : 0 ≤ z j := (lag_bounds (u := u) (h := h) (S := S) hx w 0 j).1.trans
    (lag_bounds hx w 0 j).2
  have hm : avg z ≤ T := (avg_C _).le.trans H
  obtain ⟨b,hb',he⟩ := Dyadic.exists_threshold hL (show 0 ≤ 10*T+1 by positivity) hn hm
  let K := Dyadic.threshold (10*T+1) b
  have hK : 1 ≤ K := le_trans (by linarith : 1 ≤ 10*T+1)
    (Dyadic.le_threshold (by positivity) b)
  have h1 : Dyadic.badFrac z K ≤ δ := le_trans
    (le_mul_of_one_le_left (by unfold Dyadic.badFrac; positivity) hK) (he.trans hl)
  have hd (j) : pick i u h c hne w j ∈ F := (gridChoice_spec _ _ hne _).1
  have H1 := offset_le hx hd H hp hf (hw b (Finset.mem_range.mpr hb'))
  have H2 := row_avg hx w i l _ hd hT ha H K
  have H3 := mul_le_mul_of_nonneg_left (add_le_add h1 hk)
    (by positivity : 0 ≤ 1/alpha+T)
  have H4 := mul_le_mul_of_nonneg_left hs ha.le
  have H5 := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add_left (show 4*K*Dyadic.badFrac z K ≤ 4*δ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (he.trans hl) (by norm_num)) δ)
    (mul_le_mul_of_nonneg_right hz hT.le)) (Nat.cast_nonneg F.card : (0:ℝ) ≤ F.card)
  unfold K z at *
  linarith only [H1,H2,H3,H4,H5,(abs_le.mp hg).1,hb]
section Uniform
variable {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (r : (n : ℕ) → J n → Fin n) (v : (n : ℕ) → J n → ℝ≥0)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    {D : ℝ} (card : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ) ≤ D*(n:ℝ)^2)
    [IsProbabilityMeasure ν] (hb : Matching.Standard ν B)
variable (A : (n : ℕ) → Start n → Flow n) (y : (n : ℕ) → Start n → V n)

include noise card hb in
theorem flowLower {h : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (c : ℝ) (hne : F.Nonempty)
    {T η : ℝ} (hT : 0 < T) (hh : 0 < h) (hη : 0 < η)
    (init : ∀ᶠ n in atTop, ∀ z, y n z ∈ relativeBody n n)
    (hu : ∀ n j, 1 ≤ v n j) (hd : 0 ≤ D) :
    HighProb P (fun n z => {w | ∀ j, lower (r n j) (v n j) h (A n z) (y n z)
      hne c T η (gridGain ν B c F + c*gridLength ν B c F) w}) := by
  obtain ⟨M,hM,hs⟩ := second_uniform P r v noise card hb h hne hf hu hd
  obtain ⟨alpha,δ,ha,hδ,L,hL,hl,hb'⟩ := budget hM hT hη F.card
  have hf' := freq_uniform P r v noise card hb hf c hne
  have hg := gain_uniform P r v noise card hb hf c hne hu hd hδ
  have hw := highProb_finset (P := P) (Finset.range L)
    (fun b n z => {w | ∀ j, weighted (r n j) (v n j) h (A n z) (y n z) F c
      (fun a => ν.real (gridWin B c F a)) T (Dyadic.threshold (10*T+1) b) δ w})
    (fun b _ => weighted_uniform P r v noise card hb A y hf c hne hT
      (lt_of_lt_of_le (by linarith : 10*T < 10*T+1) (Dyadic.le_threshold (by positivity) b))
      hh hδ init hu hd)
  have hi : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  intro ε hε
  filter_upwards [(highProb_inter (highProb_inter hf' hg) (highProb_inter hs hw)) ε hε,
    init,hi.eventually (gt_mem_nhds hδ),zeta_limit.eventually (gt_mem_nhds hδ)]
    with n hn hx hi' hz z
  refine le_trans (measure_mono (compl_subset_compl.mpr ?_)) (hn z)
  intro w H j
  exact combine (hx z) hne hT ha hL hl hb' hz.le hi'.le
    (p := fun a => ν.real (gridWin B c F a)) (fun _ => measureReal_nonneg)
    (H.1.1 j) (H.1.2 j) (H.2.1 j) (fun b h => H.2.2 b h j)
end Uniform

def tr (z : E k) : E k := WithLp.toLp 2 fun p => z p.swap

@[fun_prop] lemma tr_cont : Continuous (tr (k := k)) := by
  unfold tr
  fun_prop

def trV (x : V k) : V k := ⟨tr x, x.property.2, x.property.1⟩

@[fun_prop] lemma trV_cont : Continuous (trV (k := k)) :=
  (tr_cont.comp continuous_subtype_val).subtype_mk _

def flipDriver (w : Driver k) : Driver k := ⟨fun t => tr (w t),by fun_prop⟩

lemma flip_meas : Measurable (flipDriver (k := k)) := by
  apply Continuous.measurable
  exact ContinuousMap.continuous_postcomp (⟨tr,tr_cont⟩ : ContinuousMap (E k) (E k))

lemma flip_body {x : V k} (hx : x ∈ relativeBody k k) : trV x ∈ relativeBody k k :=
  ⟨fun p => hx.1 p.swap,hx.2.2,hx.2.1⟩

lemma tr_proj (x y : E k) : «Π» k (tr x - tr y) = tr («Π» k (x-y)) := by
  ext ⟨i,j⟩
  change «Π» k (tr x - tr y) (i,j) = «Π» k (x-y) (j,i)
  rw [proj_apply,proj_apply]
  have ht : total (tr x - tr y) = total (x-y) := sum_colSum (x-y)
  rw [ht]
  change (x (j,i) - y (j,i)) - colSum (x-y) i / k - rowSum (x-y) j / k + _ = _
  rw [sub_right_comm]
  rfl

lemma flip_path (S : NormalMap k k) {x : V k} (hx : x ∈ relativeBody k k) (w : Driver k) :
    ∀ t, S.X (trV x,flipDriver w) t = trV (S.X (x,w) t) := by
  let Y : Path k := ⟨fun t => trV (S.X (x,w) t),by fun_prop⟩
  have hr := S.regulates hx w
  have he : Regulates k (flipDriver w) Y (fun t => tr (S.L (x,w) t)) := by
    refine ⟨fun t => flip_body (hr.inside t),?_,fun p => hr.mono p.swap,
      fun p s t h h' => hr.flat p.swap s t h h'⟩
    intro s t
    change tr _ - tr _ = «Π» k (tr (w t) - tr (w s)) + _
    rw [tr_proj,tr_proj]
    exact congrArg tr (hr.inc s t)
  have hi : Y 0 = trV x := congrArg trV (S.normal (x,w) hx).initial
  rw [S.unique (flip_body hx) ⟨hi,_,he⟩]
  exact fun _ => rfl

lemma flip_noise [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    RawBM (μ.map flipDriver) (fun t w => w t) := by
  constructor
  · intro p
    refine ⟨⟨fun I => ?_⟩,ae_of_all _ (fun w => by fun_prop)⟩
    let f := fun w : Driver k => I.restrict (fun t => w (t/2) p)
    have mf : Measurable f := Measurable.of_eval fun _ => by fun_prop
    refine ⟨mf.aemeasurable,?_⟩
    change (μ.map flipDriver).map f = _
    rw [Measure.map_map mf flip_meas]
    exact ((ha.standard p.swap).hasLaw I).map_eq
  · have : IsProbabilityMeasure (μ.map flipDriver) :=
      (Measure.isProbabilityMeasure_map_iff flip_meas.aemeasurable).mpr inferInstance
    let f := fun p : Cell k => fun w : Driver k => fun t => w t p
    have mf (p) : Measurable (f p) := Measurable.of_eval fun _ => by fun_prop
    have H := ha.indep.precomp (g := Prod.swap) Prod.swap_injective
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun p => (mf p).aemeasurable)).mpr
    rw [Measure.map_map (Measurable.of_eval mf) flip_meas]
    refine (H.map_fun_eq_pi_map (fun p : Cell k => (mf p.swap).aemeasurable)).trans ?_
    apply congrArg Measure.pi
    funext p
    exact (Measure.map_map (mf p) flip_meas).symm

def flipped (S : NormalMap k k) : Flow k where
  base := S
  L b t := tr (S.L (trV b.1,flipDriver b.2) t)
  regulates := by
    intro x hx w
    have hr := S.regulates (flip_body hx) (flipDriver w)
    have he (t) : S.X (x,w) t = trV (S.X (trV x,flipDriver w) t) :=
      flip_path S (flip_body hx) (flipDriver w) t
    refine ⟨(S.regulates hx w).inside,?_,fun p => hr.mono p.swap,?_⟩
    · intro s t
      rw [he,he]
      change tr _ - tr _ = «Π» k (tr (flipDriver w t) - tr (flipDriver w s)) +
        «Π» k (tr _ - tr _)
      rw [tr_proj,tr_proj]
      exact congrArg tr (hr.inc s t)
    · intro p s t h h'
      apply hr.flat p.swap s t h
      intro a ha
      have H := h' a ha
      rw [he] at H
      exact H

def columnCost (i : Fin k) (u h : ℝ≥0) (S : NormalMap k k) (x : V k) (w : Driver k)
    (F : Finset ℝ≥0) (d : Fin k → ℝ≥0) :=
  ∑ a ∈ F, freq d a * C (Median.pushInc S x w (u+(h-a)) (u+h)) i

def columnLower (i : Fin k) (u h : ℝ≥0) (S : NormalMap k k) (x : V k)
    (hne : F.Nonempty) (c T η m : ℝ) (w : Driver k) :=
  G (Median.full u h S x w) ≤ T → ∀ l,
    m - columnCost i u h S x w F (pick i u h c hne (flipDriver w)) - η ≤
      1 - translate k (S.X (x,w) (u+h)) (l,i)/k

lemma column_of_flip {i : Fin k} {u h : ℝ≥0} {S : NormalMap k k} {x : V k}
    {hne : F.Nonempty} {c T η m : ℝ} {w : Driver k} (hx : x ∈ relativeBody k k)
    (H : lower i u h (flipped S) (trV x) hne c T η m (flipDriver w)) :
    columnLower i u h S x hne c T η m w := by
  have he : G (full u h (flipped S) (trV x) (flipDriver w)) = G (Median.full u h S x w) :=
    congrArg (fun a => a/(k:ℝ)^2) (sum_colSum (Median.full u h S x w))
  intro hg l
  have hl := H (he.le.trans hg) l
  change _ ≤ 1 - translate k (S.X (trV x,flipDriver w) (u+h)) (i,l)/k at hl
  rw [flip_path S hx] at hl
  exact hl
section Uniform
variable {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (r : (n : ℕ) → J n → Fin n) (v : (n : ℕ) → J n → ℝ≥0)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    {D : ℝ} (card : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ) ≤ D*(n:ℝ)^2)
    [IsProbabilityMeasure ν] (hb : Matching.Standard ν B)
variable (A : (n : ℕ) → Start n → NormalMap n n) (y : (n : ℕ) → Start n → V n)

include noise card hb in
/-- At all indexed windows [v,v+h], simultaneously for all omitted coordinates.
Both orientations use the original push, hence the same condition on G. -/
theorem oneRowLower {h : ℝ≥0} (hf : ∀ d ∈ F, d ≤ h) (c : ℝ) (hne : F.Nonempty)
    {T η : ℝ} (hT : 0 < T) (hh : 0 < h) (hη : 0 < η)
    (init : ∀ᶠ n in atTop, ∀ z, y n z ∈ relativeBody n n)
    (hu : ∀ n j, 1 ≤ v n j) (hd : 0 ≤ D) :
    HighProb P (fun n z => {w | ∀ j,
      lower (r n j) (v n j) h (native (A n z)) (y n z) hne c T η
        (gridGain ν B c F + c*gridLength ν B c F) w ∧
      columnLower (r n j) (v n j) h (A n z) (y n z) hne c T η
        (gridGain ν B c F + c*gridLength ν B c F) w ∧
      ∀ a ∈ F, |freq (pick (r n j) (v n j) h c hne w) a - ν.real (gridWin B c F a)| ≤ zeta n ∧
        |freq (pick (r n j) (v n j) h c hne (flipDriver w)) a - ν.real (gridWin B c F a)| ≤ zeta n}) := by
  have hr := flowLower P r v noise card hb (fun n z => native (A n z)) y
    hf c hne hT hh hη init hu hd
  let Q := fun n z => (P n z).map flipDriver
  have inst (n z) : IsProbabilityMeasure (Q n z) :=
    (Measure.isProbabilityMeasure_map_iff flip_meas.aemeasurable).mpr inferInstance
  have hc := flowLower Q r v (fun n z => flip_noise (noise n z)) card hb
    (fun n z => flipped (A n z)) (fun n z => trV (y n z)) hf c hne hT hh hη
    (init.mono fun n hn z => flip_body (hn z)) hu hd
  intro ε hε
  have half := ENNReal.half_pos hε.ne'
  have fr := freq_uniform P r v noise card hb hf c hne
  have fc := freq_uniform Q r v (fun n z => flip_noise (noise n z)) card hb hf c hne
  filter_upwards [(highProb_inter hr fr) (ε/2) half,(highProb_inter hc fc) (ε/2) half,init] with n hn hm hx z
  have mp : MeasurePreserving flipDriver (P n z) (Q n z) := ⟨flip_meas,rfl⟩
  have h1 := (mp.measure_preimage_le _).trans (hm z)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add (hn z) h1).trans_eq (ENNReal.add_halves ε)))
  apply compl_subset_compl.mp
  simp only [compl_union,← preimage_compl,compl_compl]
  intro w H j
  exact ⟨H.1.1 j,column_of_flip (hx z) (H.2.1 j),
    fun a ha => ⟨(H.1.2 j a ha).1,(H.2.2 j a ha).1⟩⟩
end Uniform

/-- Endpoint form for the interval cost estimate. -/
def observed (δ : ℝ) (F : Finset ℝ≥0) (p : ℝ≥0 → ℝ) (f c l η : ℝ) (v : ℝ≥0)
    (y : ℝ) (U : ℝ≥0 → ℝ) (k : ℕ) : Prop :=
  ∃ d : ℝ≥0 → ℝ, (∀ a ∈ F, |d a - p a| ≤ δ) ∧
    f+c*l-(∑ a ∈ F, d a * (U v - U (v-a)))-η ≤ 1-y/k

def atEndpoints (δ : ℝ) (F : Finset ℝ≥0) (p : ℝ≥0 → ℝ) (f c l η T : ℝ) (ρ h : ℝ≥0)
    (Y L : ℝ≥0 → E k) : Prop :=
  ∀ t ∈ Global.endpoints ρ h k, meanPush (L t) - meanPush (L (t-(h+1))) ≤ T →
    ∀ i j, observed δ F p f c l η t (Y t (i,j)) (fun s => R (L s) i) k ∧
      observed δ F p f c l η t (Y t (i,j)) (fun s => C (L s) j) k

lemma endpoint_card (h : ℝ≥0) {ρ : ℝ≥0} (hr : 0 < ρ) (n : ℕ) :
    (Fintype.card (↥(Global.endpoints ρ h n) × Fin n) : ℝ) ≤ 3/(ρ:ℝ)*n^2 := by
  have hc : (Global.endpoints ρ h n).card ≤ ⌊(3*n : ℝ≥0) / ρ⌋₊ := by
    unfold Global.endpoints
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  have hn : ((Global.endpoints ρ h n).card : ℝ≥0) ≤ 3*n/ρ :=
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul]
  have hm : ((Global.endpoints ρ h n).card : ℝ) ≤ 3*n/ρ := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans_eq (by ring)

theorem endpointLower {Start : ℕ → Type*}
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    [IsProbabilityMeasure ν] (hb : Matching.Standard ν B)
    (A : (n : ℕ) → Start n → NormalMap n n) (y : (n : ℕ) → Start n → V n)
    {ρ h : ℝ≥0} (hr : 0 < ρ) (hf : ∀ d ∈ F, d ≤ h) (c : ℝ) (hne : F.Nonempty)
    {T η : ℝ} (hT : 0 < T) (hh : 0 < h) (hη : 0 < η)
    (init : ∀ᶠ n in atTop, ∀ z, y n z ∈ relativeBody n n) :
    HighProb P (fun n z => {w | atEndpoints (zeta n) F (fun a => ν.real (gridWin B c F a))
      (gridGain ν B c F) c (gridLength ν B c F) η T ρ h
      (fun t => translate n ((A n z).X (y n z,w) t)) (fun t => (A n z).L (y n z,w) t)}) := by
  let J := fun n => ↥(Global.endpoints ρ h n) × Fin n
  have hu (n) (j : J n) : 1 ≤ j.1.val - h := by
    have ht := ((Global.mem_endpoints hr).mp j.1.property).1
    exact le_tsub_of_add_le_right (by rwa [add_comm])
  have H := oneRowLower P (J := J) (fun _ j => j.2) (fun _ j => j.1.val-h) noise
    (Eventually.of_forall (endpoint_card h hr)) hb A y hf c hne hT hh hη init hu (by positivity)
  apply highProb_mono H
  intro n z w hw t ht hg i j
  have h0 := ((Global.mem_endpoints hr).mp ht).1
  have he : t-h+h = t := tsub_add_cancel_of_le (le_self_add.trans h0)
  have hg' : G (Median.full (t-h) h (A n z) (y n z) w) ≤ T := by
    unfold Median.full Median.pushInc G total rowSum
    rw [he,tsub_tsub]
    simp only [meanPush,Fintype.sum_prod_type,PiLp.sub_apply,Finset.sum_sub_distrib,sub_div] at hg ⊢
    exact hg
  have hi := hw (⟨t,ht⟩,i)
  have hj := hw (⟨t,ht⟩,j)
  have h1 := hi.1 hg' j
  have h2 := hj.2.1 hg' i
  have hl (a) (ha : a ∈ F) : t-h+(h-a) = t-a := by
    rw [← add_tsub_assoc_of_le (hf a ha),he]
  constructor
  · refine ⟨freq (pick i (t-h) h c hne w),fun a ha => (hi.2.2 a ha).1,?_⟩
    simp only [rowCost,lag,pushInc,native,he,R,rowSum,PiLp.sub_apply,Finset.sum_sub_distrib,
      sub_div] at h1 ⊢
    convert h1 using 4
    rename_i a ha; rw [hl a ha]
  · refine ⟨freq (pick j (t-h) h c hne (flipDriver w)),fun a ha => (hj.2.2 a ha).2,?_⟩
    simp only [columnCost,Median.pushInc,he,C,colSum,PiLp.sub_apply,Finset.sum_sub_distrib,
      sub_div] at h2 ⊢
    convert h2 using 4
    rename_i a ha; rw [hl a ha]

end BirkhoffMix.Row
