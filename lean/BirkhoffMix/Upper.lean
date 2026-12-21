module
import all BirkhoffMix.Harnack
import BirkhoffMix.Skorokhod
import all BirkhoffMix.Uniform
import all BirkhoffMix.HeatAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import BirkhoffMix.Neumann
import all BirkhoffMix.Neumann
import all BirkhoffMix.Gap
import Mathlib.Analysis.Calculus.MeanValue
public import BirkhoffMix.Gap
public import BirkhoffMix.Small
public import BirkhoffMix.Transport
import all BirkhoffMix.Distance
import all BirkhoffMix.Coupling
import all BirkhoffMix.Smoothing

@[expose] public section
noncomputable section
namespace BirkhoffMix.Upper
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology

variable {k : ℕ} {P : HeatKernel k} {ν γ : Measure (V k)} {t : ℝ≥0}

/-- The second interval compares two evolved laws directly. -/
theorem second {C : ℝ} (hk : 2 ≤ k) (hl : 1 ≤ log k)
    (hP : NeumannSpec k k P) (hX : Smoothing.PowerBound k P)
    (hn : SupportedKL C ν) (hg : SupportedKL C γ) (ht : 0 < t) :
    klDiv (P t ∘ₘ ν) (P t ∘ₘ γ) ≤
      ENNReal.ofReal (transportBound C k / (4 * t)) := by
  let := hn.prob
  let := hg.prob
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  exact (smoothing hP hX (hn.support.mono fun _ h => h.1)
    (hg.support.mono fun _ h => h.1) ht).trans
      (ENNReal.div_le_div_right (transport hk hl hn hg) _)


section Entropy
variable {α : Type*} [MeasurableSpace α] {μ ρ σ τ : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]

private lemma test_le {D : ℝ} (hd : 0 ≤ D) (h : klDiv μ ρ ≤ ENNReal.ofReal D)
    {f : α → ℝ} (hi : Integrable f μ) (he : Integrable (fun x => exp (f x)) ρ) :
    (∫ x, f x ∂μ) + 1 ≤ (∫ x, exp (f x) ∂ρ) + D := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨hac,hint⟩ := klDiv_ne_top_iff.mp hfin
  have hi' := (integrable_toReal_rnDeriv_mul_iff hac).mpr hi
  have hg := (integrable_klFun_rnDeriv_iff hac).mpr hint
  have hle := integral_mono ((hi'.add (integrable_const (1 : ℝ))).sub he) hg
    (fun x => klFun_bound ENNReal.toReal_nonneg (f x))
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (hi'.add (integrable_const (1 : ℝ))) he] at hle
  simp only [Pi.add_apply] at hle
  rw [integral_add hi' (integrable_const _), integral_toReal_rnDeriv_mul hac,
    integral_const, probReal_univ, one_smul, ← toReal_klDiv_eq_integral_klFun hac] at hle
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hd] at ht
  linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] in
private lemma dominated_integral (h : σ ≤ (2 : ℝ≥0∞) • μ)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ) :
    ∫ x, f x ∂σ ≤ 2 * ∫ x, f x ∂μ := by
  have e := integral_mono_measure h (ae_of_all _ hf)
    (hi.smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  simpa [integral_smul_measure] using e


/-- Simultaneously allow conditioning the first law and changing the reference. -/
theorem change_reference {D : ℝ} (hd : 0 ≤ D) (h : klDiv μ ρ ≤ ENNReal.ofReal D)
    (hs : σ ≤ (2 : ℝ≥0∞) • μ) (hr : ρ ≤ (2 : ℝ≥0∞) • τ) :
    klDiv σ τ ≤ ENNReal.ofReal (2 * D + log 4 + 1) := by
  apply Smoothing.kl_of_tests
  intro f hf M hb
  let g := fun x => max (f x - log 4) 0
  have mg : Measurable g := (hf.sub_const _).max measurable_const
  have ng (x) : 0 ≤ g x := le_max_right _ _
  have bg (x) : |g x| ≤ |M| := by
    rw [abs_of_nonneg (ng x)]
    exact max_le (by linarith [le_abs_self (f x), hb x, le_abs_self M, log_nonneg (by norm_num : (1:ℝ) ≤ 4)]) (abs_nonneg _)
  have ig (m : Measure α) [IsProbabilityMeasure m] := Smoothing.bounded_int m mg bg
  have h₁ := integral_mono (Smoothing.bounded_int σ hf hb)
    ((ig σ).add (integrable_const (log 4))) (fun x => by
      simp only [Pi.add_apply]; linarith [show f x - log 4 ≤ g x from le_max_left _ _])
  simp only [Pi.add_apply] at h₁
  rw [integral_add (ig σ) (integrable_const _), integral_const, probReal_univ, one_smul] at h₁
  have ie := Smoothing.exp_int ρ hf hb
  have ieg := Smoothing.exp_int ρ mg bg
  have h₂ := integral_mono ieg ((integrable_const (1 : ℝ)).add (ie.div_const 4))
    (fun x => by
      change exp (max _ _) ≤ 1 + exp (f x) / 4
      rcases le_total (f x - log 4) 0 with hx|hx
      · rw [max_eq_right hx, exp_zero]; linarith [exp_pos (f x)]
      · rw [max_eq_left hx, exp_sub, exp_log (by norm_num : (0:ℝ) < 4)]; linarith)
  simp only [Pi.add_apply] at h₂
  rw [integral_add (integrable_const _) (ie.div_const _), integral_const,
    probReal_univ, one_smul, integral_div] at h₂
  linarith [test_le hd h (ig μ) ieg, dominated_integral hs ng (ig μ),
    dominated_integral hr (fun x => (exp_pos (f x)).le) (Smoothing.exp_int τ hf hb)]

end Entropy


/-- Entropy and decay tested against a single event. The exponential test
absorbs the large-density part without explicitly cutting the density. -/
theorem third_test {α : Type*} [MeasurableSpace α] {μ ρ : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {D h r : ℝ}
    (hd : 0 ≤ D) (hkl : klDiv μ ρ ≤ ENNReal.ofReal D) (hh : 0 < h)
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hr : ∫ x, |f x| ∂ρ ≤ r) :
    ∫ x, f x ∂μ ≤ D / h + exp h * r := by
  have hi := Smoothing.bounded_int μ hf hb
  have hj := (Smoothing.bounded_int ρ hf hb).abs
  have he := Smoothing.exp_int ρ (measurable_const.mul hf) (M := h)
    (fun x => by
      change |h * f x| ≤ h
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_of_le_one_right hh.le (hb x))
  have ha := test_le hd hkl (hi.const_mul h) he
  have hc := integral_mono he ((integrable_const (1 : ℝ)).add (hj.const_mul (h * exp h)))
    (fun x => by
      change exp (h * f x) ≤ 1 + h * exp h * |f x|
      have e := mul_le_mul_of_nonneg_right (add_one_le_exp (-(h * f x)))
        (exp_pos (h * f x)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at e
      have b : exp (h * f x) ≤ exp h := exp_le_exp.mpr
        (mul_le_of_le_one_right hh.le ((le_abs_self _).trans (hb x)))
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (f x))
        (show 0 ≤ h * exp (h * f x) by positivity),
        mul_le_mul_of_nonneg_left b (show 0 ≤ h * |f x| by positivity)])
  simp only [Pi.add_apply, Pi.mul_apply] at hc
  rw [integral_add (integrable_const _) (hj.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hc
  rw [integral_const_mul] at ha
  rw [← sub_le_iff_le_add, le_div_iff₀ hh]
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ h * exp h by positivity)]


theorem third {α : Type*} [MeasurableSpace α] {μ ρ : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (K : Kernel α α) [IsMarkovKernel K]
    {D h r : ℝ} (hd : 0 ≤ D) (hkl : klDiv μ ρ ≤ ENNReal.ofReal D) (hh : 0 < h)
    (hr : ∀ s, MeasurableSet s → (∫ x, |(K x).real s - ρ.real s| ∂ρ) ≤ r) :
    tv (K ∘ₘ μ) ρ ≤ D / h + exp h * r := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition ρ (K ∘ₘ μ)
  rw [tv_comm, tv_hahn hs]
  have hm := K.measurable_coe hs.measurableSet
  have hf : Measurable (fun x => (K x).real s) := hm.ennreal_toReal
  have hi := Smoothing.bounded_int μ hf (M := 1) (fun x => by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have e := third_test hd hkl hh (hf.sub_const (ρ.real s)) (fun x =>
    abs_sub_le_iff.mpr ⟨sub_le_self _ measureReal_nonneg |>.trans measureReal_le_one,
      sub_le_self _ measureReal_nonneg |>.trans measureReal_le_one⟩) (hr s hs.measurableSet)
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at e
  rw [measureReal_def, Measure.bind_apply hs.measurableSet K.aemeasurable, ← integral_toReal
    hm.aemeasurable (ae_of_all _ fun x => measure_lt_top (K x) s)]
  exact e


def box (k : ℕ) (R : ℝ) : Set (V k) :=
  {x | x ∈ relativeBody k k ∧ ∀ p, 1 + x.val p ≤ R}

private lemma box_norm {R : ℝ} (hk : 0 < k) {x : V k} (hx : x ∈ box k R) :
    ‖translate k x‖ ^ 2 ≤ R * (k : ℝ)^2 := by
  have hy : translate k x ∈ Body k k := hx.1
  have ht : (∑ p, translate k x p) = (k : ℝ)^2 := by
    rw [Fintype.sum_prod_type]
    change ∑ i, rowSum (translate k x) i = _
    simp [hy.2.1, sq]
  rw [BirkhoffMix.norm_sq, ← ht, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (hy.1 p)
  change (k : ℝ) / k + x.val p ≤ R
  rw [div_self (by positivity : (k:ℝ) ≠ 0)]
  exact hx.2 p

lemma box_dist {R : ℝ} (hk : 0 < k) {x y : V k} (hx : x ∈ box k R) (hy : y ∈ box k R) :
    dist x y ^ 2 ≤ 2 * R * (k : ℝ)^2 := by
  have a : translate k x ∈ Body k k := hx.1
  have b : translate k y ∈ Body k k := hy.1
  have e : dist x y = ‖translate k x - translate k y‖ := by
    rw [translate, translate, add_sub_add_left_eq_sub, dist_eq_norm]
    rfl
  rw [e, BirkhoffMix.norm_sq]
  calc
    _ ≤ ∑ p, (translate k x p ^ 2 + translate k y p ^ 2) := by
      refine Finset.sum_le_sum fun p _ => ?_
      change (translate k x p - translate k y p)^2 ≤ _
      nlinarith [mul_nonneg (a.1 p) (b.1 p)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← BirkhoffMix.norm_sq, ← BirkhoffMix.norm_sq]
      linarith [box_norm hk hx, box_norm hk hy]

/-- Independent coupling after restricting both starting laws to the same box. -/
theorem first [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    {R : ℝ} (hk : 0 < k) (hP : NeumannSpec k k P) (hX : Smoothing.PowerBound k P)
    (hn : ∀ᵐ x ∂ν, x ∈ box k R) (hg : ∀ᵐ x ∂γ, x ∈ box k R) (ht : 0 < t) :
    klDiv (P t ∘ₘ ν) (P t ∘ₘ γ) ≤
      ENNReal.ofReal (2 * R * (k : ℝ)^2 / (4 * t)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  apply (Smoothing.coupling_bound hP hX (hn.mono fun _ h => h.1)
    (hg.mono fun _ h => h.1) ht (ν.prod γ) Measure.fst_prod Measure.snd_prod).trans
  apply ENNReal.div_le_div_right
  calc
    _ ≤ ∫⁻ _ : V k × V k, ENNReal.ofReal (2 * R * (k : ℝ)^2) ∂ν.prod γ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
        Measure.quasiMeasurePreserving_snd.ae hg] with z hx hy
      exact ENNReal.ofReal_le_ofReal (box_dist hk hx hy)
    _ = _ := by simp


lemma measurable_box (k : ℕ) (R : ℝ) : MeasurableSet (box k R) := by
  change MeasurableSet (relativeBody k k ∩ {x : V k | ∀ p, 1 + x.val p ≤ R})
  apply (compact_relativeBody k k).measurableSet.inter
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun p => measurableSet_le (by fun_prop) measurable_const

theorem restrict_box [IsProbabilityMeasure ν] {R : ℝ}
    (h : ν.real (box k R)ᶜ ≤ 1/2) :
    ∃ σ : Measure (V k), IsProbabilityMeasure σ ∧ (∀ᵐ x ∂σ, x ∈ box k R) ∧
      σ ≤ (2 : ℝ≥0∞) • ν ∧ tv σ ν = ν.real (box k R)ᶜ := by
  have hm := measurable_box k R
  have hp := probReal_compl_eq_one_sub (μ := ν) hm
  have hl : 1/2 ≤ (ν (box k R)).toReal := by
    rw [← measureReal_def]; linarith
  have hn : ν (box k R) ≠ 0 := by
    intro he
    rw [he, ENNReal.toReal_zero] at hl
    norm_num at hl
  refine ⟨cond ν (box k R), cond_isProbabilityMeasure hn,
    Measure.ae_smul_measure (ae_restrict_mem hm) _, ?_, tv_cond hm hn⟩
  have hi : (ν (box k R))⁻¹ ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr hn) (by norm_num)).mp
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_eq_one_div,
      div_le_iff₀ (by linarith : 0 < (ν (box k R)).toReal)]
    linarith
  intro s
  rw [ProbabilityTheory.cond, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' hi (Measure.restrict_le_self s)

lemma evolved_le {α : Type*} [MeasurableSpace α] {μ ρ : Measure α}
    (K : Kernel α α) (h : μ ≤ (2 : ℝ≥0∞) • ρ) (hs : K ∘ₘ ρ = ρ) :
    K ∘ₘ μ ≤ (2 : ℝ≥0∞) • ρ := by
  have e : K ∘ₘ μ ≤ K ∘ₘ ((2 : ℝ≥0∞) • ρ) := by
    apply Measure.le_iff.mpr
    intro s hm
    rw [Measure.bind_apply hm K.aemeasurable, Measure.bind_apply hm K.aemeasurable]
    exact lintegral_mono' h le_rfl
  rwa [Measure.comp_smul, hs] at e


/-- Uniform finite-dimensional estimate, with the two conditioning losses explicit. -/
theorem three_intervals [IsProbabilityMeasure ν]
    {C R δ h r : ℝ} (hk : 2 ≤ k) (hl : 1 ≤ log k)
    (hP : NeumannSpec k k P) (hX : Smoothing.PowerBound k P)
    (ht : 0 < t) (hR : 0 ≤ R) (hδ : δ ≤ 1/4)
    (h₀ : ν.real (box k R)ᶜ ≤ δ)
    (h₁ : (P t ∘ₘ ν).real (box k ((log k)^2))ᶜ ≤ δ)
    (hm₀ : (relativeUniform k k).real (box k R)ᶜ ≤ δ)
    (hm₁ : (relativeUniform k k).real (box k ((log k)^2))ᶜ ≤ δ)
    (hs : P t ∘ₘ relativeUniform k k = relativeUniform k k)
    (hC : 2 * (2 * R * (k:ℝ)^2 / (4 * t)) + log 4 + 1 ≤ C * k * log k)
    (hh : 0 < h)
    (hr : ∀ s, MeasurableSet s →
      (∫ x, |(P t x).real s - (relativeUniform k k).real s| ∂relativeUniform k k) ≤ r) :
    tv (P t ∘ₘ (P t ∘ₘ (P t ∘ₘ ν))) (relativeUniform k k) ≤
      3 * δ + ((2 * (transportBound C k / (4 * t)) + log 4 + 1) / h + exp h * r) := by
  have hp : 0 < k := by omega
  have := relativeUniform_prob hp (by positivity : 0 < (k:ℝ))
  have := hP.markov t
  have hd : δ ≤ 1/2 := by linarith
  obtain ⟨σ, hσ, a, _, ea⟩ := restrict_box (h₀.trans hd)
  obtain ⟨τ, hτ, b, dom, _⟩ := restrict_box (hm₀.trans hd)
  have e := (contractive (P t) σ ν).trans (ea.le.trans h₀)
  have g := event_sub_le_tv (μ := P t ∘ₘ σ) (ν := P t ∘ₘ ν)
    (measurable_box k ((log k)^2)).compl
  have d : (P t ∘ₘ σ).real (box k ((log k)^2))ᶜ ≤ 2 * δ := by linarith
  obtain ⟨ξ, hξ, c, dc, ec⟩ := restrict_box (d.trans (by linarith : 2 * δ ≤ 1/2))
  obtain ⟨ζ, hζ, j, dj, _⟩ := restrict_box (hm₁.trans hd)
  have hF := first hp hP hX a b ht
  have u : SupportedKL C ξ := ⟨hξ, c, (change_reference (by positivity) hF dc
    (evolved_le (P t) dom hs)).trans (ENNReal.ofReal_le_ofReal hC)⟩
  have v : SupportedKL C ζ := by
    have z : klDiv (relativeUniform k k) (relativeUniform k k) ≤ ENNReal.ofReal 0 := by simp
    have l : relativeUniform k k ≤ (2 : ℝ≥0∞) • relativeUniform k k := by
      intro s
      rw [smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left' (by norm_num)
    refine ⟨hζ, j, (change_reference le_rfl z dj l).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    linarith [show 0 ≤ 2 * R * (k:ℝ)^2 / (4 * t) by positivity]
  have hS := second hk hl hP hX u v ht
  have l : P t ∘ₘ ξ ≤ (2 : ℝ≥0∞) • (P t ∘ₘ ξ) := by
    intro s
    rw [smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left' (by norm_num)
  have htB : 0 ≤ transportBound C k := by
    have : 0 ≤ log k := by linarith
    unfold transportBound transportConstant
    positivity
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hT := third (P t) (by positivity) (change_reference (by positivity) hS l
    (evolved_le (P t) dj hs)) hh hr
  have err : tv (P t ∘ₘ ν) ξ ≤ 3 * δ := by
    rw [tv_comm]
    exact (tv_triangle _ (P t ∘ₘ σ) _).trans (by linarith)
  exact (tv_triangle _ (P t ∘ₘ (P t ∘ₘ ξ)) _).trans (add_le_add
    ((contractive (P t) _ _).trans ((contractive (P t) _ _).trans err)) hT)


open scoped InnerProductSpace
variable {a C : ℝ}

private lemma closed_gap {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] (u : H) (B : ℝ) :
    IsClosed {w : WithLp 2 (H × G) | ‖w.fst‖^2 - ⟪w.fst, u⟫_ℝ^2 ≤ B * ‖w.snd‖^2} :=
  isClosed_le (((WithLp.continuous_fst 2 H G).norm.pow 2).sub
      (((WithLp.continuous_fst 2 H G).inner continuous_const).pow 2))
      (continuous_const.mul ((WithLp.continuous_snd 2 H G).norm.pow 2))

set_option maxHeartbeats 450000 in
private lemma graph_gap (hk : 0 < k) (ha : 0 < a)
    (pi : GapPI (relativeUniform k a) C) (z : HeatGraphSpace k a)
    (hz : z ∈ neumannGraph k a) :
    ‖z.fst‖^2 - ⟪z.fst, heatL2Const hk ha 1⟫_ℝ^2 ≤ C * ‖z.snd‖^2 := by
  have := relativeUniform_prob hk ha
  change z ∈ closure (smoothHeatGraph k a : Set (HeatGraphSpace k a)) at hz
  refine closure_minimal (t := {w : HeatGraphSpace k a |
    ‖w.fst‖^2 - ⟪w.fst, heatL2Const hk ha 1⟫_ℝ^2 ≤ C * ‖w.snd‖^2}) ?_
    (closed_gap (G := Lp (V k) 2 (relativeUniform k a)) (heatL2Const hk ha 1) C) hz
  rintro w ⟨f, g, hf, hg, hfg, rfl⟩
  let m := ∫ x, f x ∂relativeUniform k a
  have he : ⟪hf.toLp f, heatL2Const hk ha 1⟫_ℝ = m := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ho : heatL2Const hk ha 1 =ᵐ[relativeUniform k a] fun _ => (1 : ℝ) :=
      (memLp_const (μ := relativeUniform k a) (p := 2) (1 : ℝ)).coeFn_toLp
    filter_upwards [ho,hf.coeFn_toLp] with y hy hy'
    simp [hy, hy']
  have moment {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {q : V k → E} (hq : MemLp q 2 (relativeUniform k a)) :
      ‖hq.toLp q‖^2 = ∫ y, ‖q y‖^2 ∂relativeUniform k a := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp] with y hy
    rw [hy, real_inner_self_eq_norm_sq]
  change ‖hf.toLp f‖^2 - ⟪hf.toLp f, heatL2Const hk ha 1⟫_ℝ^2 ≤ C * ‖hg.toLp g‖^2
  rw [he, moment hf, moment hg]
  simp only [Real.norm_eq_abs, sq_abs]
  refine le_trans (le_of_eq ?_) (pi f g hfg)
  have fi := hf.integrable (by norm_num)
  have sub : Integrable (fun y => f y ^ 2 - 2*m*f y) (relativeUniform k a) :=
    hf.integrable_sq.sub (fi.const_mul _)
  change _ = ∫ y, (f y - m)^2 ∂relativeUniform k a
  simp_rw [show ∀ y, (f y-m)^2 = f y ^ 2 - 2*m*f y + m^2 by intro y; ring]
  rw [integral_add sub (integrable_const _), integral_sub hf.integrable_sq (fi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  unfold m
  ring

lemma generator_gap (hk : 0 < k) (ha : 0 < a) (pi : GapPI (relativeUniform k a) C)
    (u : (neumannGeneratorL2 hk ha).domain)
    (hu : ⟪(u : HeatL2 k a), heatL2Const hk ha 1⟫_ℝ = 0) :
    ‖(u : HeatL2 k a)‖^2 ≤ -C * ⟪neumannGeneratorL2 hk ha u, (u : HeatL2 k a)⟫_ℝ := by
  obtain ⟨u, f, rfl⟩ := u
  let p := neumannResolventPair k a f
  have hp : p ∈ neumannGraph k a := neumannResolventPair_mem f
  have e := graph_gap hk ha pi p hp
  change ⟪p.fst, heatL2Const hk ha 1⟫_ℝ = 0 at hu
  rw [hu, zero_pow (by decide : 2 ≠ 0), sub_zero] at e
  have g := neumannLaplacianL2_form hk ha f hp
  calc
    _ ≤ C * ‖p.snd‖^2 := e
    _ = -C * (-⟪p.snd, p.snd⟫_ℝ) := by
      rw [neg_mul_neg]
      exact congrArg (fun x => C * x) (real_inner_self_eq_norm_sq p.snd).symm
    _ = _ := congrArg (fun x => -C * x) g.symm


/-- Spectral gap decay in the time convention of the Neumann generator. -/
theorem decay (hk : 0 < k) (ha : 0 < a) (pi : GapPI (relativeUniform k a) C)
    (hc : 0 < C) (f : HeatL2 k a) (hf : ⟪f, heatL2Const hk ha 1⟫_ℝ = 0)
    (t : ℝ≥0) : ‖neumannSemigroupL2 hk ha t f‖ ≤ exp (-(t : ℝ) / C) * ‖f‖ := by
  let u := fun s : ℝ => neumannSemigroupL2 hk ha s.toNNReal f
  let F := fun s : ℝ => exp (2 * s / C) * ‖u s‖^2
  have cont : Continuous u := heat_orbit_continuous hk ha f
  have der (s : ℝ) (hs : 0 < s) : ∃ d ≤ (0 : ℝ), HasDerivAt F d s := by
    obtain ⟨hm, _⟩ := neumannSemigroupL2_smoothing hk ha hs f
    let v := neumannGeneratorL2 hk ha ⟨u s, hm⟩
    have h0 : ⟪u s, heatL2Const hk ha 1⟫_ℝ = 0 := by
      unfold u
      rw [neumannSemigroupL2_symmetric, neumannSemigroupL2_const, hf]
    have gap : ‖u s‖^2 ≤ -C * ⟪v, u s⟫_ℝ := generator_gap hk ha pi ⟨_, hm⟩ h0
    rw [real_inner_comm] at gap
    have hu : HasDerivAt u v s := neumannSemigroupL2_hasDerivAt hk ha hs f hm
    have he := (((hasDerivAt_id' s).const_mul (2 : ℝ)).div_const C).exp
    refine ⟨_, ?_, he.mul hu.norm_sq⟩
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left gap (exp_pos (2 * s / C)).le]
  have anti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold F; fun_prop)
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨_, _, h⟩ := der s hs
      exact h.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨_, hd, h⟩ := der s hs
      rwa [h.deriv]
  have e := anti (le_refl 0 : (0:ℝ) ∈ Ici 0) (show (t:ℝ) ∈ Ici 0 from t.property) t.property
  simp only [F, u, Real.toNNReal_zero, mul_zero, zero_div, exp_zero,
    one_mul] at e
  erw [Real.toNNReal_coe, (neumannSemigroupL2 hk ha).map_zero_apply] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← exp_nat_mul]
  push_cast
  rw [show 2 * (-(t:ℝ) / C) = -(2 * t / C) by ring, exp_neg,
    ← div_eq_inv_mul, le_div_iff₀ (exp_pos _), mul_comm]
  exact e


theorem event_decay (hk : 0 < k) (ha : 0 < a) (pi : GapPI (relativeUniform k a) C)
    (hc : 0 < C) (hP : NeumannSpec k a P) (ht : 0 < t)
    (s : Set (V k)) (hs : MeasurableSet s) :
    (∫ x, |(P t x).real s - (relativeUniform k a).real s| ∂relativeUniform k a) ≤
      exp (-(t : ℝ) / C) := by
  let μ := relativeUniform k a
  have : IsProbabilityMeasure μ := relativeUniform_prob hk ha
  let f := fun x => s.indicator (fun _ => (1:ℝ)) x - μ.real s
  have hb (x) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    have h₁ : μ.real s ≤ 1 := measureReal_le_one
    have h₀ : 0 ≤ μ.real s := measureReal_nonneg
    by_cases h : x ∈ s <;> simp [f, h, abs_le] <;> linarith
  have hf : MemLp f 2 μ := MemLp.of_bound
    ((measurable_const.indicator hs).sub_const _).aestronglyMeasurable 1 (ae_of_all _ hb)
  have mean (ν : Measure (V k)) [IsProbabilityMeasure ν] :
      ∫ y, f y ∂ν = ν.real s - μ.real s := by
    unfold f
    rw [integral_sub ((integrable_const _).indicator hs) (integrable_const _),
      integral_indicator hs, setIntegral_const, integral_const, probReal_univ, one_smul,
      smul_eq_mul, mul_one]
  have zero : ⟪hf.toLp f, heatL2Const hk ha 1⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine Eq.trans (b := ∫ x, f x ∂μ) ?_ (by rw [mean, sub_self])
    apply integral_congr_ae
    have ho : heatL2Const hk ha 1 =ᵐ[μ] fun _ => (1 : ℝ) :=
      (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp
    filter_upwards [ho,hf.coeFn_toLp] with y hy hy'
    simp [hy, hy']
  have hn : ‖hf.toLp f‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, one_pow]
    refine le_trans (b := ∫ _ : V k, (1:ℝ) ∂μ) ?_ (by simp)
    apply integral_mono_ae (L2.integrable_inner _ _) (integrable_const _)
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
  let g := neumannSemigroupL2 hk ha t (hf.toLp f)
  have he : (fun x => (P t x).real s - μ.real s) =ᵐ[μ] g := by
    have ht' : 0 < (t : ℝ) := ht
    have e := heatSmoothed_ae hk ha ht' (hf.toLp f)
    rw [Real.toNNReal_coe] at e
    filter_upwards [e, ae_relativeBody (k := k) (a := a)] with x hx hm
    have eq := heat_action_L2 hk ha hP ht' hm hf
    rw [Real.toNNReal_coe] at eq
    have := hP.markov t
    exact (mean (P t x)).symm.trans (eq.trans hx)
  have hg := Lp.memLp g
  calc
    _ = ∫ x, ‖g x‖ ∂μ := integral_congr_ae (he.mono fun x hx => by
      exact (congrArg abs hx).trans (Real.norm_eq_abs _).symm)
    _ ≤ ‖g‖ := by
      rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable, Lp.norm_def]
      exact ENNReal.toReal_mono (MemLp.eLpNorm_lt_top hg).ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    _ ≤ _ := (decay hk ha pi hc _ zero t).trans (mul_le_of_le_one_right (exp_pos _).le hn)


def entropyError (C ε : ℝ) (k : ℕ) :=
  (2 * (transportBound C k / (4 * (ε * (k:ℝ)))) + log 4 + 1) / (k:ℝ)^(3/4:ℝ)

theorem entropyError_zero (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (entropyError C ε) atTop (𝓝 0) := by
  have hl := ((isLittleO_log_rpow_rpow_atTop (9/2) (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero
    ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (hl.const_mul (transportConstant C / (2 * ε))).add
    (hp.inv_tendsto_atTop.const_mul (log 4 + 1))
  rw [mul_zero, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : 0 < (n:ℝ) := by positivity
  simp only [Pi.inv_apply, Function.comp_apply, entropyError, transportBound]
  have e : (n:ℝ)^(3/2:ℝ) * (n:ℝ)^(1/4:ℝ) = n * (n:ℝ)^(3/4:ℝ) := by
    rw [← rpow_add hx, show (3/2:ℝ) + 1/4 = 1 + 3/4 by norm_num, rpow_add hx, rpow_one]
  field_simp
  linear_combination -4 * transportConstant C * (log n)^(9/2:ℝ) * e


theorem gapError_zero {B ε : ℝ} (hb : 0 < B) (he : 0 < ε) :
    Tendsto (fun n : ℕ => exp ((n:ℝ)^(3/4:ℝ)) * exp (-(ε*n) / (B * log n)))
      atTop (𝓝 0) := by
  have hl := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/4)).bound
    (show 0 < ε / (2 * B) by positivity)
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp))
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, eventually_gt_atTop 1] with n h hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hx : 0 < (n:ℝ) := by linarith
  have hlog := log_pos hn'
  simp only [Real.norm_eq_abs, rpow_one, abs_of_pos hlog, abs_of_pos (rpow_pos_of_pos hx _)] at h
  have eq : (n:ℝ)^(1/4:ℝ) * (n:ℝ)^(3/4:ℝ) = n := by
    rw [← rpow_add hx, show (1/4:ℝ)+3/4=1 by norm_num, rpow_one]
  simp only [Function.comp_apply, ← exp_add, exp_le_exp]
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hx (3/4)).le,
    congrArg (fun x => ε*x) eq]


open Reflection

theorem late_small (K : (n : ℕ) → HeatKernel n)
    (hp : ∀ n ≥ 2, NeumannSpec n n (K n)) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ relativeBody n n, ∀ u ∈ Small.late ε n,
        (K n u x).real (box n (A * log n))ᶜ ≤ δ := by
  let S := fun n => {x : V n // 2 ≤ n ∧ x ∈ relativeBody n n}
  choose μ hμ hb using exists_rawBM_driver
  have hm (n : ℕ) (_ : S n) : Nonempty (NormalMap n n) := by
    rename_i x
    have : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) x.property.1
    exact Skorokhod.reflectionNormalMap this (by positivity)
  let M := fun n x => Classical.choice (hm n x)
  have h (n : ℕ) (x : S n) : ReflectedRealization n (K n) (μ n) (translate n x.val)
      (fun w => (M n x).Z (x.val,w)) (fun w => (M n x).L (x.val,w)) := by
    have := hμ n
    have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) x.property.1
    exact reflected_at x.property.1 (by positivity) (hp n x.property.1) (M n x) (hb n)
      ((hp n x.property.1).stationaryNormalLaw hn (by positivity) (hb n)) x.property.2
  obtain ⟨A,hA,hl⟩ := Small.small_cells (S := S) (ν := fun n _ => μ n)
    (K := fun n _ => K n) (A := M) (y := fun _ x => x.val) h
  refine ⟨A,hA,fun ε he δ hd => ?_⟩
  filter_upwards [hl ε he _ (ENNReal.ofReal_pos.mpr hd), eventually_ge_atTop 2] with n h₁ hn x hx u hu
  let z : S n := ⟨x,hn,hx⟩
  obtain ⟨y,_,ey,law,_⟩ := (h n z).law
  have ey' : y = x := Subtype.ext (add_left_cancel ey)
  subst y
  let E := {w : E n | w ∈ Body n n ∧ ∀ p, w p ≤ A * log n}
  have me : MeasurableSet E := by
    change MeasurableSet (Body n n ∩ {w : BirkhoffMix.E n | ∀ p, w p ≤ A * log n})
    apply (compact_body n n).measurableSet.inter
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun p => measurableSet_le (by fun_prop) measurable_const
  have eq : translate n ⁻¹' E = box n (A * log n) := by
    ext v
    change (_ ∧ ∀ p, (n:ℝ)/n + v.val p ≤ _) ↔ _
    rw [div_self (by positivity : (n:ℝ) ≠ 0)]
    rfl
  have e := congrArg (fun m : Measure (BirkhoffMix.E n) => m Eᶜ) (law u)
  simp only [affineHeatLaw, Measure.map_apply ((h n z).measurable u).fst me.compl,
    Measure.map_apply continuous_translate.measurable me.compl, preimage_compl, eq] at e
  rw [measureReal_def, ← e]
  refine ENNReal.toReal_le_of_le_ofReal hd.le ((measure_mono ?_).trans (h₁ z))
  apply compl_subset_compl.mpr
  intro w hw
  exact ⟨(h n z).inside w u, hw u hu⟩


private lemma stationary_small (hk : 0 < k) (hP : NeumannSpec k k P)
    {δ R : ℝ} (hd : 0 ≤ δ) (s : ℝ≥0)
    (h : ∀ x ∈ relativeBody k k, (P s x).real (box k R)ᶜ ≤ δ) :
    (relativeUniform k k).real (box k R)ᶜ ≤ δ := by
  have ha : 0 < (k:ℝ) := by positivity
  have := relativeUniform_prob hk ha
  have := hP.markov s
  apply ENNReal.toReal_le_of_le_ofReal hd
  rw [← hP.stationary hk ha s, Measure.bind_apply (measurable_box k R).compl (P s).aemeasurable]
  calc
    _ ≤ ∫⁻ _ : V k, ENNReal.ofReal δ ∂relativeUniform k k := by
      apply lintegral_mono_ae
      filter_upwards [ae_relativeBody (k := k) (a := k)] with x hx
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).mpr (h x hx)
    _ = _ := by simp

private lemma power (hk : 0 < k) (hP : NeumannSpec k k P) :
    Smoothing.PowerBound k P := by
  obtain ⟨μ,hm,hb⟩ := exists_rawBM_driver k
  exact Harnack.of_stationaryNormalLaw hk (by positivity) hP hb
    (hP.stationaryNormalLaw hk (by positivity) hb)

lemma gap_log (hK : IsotropicCheegerBound) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, GapPI (relativeUniform n n) (B * log n) := by
  obtain ⟨b,hb,ho,_⟩ := gap_bounds hK
  obtain ⟨M,hM⟩ := ho.bound
  refine ⟨|M| + 1, by positivity, ?_⟩
  filter_upwards [hM, eventually_ge_atTop 2] with n hn hk
  apply (hb n hk).1.mono
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ))
  simp only [Real.norm_eq_abs, abs_of_nonneg hl] at hn
  exact ((le_abs_self _).trans hn).trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self M]) hl)


private lemma allowance {A ε x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) (he : 0 < ε) :
    2 * (2 * (A * log x) * x^2 / (4 * (ε * x))) + log 4 + 1 ≤
      (A / ε + (log 4 + 1)) * x * log x := by
  have hp : 0 < x := by linarith
  have e : 2 * (2 * (A * log x) * x^2 / (4 * (ε * x))) = A / ε * x * log x := by
    field_simp; ring
  rw [e]
  have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hx hl)
    (show 0 ≤ log 4 + 1 by positivity)
  linarith

theorem dilated (K : (n : ℕ) → HeatKernel n) (hp : ∀ n ≥ 2, NeumannSpec n n (K n))
    (hK : IsotropicCheegerBound) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ relativeBody n n,
      heatTV (K n) n (((1/2 + 4 * ε) * n : ℝ).toNNReal) x ≤ η := by
  obtain ⟨A,hA,hs⟩ := late_small K hp
  obtain ⟨B,hB,hg⟩ := gap_log hK
  let C := A / ε + (log 4 + 1)
  let δ := min (η / 6) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' := hs ε he δ hd
  have err := (entropyError_zero C he).add (gapError_zero hB he)
  rw [zero_add] at err
  filter_upwards [hd', hg, eventually_ge_atTop 2, err.eventually (gt_mem_nhds (half_pos hη)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max A 1))] with n hsmall hgap hn herr hl x hx
  have hn' : 0 < n := by omega
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₂ : 0 < (n:ℝ) := by positivity
  have hl₁ : 1 ≤ log n := (le_max_right _ _).trans hl
  have hl₂ : 0 < log n := by linarith
  let s := ((1/2 + ε) * n : ℝ).toNNReal
  let u := (ε * n : ℝ).toNNReal
  have es : (s:ℝ) = (1/2+ε)*n := Real.coe_toNNReal _ (by positivity)
  have eu : (u:ℝ) = ε*n := Real.coe_toNNReal _ (by positivity)
  have ht : 0 < u := Real.toNNReal_pos.mpr (by positivity)
  have ls : s ∈ Small.late ε n := by
    unfold Small.late
    simp only [mem_ofPred_eq, es]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right (by linarith) hn₂.le⟩
  have lu : s + u ∈ Small.late ε n := by
    unfold Small.late
    simp only [mem_ofPred_eq, NNReal.coe_add, es, eu]
    exact ⟨le_add_of_nonneg_right (by positivity), by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hn₂.le⟩
  have hP := hp n hn
  have := hP.markov s
  have h₀ := fun y hy => hsmall y hy s ls
  have h₁ (y) (hy : y ∈ relativeBody n n) :
      (K n (s+u) y).real (box n ((log n)^2))ᶜ ≤ δ := by
    apply le_trans _ (hsmall y hy (s+u) lu)
    have := hP.markov (s+u)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    apply compl_subset_compl.mpr
    intro z hz
    exact ⟨hz.1, fun p => (hz.2 p).trans (by
      rw [sq]; exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hl) hl₂.le)⟩
  have sem (v : ℝ≥0) : K n (v+u) x = K n u ∘ₘ K n v x := hP.semigroup v u x hx
  have h₁' := h₁ x hx
  rw [sem] at h₁'
  have hC : 2 * (2 * (A * log n) * (n:ℝ)^2 / (4 * u)) + log 4 + 1 ≤ C * n * log n := by
    rw [eu]; exact allowance hn₁ hl₁ he
  have ht' := three_intervals hn hl₁ hP (power hn' hP) ht (by positivity)
    (min_le_right _ _) (h₀ x hx) h₁' (stationary_small hn' hP hd.le s h₀)
    (stationary_small hn' hP hd.le (s+u) h₁) (hP.stationary hn' hn₂ u) hC
    (rpow_pos_of_pos hn₂ (3/4)) (event_decay hn' hn₂ hgap (by positivity) hP ht)
  have clock : ((1/2 + 4 * ε) * n : ℝ).toNNReal = s + u + u + u := by
    apply NNReal.eq
    simp only [NNReal.coe_add, es, eu, Real.coe_toNNReal _ (by positivity : 0 ≤ (1/2 + 4*ε)*n)]
    ring
  rw [heatTV, clock, sem, sem, sem]
  apply ht'.trans
  rw [eu]
  change entropyError C ε n + exp ((n:ℝ)^(3/4:ℝ)) * exp (-(ε*n)/(B*log n)) < η/2 at herr
  unfold entropyError at herr
  linarith [show δ ≤ η/6 from min_le_left _ _]


lemma rescale_le {Q : HeatKernel k} (hk : 2 ≤ k) (hP : NeumannSpec k 1 P)
    (hQ : NeumannSpec k k Q) {x : V k} (hx : x ∈ relativeBody k 1) (t : ℝ≥0) :
    heatTV P 1 t x ≤ heatTV Q k (((k:ℝ)^2 * t).toNNReal) ((k:ℝ) • x) := by
  have hn : 0 < k := by omega
  have ha : 0 < (k:ℝ) := by positivity
  let e := heatScale k k ha
  have hb : e ⁻¹' relativeBody k k = relativeBody k 1 := by
    simpa using (scale_body (k := k) (a := 1) ha)
  have hμ := map_relativeUniform hn one_pos ha e hb
  have hQ' : NeumannSpec k ((k:ℝ) * 1) Q := by simpa
  have h : (P t x).map e = Q (((k:ℝ)^2 * t).toNNReal) ((k:ℝ) • x) :=
    hP.rescale hQ' (neumannUnique hn one_pos) hk one_pos ha t hx
  have := hP.markov t
  have := relativeUniform_prob hn one_pos
  have back (μ : Measure (V k)) : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp [Function.comp_def]
  have l := tv_map_le ((P t x).map e) ((relativeUniform k 1).map e) e.symm.continuous.measurable
  rw [back, back, h, hμ] at l
  exact l

lemma later (hk : 0 < k) (hP : NeumannSpec k 1 P) {x : V k}
    (hx : x ∈ relativeBody k 1) {s t : ℝ≥0} (hle : s ≤ t) :
    heatTV P 1 t x ≤ heatTV P 1 s x := by
  obtain ⟨r,rfl⟩ := exists_add_of_le hle
  have := hP.markov r
  have := hP.markov s
  have := relativeUniform_prob hk one_pos
  have h := contractive (P r) (P s x) (relativeUniform k 1)
  rw [hP.stationary hk one_pos r] at h
  rw [heatTV, hP.semigroup s r x hx]
  exact h

end BirkhoffMix.Upper

namespace BirkhoffMix
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology

def worstTV {k : ℕ} (P : HeatKernel k) (t : ℝ) : ℝ :=
  sSup (heatTV P 1 t.toNNReal '' relativeBody k 1)

def worstAt (K : (n : ℕ) → HeatKernel n) (c : ℝ) (n : ℕ) : ℝ :=
  worstTV (K n) (c / n)

/-- Uniform upper bound above the cutoff, in the original unit-margin clock. -/
theorem upper {K : (n : ℕ) → HeatKernel n} (hp : ∀ n ≥ 2, NeumannSpec n 1 (K n))
    (hK : IsotropicCheegerBound) {c : ℝ} (hc : 1/2 < c) :
    Tendsto (worstAt K c) atTop (𝓝 0) := by
  have ex (n : ℕ) : ∃ Q : HeatKernel n, 2 ≤ n → NeumannSpec n n Q := by
    by_cases hn : 2 ≤ n
    · obtain ⟨Q,h⟩ := exists_neumannSpec (by omega : 0 < n) (by positivity : 0 < (n:ℝ))
      exact ⟨Q, fun _ => h⟩
    · exact ⟨K n, fun h => (hn h).elim⟩
  choose Q hQ using ex
  let ε := min ((c - 1/2) / 4) (1/2)
  have he : 0 < ε := lt_min (by linarith) (by norm_num)
  have hu : ε ≤ 1/2 := min_le_right _ _
  have hle : 1/2 + 4*ε ≤ c := by linarith [show ε ≤ (c - 1/2)/4 from min_le_left _ _]
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [Upper.dilated Q hQ hK he hu (half_pos hη), eventually_ge_atTop 2]
    with n h hn
  have hn' : 0 < n := by omega
  have ha : 0 < (n:ℝ) := by positivity
  have ne : (relativeBody n 1).Nonempty :=
    ⟨0, interior_subset (zero_mem_interior_relativeBody hn' one_pos)⟩
  have ub : worstAt K c n ≤ η / 2 := by
    apply csSup_le (ne.image _)
    rintro _ ⟨x,hx,rfl⟩
    let t := ((1/2 + 4*ε) / n : ℝ).toNNReal
    have ht : t ≤ (c / n).toNNReal :=
      Real.toNNReal_mono (div_le_div_of_nonneg_right hle ha.le)
    apply (Upper.later hn' (hp n hn) hx ht).trans
    apply (Upper.rescale_le hn (hp n hn) (hQ n hn) hx t).trans
    have clock : (n:ℝ)^2 * t = (1/2 + 4*ε) * n := by
      unfold t
      rw [Real.coe_toNNReal _ (by positivity)]
      field_simp
    rw [clock]
    apply h
    have hb : heatScale n n ha ⁻¹' relativeBody n n = relativeBody n 1 := by
      simpa using (scale_body (k := n) (a := 1) ha)
    exact (show x ∈ heatScale n n ha ⁻¹' relativeBody n n by rwa [hb])
  have lb : 0 ≤ worstAt K c n := by
    apply Real.sSup_nonneg
    rintro _ ⟨x,hx,rfl⟩
    exact tv_nonneg _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg lb]
  exact ub.trans_lt (half_lt_self hη)

end BirkhoffMix

