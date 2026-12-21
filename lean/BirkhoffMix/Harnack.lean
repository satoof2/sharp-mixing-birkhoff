module
public import BirkhoffMix.Reflect
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import BirkhoffMix.Skorokhod
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Prod
public import BirkhoffMix.HeatAPI
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {k : ℕ} {a : ℝ} {P : HeatKernel k}

/-- Power Harnack on the entire closed body, in the centered coordinates of HeatAPI. -/
def DimensionFreeHarnack (a : ℝ) (P : HeatKernel k) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ p : ℝ, 1 < p → ∀ x ∈ relativeBody k a, ∀ y ∈ relativeBody k a,
    ∀ f : V k → ℝ, Measurable f → (∀ z, 0 ≤ f z) → (∃ M, ∀ z, f z ≤ M) →
    |∫ z, f z ∂P t x| ^ p ≤ (∫ z, f z ^ p ∂P t y) *
      exp (p * dist x y ^ 2 / (4 * (p-1) * t))

namespace Harnack
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Centered heat increment of covariance (2b)⁻¹ I, written in precision coordinates. -/
def weight (b : ℝ) (z : H) :=
  exp (-b * ‖z‖^2 - log ((π / b) ^ ((Module.finrank ℝ H : ℝ) / 2)))

variable {b p : ℝ}

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private lemma weight_pos (b : ℝ) (z : H) : 0 < weight b z := exp_pos _

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private lemma weight_cont (b : ℝ) : Continuous (weight (H := H) b) := by
  unfold weight
  fun_prop

private lemma weight_mass (hb : 0 < b) (v : H) :
    ∫ z : H, weight b (z-v) = 1 := by
  rw [integral_sub_right_eq_self (weight b)]
  simp only [weight, exp_sub]
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, exp_log (by positivity),
    div_self (by positivity)]

private lemma weight_int (hb : 0 < b) (v : H) :
    Integrable (fun z => weight b (z-v)) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans (weight_mass hb v))

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private lemma weight_shift (hp : 1 < p) (b : ℝ) (z v : H) :
    weight b (z-v) ^ p = weight b z * exp (p * b * ‖v‖^2 / (p-1)) *
      weight b (z - (p/(p-1)) • v) ^ (p-1) := by
  have hd : 0 < p-1 := by linarith
  simp only [weight, ← exp_mul, ← exp_add, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, norm_div, Real.norm_eq_abs, abs_of_pos hd, abs_of_pos (show 0 < p by linarith)]
  congr 1
  field_simp
  ring

private lemma root_memLp {f : H → ℝ} (hi : Integrable f) (hf : ∀ z, 0 ≤ f z) (hp : 0 < p) :
    MemLp (fun z => f z ^ p⁻¹) (ENNReal.ofReal p) volume := by
  have hm := (continuous_rpow_const (q := p⁻¹) (by positivity)).comp_aestronglyMeasurable hi.1
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top).mp
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal hp.le,
    norm_of_nonneg (rpow_nonneg (hf _) _), rpow_inv_rpow (hf _) hp.ne'] using hi

private lemma integrate_power {F G W : H → ℝ} {C : ℝ} (hp : 1 < p)
    (hf : ∀ z, 0 ≤ F z) (hg : ∀ z, 0 ≤ G z) (hw : ∀ z, 0 ≤ W z)
    (ig : Integrable G) (iw : Integrable W) (mw : ∫ z, W z = 1)
    (h : ∀ z, F z ^ p ≤ G z * exp C * W z ^ (p-1)) :
    (∫ z, F z) ^ p ≤ (∫ z, G z) * exp C := by
  have h0 : 0 < p := by linarith
  have hd : 0 < p-1 := by linarith
  let q := p / (p-1)
  have hq : 0 < q := div_pos h0 hd
  have hpq : p.HolderConjugate q := holderConjugate_iff.mpr ⟨hp, by unfold q; field_simp; ring⟩
  let L := fun z => G z * exp C
  have hl (z) : 0 ≤ L z := mul_nonneg (hg _) (exp_pos _).le
  have il := root_memLp (ig.mul_const (exp C)) hl h0
  have ir := root_memLp iw hw hq
  have := hpq.ennrealOfReal
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun z => rpow_nonneg (hl z) _) (ae_of_all _ fun z => rpow_nonneg (hw z) _) il ir
  simp only [rpow_inv_rpow (hl _) h0.ne', rpow_inv_rpow (hw _) hq.ne', mw, one_rpow,
    mul_one, one_div] at hh
  rw [← integral_mul_const]
  apply (le_rpow_inv_iff_of_pos (integral_nonneg hf) (integral_nonneg hl) h0).mp
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ hf) (il.integrable_mul ir) ?_) hh
  refine ae_of_all _ fun z => ?_
  change F z ≤ L z ^ p⁻¹ * W z ^ q⁻¹
  rw [← rpow_le_rpow_iff (hf z) (mul_nonneg (rpow_nonneg (hl _) _) (rpow_nonneg (hw _) _)) h0,
    mul_rpow (rpow_nonneg (hl _) _) (rpow_nonneg (hw _) _), rpow_inv_rpow (hl _) h0.ne',
    ← rpow_mul (hw _), show q⁻¹ * p = p-1 by unfold q; field_simp]
  exact h z

/-- Iterate Gaussian increments followed by a common nonexpansive map. -/
def steps (R : H → H) (b : ℝ) (f : H → ℝ) : ℕ → H → ℝ
  | 0 => f
  | n+1 => fun x => ∫ z, steps R b f n (R (x+z)) * weight b z

variable {R : H → H} {f : H → ℝ} {M : ℝ}

private lemma steps_nonneg (hf : ∀ z, 0 ≤ f z) (R : H → H) (b : ℝ) (n : ℕ) (x : H) :
    0 ≤ steps R b f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact integral_nonneg fun z => mul_nonneg (ih _) (weight_pos b z).le

private lemma weight_zero (hb : 0 < b) : Integrable (weight (H := H) b) := by
  simpa using weight_int hb (0 : H)

private lemma steps_regular (hr : Continuous R) (hb : 0 < b)
    (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M) (n : ℕ) :
    Continuous (steps R b f n) ∧ ∀ x, steps R b f n x ≤ M := by
  induction n with
  | zero => exact ⟨hf,hm⟩
  | succ n ih =>
    have hw : Continuous (weight (H := H) b) := weight_cont b
    have hu (x z : H) : steps R b f n (R (x+z)) * weight b z ≤ M * weight b z :=
      mul_le_mul_of_nonneg_right (ih.2 _) (weight_pos _ _).le
    have hi := (weight_zero (H := H) hb).const_mul M
    have hn (x z : H) := mul_nonneg (steps_nonneg h0 R b n (R (x+z))) (weight_pos b z).le
    rw [steps]
    constructor
    · exact continuous_of_dominated
        (fun x => ((ih.1.comp (hr.comp (continuous_const.add continuous_id))).mul hw).aestronglyMeasurable)
        (fun x => ae_of_all _ fun z => by rw [norm_of_nonneg (hn x z)]; exact hu x z) hi
        (ae_of_all _ fun z => (ih.1.comp (hr.comp (continuous_id.add continuous_const))).mul
          continuous_const)
    · intro x
      refine (integral_mono_of_nonneg (ae_of_all _ (hn x)) hi (ae_of_all _ (hu x))).trans_eq ?_
      rw [integral_const_mul, show ∫ z : H, weight b z = 1 by simpa using weight_mass hb (0 : H),
        mul_one]

private lemma steps_int (hr : Continuous R) (hb : 0 < b)
    (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M) (n : ℕ) (x : H) :
    Integrable (fun z => steps R b f n (R (x+z)) * weight b z) := by
  obtain ⟨hc,hu⟩ := steps_regular hr hb hf h0 hm n
  exact (weight_zero hb).bdd_mul (hc.comp (hr.comp
    (continuous_const.add continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun z => (norm_of_nonneg (steps_nonneg h0 R b n _)).trans_le (hu _))

/-- Each step pays for at most d units of displacement. Projection cannot
increase the separation left for the remaining steps. -/
private theorem displaced (hr : LipschitzWith 1 R) (hb : 0 < b) (hp : 1 < p)
    (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M)
    (n : ℕ) (x y : H) (d : ℝ) (_hd : 0 ≤ d) (hxy : dist x y ≤ n * d) :
    steps R b f n x ^ p ≤ steps R b (fun z => f z ^ p) n y *
      exp (n * (p * b * d^2 / (p-1))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  induction n generalizing x y with
  | zero =>
    have : x = y := dist_le_zero.mp (by simpa using hxy)
    simp [steps,this]
  | succ n ih =>
    rw [Nat.cast_succ] at hxy ⊢
    let v := ((n : ℝ)+1)⁻¹ • (x-y)
    have hv : ‖v‖ ≤ d := by
      rw [show v = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        ← dist_eq_norm]
      exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < n+1)).mpr hxy
    have hs (z : H) : dist (R (x+(z-v))) (R (y+z)) ≤ n*d := by
      have hr' : dist (R (x+(z-v))) (R (y+z)) ≤ dist (x+(z-v)) (y+z) := by
        simpa using hr.dist_le_mul (x+(z-v)) (y+z)
      refine hr'.trans ?_
      have he : x+(z-v)-(y+z) = (n : ℝ) • v := by
        have h : ((n : ℝ)+1) • v = x-y := smul_inv_smul₀ (by positivity) _
        rw [add_smul,one_smul] at h
        rw [show x+(z-v)-(y+z) = (x-y)-v by abel, ← h,add_sub_cancel_right]
      rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    let g := fun z => f z ^ p
    have hg (z) : 0 ≤ g z := rpow_nonneg (h0 _) _
    have ig := steps_int hr.continuous hb (f := g) ((continuous_rpow_const hp0.le).comp hf)
      hg (fun z => rpow_le_rpow (h0 z) (hm z) hp0.le) n y
    simp only [steps]
    rw [← integral_sub_right_eq_self
      (fun z => steps R b f n (R (x+z)) * weight b z) v]
    refine integrate_power hp
      (fun z => mul_nonneg (steps_nonneg h0 _ _ _ _) (weight_pos _ _).le)
      (fun z => mul_nonneg (steps_nonneg hg _ _ _ _) (weight_pos _ _).le)
      (fun z => (weight_pos _ _).le) ig (weight_int hb ((p/(p-1)) • v))
      (weight_mass hb _) ?_
    intro z
    rw [mul_rpow (steps_nonneg h0 _ _ _ _) (weight_pos _ _).le, weight_shift hp]
    have hc : p*b*‖v‖^2/(p-1) ≤ p*b*d^2/(p-1) := by gcongr
    calc
      _ ≤ (steps R b g n (R (y+z)) * exp (n * (p*b*d^2/(p-1)))) *
          (weight b z * exp (p*b*d^2/(p-1)) * weight b (z - (p/(p-1)) • v) ^ (p-1)) := by
        have hw := weight_pos b z
        have hw' := weight_pos b (z - (p/(p-1)) • v)
        exact mul_le_mul (ih _ _ (hs z))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hc) hw.le)
            (rpow_nonneg hw'.le _)) (by positivity)
          (mul_nonneg (steps_nonneg hg _ _ _ _) (exp_pos _).le)
      _ = _ := by rw [add_mul (n : ℝ), one_mul, exp_add]; ring

theorem steps_power (hr : LipschitzWith 1 R) {t : ℝ} (ht : 0 < t) (hp : 1 < p)
    (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M)
    {n : ℕ} (hn : 0 < n) (x y : H) :
    steps R (n/(4*t)) f n x ^ p ≤ steps R (n/(4*t)) (fun z => f z ^ p) n y *
      exp (p * dist x y ^ 2 / (4 * (p-1) * t)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp' : 0 < p-1 := by linarith
  convert displaced hr (b := n/(4*t)) (by positivity) hp hf h0 hm n x y
    (dist x y / n) (by positivity) (by rw [mul_div_cancel₀ _ hn'.ne']) using 3
  field_simp

/-- Approximate simultaneously for both endpoint laws. Clipping gives a
common bound, including when the two measures are singular. -/
private theorem approx_ae (μ : Measure H) [IsFiniteMeasure μ] (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M) :
    ∃ g : ℕ → H → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n z, 0 ≤ g n z) ∧
      (∀ n z, g n z ≤ M) ∧ ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
  have hi : Integrable f μ := (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun z => (norm_of_nonneg (h0 z)).trans_le (hm z))
  let ε := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ)+1))
  have he (n) : ε n ≠ 0 := by unfold ε; positivity
  choose g hg _ using fun n => (memLp_one_iff_integrable.mpr hi).exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top (he n)
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hn : Tendsto (fun n => eLpNorm ((g n : H → ℝ) - f) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hg n
  obtain ⟨u,_,hu⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hn).exists_seq_tendsto_ae
  have hM := (h0 0).trans (hm 0)
  refine ⟨fun n z => min M (max 0 (g (u n) z)),fun n => by fun_prop,
    fun n z => le_min hM (le_max_left _ _),fun n z => min_le_left _ _,?_⟩
  filter_upwards [hu] with z hz
  simpa [max_eq_right (h0 z), min_eq_right (hm z)] using
    (tendsto_const_nhds (x := M)).min ((tendsto_const_nhds (x := (0 : ℝ))).max hz)

theorem borel_power (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : 1 < p) (C : ℝ)
    (h : ∀ g : H → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ M) →
      (∫ z, g z ∂μ) ^ p ≤ (∫ z, g z ^ p ∂ν) * C)
    (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M) :
    |∫ z, f z ∂μ| ^ p ≤ (∫ z, f z ^ p ∂ν) * C := by
  have hp0 : 0 < p := by linarith
  obtain ⟨g,hg,hn,hb,ht⟩ := approx_ae (μ+ν) hf h0 hm
  rw [ae_add_measure_iff] at ht
  have hl := tendsto_integral_of_dominated_convergence (μ := μ) (F := g) (fun _ => M)
    (fun n => (hg n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun z => (norm_of_nonneg (hn n z)).trans_le (hb n z)) ht.1
  have hr := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n z => g n z ^ p) (f := fun z => f z ^ p) (fun _ => M ^ p)
    (fun n => ((continuous_rpow_const hp0.le).comp (hg n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun z =>
      (norm_of_nonneg (rpow_nonneg (hn n z) p)).trans_le (rpow_le_rpow (hn n z) (hb n z) hp0.le))
    (ht.2.mono fun _ hz => (continuous_rpow_const hp0.le).continuousAt.tendsto.comp hz)
  rw [abs_of_nonneg (integral_nonneg h0)]
  exact le_of_tendsto_of_tendsto ((continuous_rpow_const hp0.le).continuousAt.tendsto.comp hl)
    (hr.mul_const C) (Eventually.of_forall fun n => h _ (hg n) (hn n) (hb n))

open Skorokhod

/-- The increment law on a mesh with step size 1/(4b). -/
def incrementLaw (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (b : ℝ) : Measure H :=
  volume.withDensity (fun z => ENNReal.ofReal (weight b z))

private lemma increment_integral (b : ℝ) (f : H → ℝ) :
    ∫ z, f z ∂incrementLaw H b = ∫ z, f z * weight b z := by
  rw [incrementLaw, integral_withDensity_eq_integral_toReal_smul
    (weight_cont b).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos _ _).le, smul_eq_mul, mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma one_step [IsProbabilityMeasure μ] (hr : Continuous R) (hb : 0 < b)
    (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M)
    {X Z : Ω → H} (hx : Measurable X) (hz : HasLaw Z (incrementLaw H b) μ)
    (hind : IndepFun X Z μ) (l : ℕ) :
    (∫ ω, steps R b f l (R (X ω + Z ω)) ∂μ) =
      ∫ ω, steps R b f (l+1) (X ω) ∂μ := by
  have hX : HasLaw X (μ.map X) μ := ⟨hx.aemeasurable, rfl⟩
  have hν : IsProbabilityMeasure (incrementLaw H b) := by
    rw [← hz.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  let G := fun z : H × H => steps R b f l (R (z.1 + z.2))
  have hg : Continuous G := (steps_regular hr hb hf h0 hm l).1.comp
    (hr.comp (continuous_fst.add continuous_snd))
  have hi : Integrable G ((μ.map X).prod (incrementLaw H b)) :=
    (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ fun z =>
      (norm_of_nonneg (steps_nonneg h0 _ _ _ _)).trans_le ((steps_regular hr hb hf h0 hm l).2 _))
  calc
    _ = ∫ z, G z ∂(μ.map X).prod (incrementLaw H b) :=
      (hind.hasLaw_prod hX hz).integral_comp hg.aestronglyMeasurable
    _ = ∫ x, steps R b f (l+1) x ∂μ.map X := by
      rw [integral_prod _ hi]
      exact integral_congr_ae (ae_of_all _ fun x => increment_integral b (fun z => G (x,z)))
    _ = _ := (hX.integral_comp (steps_regular hr hb hf h0 hm (l+1)).1.aestronglyMeasurable).symm

variable {K : Set H}

/-- Brownian input on the unit interval with variance rate 2t. Only the
deterministic dyadic increment laws and independence from the past are used. -/
structure DyadicDriver (μ : Measure Ω) (w : ℝ → Ω → H) (t : ℝ) : Prop where
  measurable : ∀ s, Measurable (w s)
  continuous : ∀ᵐ ω ∂μ, ContinuousOn (fun s => w s ω) (Icc 0 1)
  law : ∀ m j : ℕ, j < 2^m → HasLaw
    (fun ω => w (dyadicTime m (j+1)) ω - w (dyadicTime m j) ω)
    (incrementLaw H ((2:ℝ)^m / (4*t))) μ
  indep : ∀ m j : ℕ, j < 2^m → IndepFun
    (fun ω (i : ℕ) => w (dyadicTime m (min i j)) ω)
    (fun ω => w (dyadicTime m (j+1)) ω - w (dyadicTime m j) ω) μ

private lemma grid_meas (hc : IsComplete K) (hv : Convex ℝ K) (x : K) (j : ℕ) :
    Measurable (fun w : ℕ → H => gridPosition hc hv x w j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact (project_lipschitz ⟨x.val,x.property⟩ hc hv).continuous.measurable.comp
      (ih.add ((measurable_pi_apply _).sub (measurable_pi_apply _)))

private lemma grid_steps [IsProbabilityMeasure μ]
    {w : ℝ → Ω → H} {t : ℝ} (ht : 0 < t) (hw : DyadicDriver μ w t)
    (hc : IsComplete K) (hv : Convex ℝ K) (x : K)
    (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M)
    (m i l : ℕ) (hi : i ≤ 2^m) :
    let R := project ⟨x.val,x.property⟩ hc hv
    let b := (2:ℝ)^m / (4*t)
    (∫ ω, steps R b f l (gridPosition hc hv x (fun j => w (dyadicTime m j) ω) i) ∂μ)
      = steps R b f (i+l) x := by
  intro R b
  induction i generalizing l with
  | zero => simp [gridPosition]
  | succ i ih =>
    let X := fun ω => gridPosition hc hv x (fun j => w (dyadicTime m j) ω) i
    have hx : Measurable X := (grid_meas hc hv x i).comp (Measurable.of_eval fun _ =>
      hw.measurable _)
    have hind := (hw.indep m i hi).comp (grid_meas hc hv x i) measurable_id
    have he : (fun u => gridPosition hc hv x u i) ∘
        (fun ω (j : ℕ) => w (dyadicTime m (min j i)) ω) = X := by
      funext ω
      exact gridPosition_congr hc hv x i fun j hj => by simp only [min_eq_left hj]
    rw [he, Function.id_comp] at hind
    have hs := one_step (project_lipschitz ⟨x.val,x.property⟩ hc hv).continuous
      (by positivity) hf h0 hm hx (hw.law m i hi) hind l
    rw [show i+1+l = i+(l+1) by omega]
    exact hs.trans (ih (l+1) (by omega))

/-- Endpoint law in unit-time coordinates. The probability space and driver
may depend on the starting point. -/
def NormalLaw (Ω : Type*) [MeasurableSpace Ω] (K : Set H) (t : ℝ) (x : H)
    (ν : Measure H) : Prop :=
  ∃ (μ : Measure Ω) (w : ℝ → Ω → H) (Z : Ω → H), IsProbabilityMeasure μ ∧
    DyadicDriver μ w t ∧ HasLaw Z ν μ ∧ ∀ᵐ ω ∂μ, ∃ D : ℝ → H,
      IsNormalSolution K x (fun s => w s ω) D 1 ∧ Z ω = position x (fun s => w s ω) D 1

variable {o : H} {r t : ℝ} {ν : Measure H}

theorem NormalLaw.limit (hc : IsComplete K) (hv : Convex ℝ K)
    (hr : 0 < r) (hball : Metric.closedBall o r ⊆ K) (hK : Bornology.IsBounded K)
    (ht : 0 < t) (x : K) (h : NormalLaw Ω K t x.val ν)
    (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M) :
    Tendsto (fun m : ℕ => steps (project ⟨x.val,x.property⟩ hc hv)
      ((2:ℝ)^m/(4*t)) f (2^m) x.val) atTop (𝓝 (∫ z, f z ∂ν)) := by
  obtain ⟨μ,w,Z,hμ,hw,hz,hs⟩ := h
  let F := fun (m : ℕ) ω => f (gridPosition hc hv x (fun j => w (dyadicTime m j) ω) (2^m))
  have he (m : ℕ) := grid_steps ht hw hc hv x hf h0 hm m (2^m) 0 le_rfl
  rw [← hz.integral_comp hf.aestronglyMeasurable]
  suffices Tendsto (fun m => ∫ ω, F m ω ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂μ)) by
    convert this using 1
    funext m
    exact (he m).symm
    rfl
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun m => (hf.measurable.comp ((grid_meas hc hv x (2^m)).comp
      (Measurable.of_eval fun j => hw.measurable (dyadicTime m j)))).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ fun ω => (norm_of_nonneg (h0 _)).trans_le (hm _))
  filter_upwards [hw.continuous,hs] with ω hω hsol
  obtain ⟨D,hD,hZ⟩ := hsol
  obtain ⟨d,hd,hl⟩ := exists_unit_normalSolution hc hv x hω hr hball hK
  have hd1 : d 1 = D 1 := hd.eqOn hD (by simp)
  have h1 (m : ℕ) : dyadicLeft m 1 = 2^m := by
    rw [dyadicLeft,one_mul,show (2:ℝ)^m=↑((2:ℕ)^m) by norm_cast,Nat.floor_natCast]
  have hu := (dyadic_position_tendsto hc hv x hω hl).tendsto_at
    (show (1:ℝ) ∈ Icc 0 1 by simp)
  rw [hZ]
  simp only [h1,hd1] at hu
  exact hf.continuousAt.tendsto.comp hu

/-- Two independent representations suffice. The projection estimate has
no dependence on the dimension, inradius, or distance to the boundary. -/
theorem normal_power (hc : IsComplete K) (hv : Convex ℝ K)
    (hr : 0 < r) (hball : Metric.closedBall o r ⊆ K) (hK : Bornology.IsBounded K)
    (ht : 0 < t) (hp : 1 < p) (x y : K) {ξ : Measure H}
    (hx : NormalLaw Ω K t x.val ν) (hy : NormalLaw Ω K t y.val ξ)
    (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) (hm : ∀ z, f z ≤ M) :
    (∫ z, f z ∂ν) ^ p ≤ (∫ z, f z ^ p ∂ξ) *
      exp (p * dist x.val y.val ^ 2 / (4 * (p-1) * t)) := by
  have hp0 : 0 ≤ p := by linarith
  have hl := hx.limit hc hv hr hball hK ht x hf h0 hm
  have hu := hy.limit hc hv hr hball hK ht y ((continuous_rpow_const hp0).comp hf)
    (fun z => rpow_nonneg (h0 z) p) (fun z => rpow_le_rpow (h0 z) (hm z) hp0)
  refine le_of_tendsto_of_tendsto ((continuous_rpow_const hp0).continuousAt.tendsto.comp hl)
    (hu.mul_const _) (Eventually.of_forall fun m => ?_)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Function.comp_apply] using!
    steps_power (project_lipschitz ⟨x.val,x.property⟩ hc hv) ht hp hf h0 hm
      (n := 2^m) (by positivity) x.val y.val

/-- The identification needed from the Neumann problem, only in volume law. -/
def HasNormalRepresentation (Ω : Type*) [MeasurableSpace Ω] (a : ℝ) (P : HeatKernel k) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ᵐ x ∂relativeUniform k a, NormalLaw Ω (relativeBody k a) t x (P t x)

private lemma extend_le (hk : 0 < k) (ha : 0 < a) {u v : V k → ℝ}
    (hu : ContinuousOn u (relativeBody k a)) (hv : ContinuousOn v (relativeBody k a))
    {x : V k} (hx : x ∈ relativeBody k a)
    (h : ∀ᵐ z ∂relativeUniform k a, u z ≤ v z) : u x ≤ v x := by
  have he : (fun z => min (u z) (v z)) =ᵐ[relativeUniform k a] u :=
    h.mono fun _ hz => min_eq_left hz
  rw [relativeUniform, Measure.ae_ennreal_smul_measure_eq
    (ENNReal.inv_ne_zero.mpr (relative_volume_lt_top k a).ne)] at he
  have hs : relativeBody k a ⊆ closure (interior (relativeBody k a)) := by
    rw [(convex_relativeBody k a).closure_interior_eq_closure_of_nonempty_interior
      ⟨0, zero_mem_interior_relativeBody hk ha⟩]
    exact subset_closure
  exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq he (hu.inf hv) hu hs hx)

private lemma spatial (hP : NeumannSpec k a P) (t : ℝ≥0) {g : V k → ℝ}
    (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ M) :
    ContinuousOn (fun x => ∫ z, g z ∂P t x) (relativeBody k a) := by
  let G := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ M (by
    intro x y
    change dist (g x) (g y) ≤ M
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hn x, hn y, hb x, hb y])
  have h := (hP.weak G).spatial (t : ℝ) t.property
  rw [Real.toNNReal_coe] at h
  exact h

/-- Power Harnack at every pair of starting points, including corners.
The a.e. normal representation suffices by continuity on the closed body. -/
theorem dimensionFreeHarnack (hk : 0 < k) (ha : 0 < a) (hP : NeumannSpec k a P)
    (hrep : HasNormalRepresentation Ω a P) : DimensionFreeHarnack a P := by
  intro t ht p hp x hx y hy f hf h0 hM
  obtain ⟨M,hm⟩ := hM
  have := hP.markov t
  refine borel_power (P t x) (P t y) hp _ ?_ hf h0 hm
  intro g hg hn hb
  have hp0 : 0 ≤ p := by linarith
  have hL := (continuous_rpow_const hp0).comp_continuousOn (spatial hP t hg hn hb)
  have hR := spatial hP t ((continuous_rpow_const hp0).comp hg)
    (fun z => rpow_nonneg (hn z) p) (fun z => rpow_le_rpow (hn z) (hb z) hp0)
  have hmem : ∀ᵐ z ∂relativeUniform k a, z ∈ relativeBody k a :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k a).measurableSet) _
  obtain ⟨hr,hball⟩ := relativeBody_inball hk ha
  have hc := compact_relativeBody k a
  let C := fun u v : V k => exp (p * dist u v ^ 2 / (4 * (p-1) * t))
  have hC (v : V k) : Continuous (fun u => C u v) := by unfold C; fun_prop
  have hD (u : V k) : Continuous (C u) := by unfold C; fun_prop
  apply extend_le hk ha hL (continuousOn_const.mul (hC y).continuousOn) hx
  filter_upwards [hmem,hrep t ht] with u hu hU
  apply extend_le hk ha continuousOn_const (hR.mul (hD u).continuousOn) hy
  filter_upwards [hmem,hrep t ht] with v hv hV
  exact normal_power hc.isComplete (convex_relativeBody k a) hr hball hc.isBounded
    (show 0 < (t : ℝ) from ht) hp ⟨u,hu⟩ ⟨v,hv⟩ hU hV hg hn hb

end Harnack
end BirkhoffMix

-- Stationary reflection and the variance-two driver.
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory
namespace BirkhoffMix.Harnack
open Skorokhod Reflection
variable {k : ℕ} {a : ℝ} {P : HeatKernel k} {μ : Measure (Driver k)}
private def clockTime (t : ℝ≥0) (s : ℝ) := t * s.toNNReal

private def driving (t : ℝ≥0) (s : ℝ) (w : Driver k) : V k :=
  (V k).orthogonalProjectionOnto (w (clockTime t s))

private lemma regulated_solution {w : Driver k} {X : Path k} {L : ℝ≥0 → E k}
    (h : Regulates a w X L) (t : ℝ≥0) :
    ∃ D : ℝ → V k, IsNormalSolution (relativeBody k a) (X 0) (fun s => driving t s w) D 1 ∧
      X t = position (X 0) (fun s => driving t s w) D 1 := by
  let u := clockTime t
  have hu : Monotone u := fun _ _ he => mul_le_mul_of_nonneg_left (Real.toNNReal_mono he) bot_le
  have huc : Continuous u := by unfold u clockTime; fun_prop
  let Z := fun s => X (u s)
  let D := fun s => Z s - (X 0 + (driving t s w - driving t 0 w))
  have hc : Continuous Z := X.continuous.comp huc
  have hw : Continuous (fun s => driving t s w) :=
    (V k).orthogonalProjectionOnto.continuous.comp (w.continuous.comp huc)
  have he : position (X 0) (fun s => driving t s w) D = Z := by
    funext s
    simp [position,D]
  have hd (s r : ℝ) : (D r - D s).val = «Π» k (L (u r) - L (u s)) := by
    have e : D r - D s = Z r - Z s - (driving t r w - driving t s w) := by unfold D; abel
    rw [e, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_sub, h.inc]
    change _ - («Π» k (w (u r)) - «Π» k (w (u s))) = _
    rw [← map_sub («Π» k), add_sub_cancel_left]
  let B := fun s => ∑ i, L (u s) i
  have hb : Monotone B := fun _ _ he => Finset.sum_le_sum fun i _ => h.mono i (hu he)
  have hB (s r : ℝ) : B r - B s = ∑ i, (L (u r) i - L (u s) i) := by rw [Finset.sum_sub_distrib]
  refine ⟨D, ?_, ?_⟩
  · unfold IsNormalSolution
    rw [he]
    refine ⟨(hc.sub (continuous_const.add (hw.sub continuous_const))).continuousOn,
      ?_, by simp [D,Z,u,clockTime], fun s _ => h.inside _, ?_⟩
    · have hv : BoundedVariationOn B (Icc 0 1) :=
        (hb.monotoneOn _).boundedVariationOn (C := |B 0| + |B 1|) (by
          intro s hs
          rw [abs_le]
          constructor <;> linarith [hb hs.1,hb hs.2,le_abs_self (B 1),neg_le_abs (B 0),
            abs_nonneg (B 0),abs_nonneg (B 1)])
      apply ne_of_lt (lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hv))
      unfold eVariationOn
      apply iSup_mono
      intro p
      apply Finset.sum_le_sum
      intro i _
      let r := p.2.val (i+1)
      let s := p.2.val i
      have hsr : s ≤ r := p.2.property.1 (Nat.le_succ i)
      rw [edist_dist,edist_dist]
      apply ENNReal.ofReal_le_ofReal
      change dist (D r) (D s) ≤ dist (B r) (B s)
      rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hb hsr)), hB]
      change ‖(D r - D s).val‖ ≤ _
      rw [hd]
      apply ((V k).norm_starProjection_apply_le _).trans
      let v := L (u r) - L (u s)
      by_cases hz : v = 0
      · change ‖v‖ ≤ ∑ i, v i
        simp [hz]
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
      rw [← real_inner_self_eq_norm_mul_norm,PiLp.inner_apply,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hj : 0 ≤ v j := sub_nonneg.mpr (h.mono j (hu hsr))
      change v j * v j ≤ ‖v‖ * v j
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (PiLp.norm_apply_le v j)) hj
    · intro ε hε
      let η := ε / (B 1 - B 0 + 1)
      have hb0 := sub_nonneg.mpr (hb (show (0:ℝ) ≤ 1 by norm_num))
      have hη : 0 < η := by unfold η; positivity
      obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
          (s := Icc (0:ℝ) 1)) η hη
      refine ⟨δ,hδ,?_⟩
      intro p y n hp hi hy hm
      have hbudget : η * (B (p n) - B (p 0)) ≤ ε := by
        calc
          _ ≤ η * (B 1 - B 0 + 1) := mul_le_mul_of_nonneg_left
            (by linarith [hb (hi n).2,hb (hi 0).1]) hη.le
          _ = ε := div_mul_cancel₀ _ (by positivity)
      apply le_trans (neg_le_neg hbudget)
      change -(η * ((B ∘ p) n - (B ∘ p) 0)) ≤ _
      rw [← Finset.sum_range_sub (B ∘ p) n,Finset.mul_sum,← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      let s := p j
      let r := p (j+1)
      have hsr : s ≤ r := hp (Nat.le_succ j)
      let v := (y j - Z r).val
      have hproj : «Π» k v = v := Submodule.starProjection_eq_self_iff.mpr (y j - Z r).property
      change -(η * (B r - B s)) ≤ ⟪v,(D r - D s).val⟫
      rw [hd,← proj_symmetric,hproj,PiLp.inner_apply,hB,Finset.mul_sum,← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      change -(η * (L (u r) i - L (u s) i)) ≤ (L (u r) i - L (u s) i) * v i
      by_cases hz : L (u r) i = L (u s) i
      · simp [hz]
      obtain ⟨q,hq,hzero⟩ : ∃ q ∈ Ioc (u s) (u r), translate a (X q) i = 0 := by
        by_contra! bad
        exact hz (h.flat i _ _ (hu hsr) bad)
      obtain ⟨b,hb',heq⟩ := intermediate_value_Icc hsr huc.continuousOn ⟨hq.1.le,hq.2⟩
      have hdist : dist (Z r) (Z b) < η := hclose r (hi (j+1)) b
        ⟨(hi j).1.trans hb'.1,hb'.2.trans (hi (j+1)).2⟩ (by
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hb'.2)]
          exact (sub_le_sub_left hb'.1 _).trans_lt (hm j hjn))
      have hcell := (PiLp.norm_apply_le (Z r - Z b).val i).trans_lt
        (show ‖(Z r - Z b).val‖ < η by exact (dist_eq_norm _ _).symm.trans_lt hdist)
      have hlow : (X q).val i ≤ (y j).val i := by
        apply le_of_add_le_add_left (a := center k a i)
        exact hzero.le.trans ((mem_relativeBody _).mp (hy j hjn) i)
      change ‖(Z r).val i - (X (u b)).val i‖ < η at hcell
      rw [heq,Real.norm_eq_abs] at hcell
      rw [mul_comm _ (v i), ← neg_mul]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (h.mono i (hu hsr)))
      change -η ≤ (y j).val i - (Z r).val i
      linarith [(abs_lt.mp hcell).2]
  · rw [he]
    simp [Z,u,clockTime]

private lemma independent_vectors {ι A B Ω : Type*} [Fintype ι] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ι → Ω → A} {Y : ι → Ω → B}
    (mx : ∀ i, Measurable (X i)) (my : ∀ i, Measurable (Y i))
    (h : iIndepFun (fun i ω => (X i ω,Y i ω)) ρ) (hi : ∀ i, IndepFun (X i) (Y i) ρ) :
    IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) ρ := by
  have hx : iIndepFun X ρ := h.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hy : iIndepFun Y ρ := h.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hxy := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((mx i).prodMk (my i)).aemeasurable)).mp h
  have hpair (i : ι) := (hi i).map_prod_eq_prod_map_map (mx i).aemeasurable (my i).aemeasurable
  simp_rw [hpair] at hxy
  rw [indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_eval mx).aemeasurable
    (Measurable.of_eval my).aemeasurable,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mx i).aemeasurable)).mp hx,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (my i).aemeasurable)).mp hy]
  have he := measurePreserving_arrowProdEquivProdArrow A B ι
    (fun i => ρ.map (X i)) (fun i => ρ.map (Y i))
  have eq := he.map_eq
  rw [← hxy, Measure.map_map he.measurable (Measurable.of_eval fun i => (mx i).prodMk (my i))] at eq
  exact eq

private lemma driver_indep [IsProbabilityMeasure μ] (h : RawBM μ (fun t w => w t))
    (u : ℕ → ℝ≥0) (s r : ℝ≥0) (hs : ∀ j, u j ≤ s) (hr : s ≤ r) :
    IndepFun (fun w : Driver k => fun j => (V k).orthogonalProjectionOnto (w (u j)))
      (fun w => (V k).orthogonalProjectionOnto (w r) - (V k).orthogonalProjectionOnto (w s)) μ := by
  let X := fun (i : Cell k) (w : Driver k) (j : ℕ) => w (u j) i
  let Y := fun (i : Cell k) (w : Driver k) => w r i - w s i
  have mx (i) : Measurable (X i) := Measurable.of_eval fun j =>
    (show Continuous (fun w : Driver k => w (u j) i) by fun_prop).measurable
  have my (i) : Measurable (Y i) := by unfold Y; fun_prop
  have h1 : iIndepFun (fun i w => (X i w,Y i w)) μ :=
    h.indep.comp (fun _ f => ((fun j => f (u j)), f r - f s)) (by intro i; fun_prop)
  have h2 (i) : IndepFun (X i) (Y i) μ := by
    let τ : ℕ → Iic (s*2) := fun j => ⟨u j * 2, mul_le_mul_of_nonneg_right (hs j) (show (0:ℝ≥0) ≤ 2 from bot_le)⟩
    have e := ((h.standard i).toIsPreBrownianReal.indepFun_shift (s*2)).symm.comp
      (φ := fun f j => f (τ j)) (ψ := fun f => f (r*2 - s*2))
      (Measurable.of_eval fun j => measurable_pi_apply (τ j)) (show Measurable (fun f : ℝ≥0 → ℝ => f (r*2 - s*2)) from
        measurable_pi_apply (r*2 - s*2))
    have hsr := mul_le_mul_of_nonneg_right hr (show (0:ℝ≥0) ≤ 2 from bot_le)
    simpa [τ, X,Y,add_tsub_cancel_of_le hsr,Function.comp_def] using e
  let F := fun f : Cell k → ℝ => (V k).orthogonalProjectionOnto (WithLp.toLp 2 f)
  have mf : Measurable F := by unfold F; fun_prop
  have e := (independent_vectors mx my h1 h2).comp
    (φ := fun f j => F (fun i => f i j)) (ψ := F)
    (Measurable.of_eval fun j => mf.comp (Measurable.of_eval fun i =>
      (measurable_pi_apply j).comp (measurable_pi_apply i))) mf
  simp_rw [← map_sub]
  exact e

section Gaussian
open Complex (I)
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] {b : ℝ}

private lemma char_increment (hb : 0 < b) (v : G) :
    charFun (incrementLaw G b) v = Complex.exp (- (‖v‖:ℂ)^2 / (4*b)) := by
  let c := log ((π / b) ^ ((Module.finrank ℝ G : ℝ) / 2))
  have h (u : G) : charFun (incrementLaw G b) u =
      (Complex.exp (-(c:ℂ)) * (π / (b:ℂ)) ^ (Module.finrank ℝ G / 2 : ℂ)) *
      Complex.exp (- (‖u‖:ℂ)^2 / (4*b)) := by
    rw [charFun_apply,incrementLaw,integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun z : G => ENNReal.ofReal (weight b z)) by
        apply Measurable.ennreal_ofReal; unfold weight; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have he (z : G) :
        (ENNReal.ofReal (weight b z)).toReal • Complex.exp (↑⟪z,u⟫ * I) =
        Complex.exp (-(c:ℂ)) * Complex.exp (-(b:ℂ) * ‖z‖ ^ 2 + I * ⟪u,z⟫) := by
      rw [ENNReal.toReal_ofReal (show 0 ≤ weight b z from (exp_pos _).le),
        Complex.real_smul,weight,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,
        real_inner_comm z u]
      congr 1
      change (↑(-b * ‖z‖ ^ 2 - c) : ℂ) + _ = _
      push_cast
      ring
    simp_rw [he]
    rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (show 0 < (b:ℂ).re from hb), Complex.I_sq,neg_one_mul, mul_assoc]
  have hz := h 0
  have hm : (∫ z : G, weight b z) = 1 := by
    simp only [weight, exp_sub]
    rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, exp_log (by positivity),
      div_self (by positivity)]
  have hw (z : G) : 0 ≤ weight b z := (exp_pos _).le
  have hone : charFun (incrementLaw G b) 0 = 1 := by
    rw [charFun_apply,incrementLaw,integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun z : G => ENNReal.ofReal (weight b z)) by
        apply Measurable.ennreal_ofReal; unfold weight; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [inner_zero_right,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
      ENNReal.toReal_ofReal (hw _),
      Complex.real_smul,mul_one,integral_complex_ofReal,hm,Complex.ofReal_one]
  simp only [hone,norm_zero,Complex.ofReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,neg_zero,zero_div,Complex.exp_zero,mul_one] at hz
  rw [h,← hz,one_mul]

end Gaussian

private lemma increment_prob {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (incrementLaw G b) := by
  have h := char_increment hb (0 : G)
  simp [charFun_zero,measureReal_def] at h
  constructor
  rw [← ENNReal.ofReal_toReal (show incrementLaw G b univ ≠ ⊤ by
    intro he; simp [he] at h), h, ENNReal.ofReal_one]

private lemma projected_law [IsProbabilityMeasure μ] (h : RawBM μ (fun t w => w t))
    {s r : ℝ≥0} (hs : s ≤ r) {b : ℝ} (hb : 0 < b) (he : (r:ℝ) - s = 1/(4*b)) :
    HasLaw (fun w : Driver k => (V k).orthogonalProjectionOnto (w r) -
      (V k).orthogonalProjectionOnto (w s)) (incrementLaw (V k) b) μ := by
  let F := fun w : Driver k => (V k).orthogonalProjectionOnto (w r) -
    (V k).orthogonalProjectionOnto (w s)
  have mf : Measurable F := by unfold F; fun_prop
  have := increment_prob (G := V k) hb
  refine ⟨mf.aemeasurable, Measure.ext_of_charFun (funext fun v => ?_)⟩
  let X := fun (t : ℝ≥0) (w : Driver k) => ⟪v.val,w t⟫
  have hg : IsGaussianProcess X μ := h.linear_isGaussianProcess v.val
  have hmem (u) := (hg.hasGaussianLaw_eval u).memLp_two
  have hcov (u z) : cov[X u,X z; μ] = 2 * ((min u z : ℝ≥0) : ℝ) * ‖v‖^2 := by
    rw [← Submodule.norm_coe,← real_inner_self_eq_norm_sq]
    exact h.linear_covariance _ _ _ _
  have hm (u) : ∫ w, X u w ∂μ = 0 := h.linear_integral _ _
  have hv : Var[fun w => X r w - X s w; μ] = 2 * (1/(4*b)) * ‖v‖^2 := by
    rw [variance_fun_sub (hmem r) (hmem s),← covariance_self (hmem r).aemeasurable,
      ← covariance_self (hmem s).aemeasurable,hcov,hcov,hcov,min_self,min_self,min_eq_right hs,← he]
    ring
  have hchar := (hg.hasGaussianLaw_fun_sub (s := r) (t := s)).charFun_map_eq 1
  have ha : charFun (μ.map F) v = charFun (μ.map (fun w => X r w - X s w)) 1 := by
    rw [charFun_apply,charFun_apply,integral_map mf.aemeasurable (by fun_prop),
      integral_map (show AEMeasurable (fun w => X r w - X s w) μ from
        (hmem r).aemeasurable.sub (hmem s).aemeasurable) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with w
    have heq : ⟪F w,v⟫ = X r w - X s w := by
      change ⟪«Π» k (w r) - «Π» k (w s),v.val⟫ = _
      rw [inner_sub_left,proj_symmetric,proj_symmetric,
        show «Π» k v.val = v.val from Submodule.starProjection_eq_self_iff.mpr v.property,
        real_inner_comm v.val (w r),real_inner_comm v.val (w s)]
    simp [heq]
  rw [ha,hchar,char_increment hb]
  simp only [show ∀ x : ℝ, ⟪(1:ℝ),x⟫ = x from fun x => by simp]
  rw [hv,integral_sub (hg.hasGaussianLaw_eval r).integrable
    (hg.hasGaussianLaw_eval s).integrable,hm,hm]
  congr 1
  push_cast
  ring

private lemma dyadic_driver [IsProbabilityMeasure μ] (h : RawBM μ (fun t w => w t))
    {t : ℝ≥0} (ht : 0 < t) : DyadicDriver μ (driving t) t := by
  have ht' : 0 < (t:ℝ) := ht
  have hu (m : ℕ) : Monotone (fun j => clockTime t (dyadicTime m j)) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (Real.toNNReal_mono
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity))) bot_le
  refine ⟨fun s => ?_,ae_of_all _ fun w => ?_,?_,?_⟩
  · exact (V k).orthogonalProjectionOnto.continuous.measurable.comp
      (continuous_eval_const _).measurable
  · apply Continuous.continuousOn
    unfold driving clockTime
    fun_prop
  · intro m j _
    apply projected_law h (hu m (Nat.le_succ j)) (by positivity)
    have he (l : ℕ) : (clockTime t (dyadicTime m l) : ℝ) = t * ((l:ℝ) / 2^m) := by
      rw [clockTime,NNReal.coe_mul,dyadicTime,Real.coe_toNNReal _ (by positivity)]
    rw [he,he]
    push_cast
    field_simp
    ring
  · intro m j _
    exact driver_indep h (fun i => clockTime t (dyadicTime m (min i j))) _ _
      (fun i => hu m (min_le_right i j)) (hu m (Nat.le_succ j))

/-- Disintegrated normal reflection provides the unit-time endpoint law.
The Brownian scaling is fixed by the variance-two convention of RawBM. -/
theorem normalRepresentation [IsProbabilityMeasure μ] (hP : NeumannSpec k a P)
    (h : RawBM μ (fun t w => w t)) (hs : StationaryNormalLaw a P μ) :
    HasNormalRepresentation (Driver k) a P := by
  intro t ht
  have := hP.markov t
  filter_upwards [hs] with x hx
  obtain ⟨Y,mY,hy,hmark⟩ := hx
  have hm : Measurable (fun w => Y w t) := (continuous_eval_const t).measurable.comp mY
  refine ⟨μ,driving t,fun w => Y w t,inferInstance,dyadic_driver h ht,⟨hm.aemeasurable,?_⟩,?_⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    have he := hmark 0 t 0 Fin.elim0 (fun i => Fin.elim0 i) 1 f
    simp at he
    refine he.trans ?_
    calc
      _ = ∫ _ : Driver k, action P t f x ∂μ := integral_congr_ae
        (hy.mono fun w hw => by rw [hw.1])
      _ = _ := by simp [action]
  · filter_upwards [hy] with w hw
    obtain ⟨hi,L,hL⟩ := hw
    rw [← hi]
    exact regulated_solution hL t

/-- X6 using the stationary representation from X2 and the raw noise law. -/
theorem of_stationaryNormalLaw [IsProbabilityMeasure μ] (hk : 0 < k) (ha : 0 < a)
    (hP : NeumannSpec k a P) (h : RawBM μ (fun t w => w t))
    (hs : StationaryNormalLaw a P μ) : DimensionFreeHarnack a P :=
  dimensionFreeHarnack hk ha hP (normalRepresentation hP h hs)

end BirkhoffMix.Harnack
