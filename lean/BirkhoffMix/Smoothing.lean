module
public import BirkhoffMix.HeatAPI
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace Smoothing
variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma bounded_int (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x => by
    simpa using hb x)

private lemma exp_int (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable (fun x => exp (f x)) μ :=
  bounded_int μ hf.exp (M := exp M) fun x => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hb x))

omit [IsProbabilityMeasure ν] in
/-- Linearized log-Harnack inequality for bounded tests. -/
theorem log_test {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p : ℝ, 1 < p → ∀ g : α → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      (∃ M, ∀ z, g z ≤ M) → |∫ z, g z ∂μ| ^ p ≤
        (∫ z, g z ^ p ∂ν) * exp (p * C / (p-1)))
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    (∫ z, f z ∂μ) + 1 ≤ (∫ z, exp (f z) ∂ν) + C := by
  let A := ∫ z, f z ∂μ
  let B := ∫ z, exp (f z) ∂ν
  have step (p : ℝ) (hp : 1 < p) : A + 1 ≤ B + p * C / (p-1) := by
    have hp0 : 0 < p := by linarith
    let g := fun z => exp (f z / p)
    have hg : Measurable g := (hf.div_const p).exp
    have gb (z) : g z ≤ exp (M / p) :=
      exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self _).trans (hb z)) hp0.le)
    have H := h p hp g hg (fun _ => (exp_pos _).le) ⟨_, gb⟩
    have eq (z) : g z ^ p = exp (f z) := by
      unfold g; rw [← exp_mul, div_mul_cancel₀ _ hp0.ne']
    simp_rw [eq] at H
    have J : exp (A / p) ≤ ∫ z, g z ∂μ := by
      have hi := ((bounded_int μ hf hb).div_const p).sub (integrable_const (A / p) (μ := μ))
      have gi := bounded_int μ hg (M := exp (M / p)) fun z => by
        rw [abs_of_pos (show 0 < g z from exp_pos _)]
        exact gb z
      have I := integral_mono (μ := μ) ((hi.add (integrable_const 1)).mul_const (exp (A/p)))
        gi (fun z => show (f z / p - A / p + 1) * exp (A / p) ≤ g z from
          (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq (by
            rw [← exp_add, sub_add_cancel]))
      simp only [Pi.add_apply, Pi.sub_apply] at I
      change Integrable (fun z => f z / p - A / p) μ at hi
      rw [integral_mul_const, integral_add hi (integrable_const _),
        integral_sub ((bounded_int μ hf hb).div_const p) (integrable_const _),
        integral_div] at I
      simpa [A] using I
    have L := (Real.rpow_le_rpow (exp_pos _).le (J.trans (le_abs_self _)) hp0.le).trans H
    rw [← exp_mul, div_mul_cancel₀ _ hp0.ne'] at L
    have U : A - p*C/(p-1) + 1 ≤ B :=
      (add_one_le_exp _).trans (by rw [exp_sub]; exact (div_le_iff₀ (exp_pos _)).mpr L)
    linarith
  change A + 1 ≤ B + C
  by_contra! hlt
  let d := A + 1 - (B + C)
  have hd : 0 < d := sub_pos.mpr hlt
  have H := step (2 + C/d) (by have := div_nonneg hC hd.le; linarith)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by have := div_nonneg hC hd.le; linarith)] at H
  have : A + 1 - B = d + C := by unfold d; ring
  rw [this] at H
  nlinarith [div_mul_cancel₀ C hd.ne']

/-- The upper-bound direction of the KL variational formula. -/
theorem kl_of_tests {C : ℝ}
    (h : ∀ f : α → ℝ, Measurable f → ∀ M : ℝ, (∀ x, |f x| ≤ M) →
      (∫ z, f z ∂μ) + 1 ≤ (∫ z, exp (f z) ∂ν) + C) :
    klDiv μ ν ≤ ENNReal.ofReal C := by
  have ac : μ ≪ ν := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    by_contra hn
    have hp : 0 < μ.real s := ENNReal.toReal_pos hn (measure_ne_top _ _)
    let b := (C + 1) / μ.real s
    let f := s.indicator (fun _ => b)
    have H := h f (measurable_const.indicator hs) |b| fun x => by
      by_cases hx : x ∈ s <;> simp [f, hx]
    have he : (fun x => exp (f x)) =ᵐ[ν] fun _ => (1 : ℝ) := by
      filter_upwards [show ∀ᵐ x ∂ν, x ∉ s by simpa [ae_iff] using hz] with x hx
      simp [f, hx]
    unfold f at H he
    rw [integral_congr_ae he, integral_indicator_const _ hs, smul_eq_mul,
      show μ.real s * b = C + 1 from mul_div_cancel₀ _ hp.ne'] at H
    simp at H
    linarith
  rw [klDiv_eq_lintegral_klFun_of_ac ac]
  let r := fun x => (μ.rnDeriv ν x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  let f := fun (n : ℕ) x => if r x = 0 then -(n : ℝ) else
    if |log (r x)| ≤ n then log (r x) else 0
  have hf (n) : Measurable (f n) :=
    Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
      (Measurable.ite (measurableSet_le (show Measurable (fun x => |log (r x)|) from by simpa only [Real.norm_eq_abs] using hr.log.norm) measurable_const) hr.log measurable_const)
  have hb (n) (x) : |f n x| ≤ n := by
    unfold f
    split_ifs <;> first | assumption | simp
  let g := fun n x => r x * f n x + 1 - exp (f n x)
  have hg (n) : Measurable (g n) :=
    ((hr.mul (hf n)).add measurable_const).sub (hf n).exp
  have hn (n) (x) : 0 ≤ g n x := by
    by_cases hx : r x = 0
    · simp [g, f, hx, sub_nonneg, exp_le_one_iff]
    by_cases hl : |log (r x)| ≤ n
    · have hp : 0 < r x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      simpa [g, f, hx, hl, exp_log hp, klFun_apply] using klFun_nonneg hp.le
    simp [g, f, hx, hl]
  have ht (x) : Tendsto (fun n => g n x) atTop (𝓝 (klFun (r x))) := by
    by_cases hx : r x = 0
    · have he : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa [g, f, hx, klFun_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub he
    have hp : 0 < r x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |log (r x)|)]
      with n hn
    simp [g, f, hx, hn, exp_log hp, klFun_apply]
  let G := fun n x => ENNReal.ofReal (g n x)
  refine le_trans (b := ∫⁻ x, liminf (fun n => G n x) atTop ∂ν)
    (lintegral_mono fun x => le_of_eq (ENNReal.tendsto_ofReal (ht x)).liminf_eq.symm) ?_
  refine (lintegral_liminf_le (μ := ν) (f := G) fun n => (hg n).ennreal_ofReal).trans ?_
  refine liminf_le_of_frequently_le (Eventually.frequently ?_)
  filter_upwards with n
  have hi := (integrable_rnDeriv_smul_iff ac).mpr (bounded_int μ (hf n) (hb n))
  have hj := exp_int ν (hf n) (hb n)
  have hi' : Integrable (fun x => r x * f n x) ν := hi
  have eq : (∫ x, r x * f n x ∂ν) = ∫ x, f n x ∂μ := integral_rnDeriv_smul ac
  unfold G
  rw [← ofReal_integral_eq_lintegral_ofReal (f := g n) ((hi'.add (integrable_const 1)).sub hj)
    (Eventually.of_forall (hn n))]
  apply ENNReal.ofReal_le_ofReal
  unfold g
  have hk : Integrable (fun x => r x * f n x + 1) ν := hi'.add (integrable_const 1)
  rw [integral_sub hk hj, integral_add hi' (integrable_const _), eq]
  simpa [sub_le_iff_le_add, add_comm] using h (f n) (hf n) n (hb n)

private lemma marginal {β : Type*} [MeasurableSpace β] (ρ : Measure β)
    [IsProbabilityMeasure ρ] (q : β → α) (hq : Measurable q) (he : ρ.map q = μ)
    (K : Kernel α α) [IsMarkovKernel K] {f : α → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ z, |f z| ≤ M) :
    Integrable (fun w => ∫ z, f z ∂K (q w)) ρ ∧
    (∫ z, f z ∂K ∘ₘ μ) = ∫ w, ∫ z, f z ∂K (q w) ∂ρ := by
  have hm : Measurable (fun x => ∫ z, f z ∂K x) :=
    hf.stronglyMeasurable.integral_kernel.measurable
  constructor
  · apply bounded_int ρ (hm.comp hq) (M := M)
    intro w
    simpa using norm_integral_le_of_norm_le_const (μ := K (q w)) (f := f)
      (C := M) (Eventually.of_forall fun z => by simpa using hb z)
  · rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
        hf.aestronglyMeasurable, Measure.integral_compProd (f := fun w : α × α => f w.2)
          (bounded_int _ (hf.comp measurable_snd) (M := M) fun w => hb w.2)]
    exact (congrArg (fun m => ∫ x, ∫ z, f z ∂K x ∂m) he.symm).trans
      (integral_map hq.aemeasurable hm.aestronglyMeasurable)

end Smoothing

variable {k : ℕ} {a : ℝ} {P : HeatKernel k} {ν γ : Measure (V k)}

/-- Squared transport cost in the centered Euclidean space. -/
def costSq (ν γ : Measure (V k)) : ℝ≥0∞ :=
  ⨅ ρ : Measure (V k × V k), ⨅ (_ : IsProbabilityMeasure ρ),
    ⨅ (_ : ρ.fst = ν), ⨅ (_ : ρ.snd = γ),
      ∫⁻ w, ENNReal.ofReal (dist w.1 w.2 ^ 2) ∂ρ

namespace Smoothing
/-- X6's statement, kept structural to avoid importing its construction. -/
def PowerBound (a : ℝ) (P : HeatKernel k) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ p : ℝ, 1 < p → ∀ x ∈ relativeBody k a, ∀ y ∈ relativeBody k a,
    ∀ f : V k → ℝ, Measurable f → (∀ z, 0 ≤ f z) → (∃ M, ∀ z, f z ≤ M) →
    |∫ z, f z ∂P t x| ^ p ≤ (∫ z, f z ^ p ∂P t y) *
      exp (p * dist x y ^ 2 / (4 * (p-1) * t))

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]

theorem coupling_bound (hP : NeumannSpec k a P) (hX : PowerBound a P)
    (hn : ∀ᵐ x ∂ν, x ∈ relativeBody k a) (hg : ∀ᵐ x ∂γ, x ∈ relativeBody k a)
    {t : ℝ≥0} (ht : 0 < t) (ρ : Measure (V k × V k)) [IsProbabilityMeasure ρ]
    (h₁ : ρ.fst = ν) (h₂ : ρ.snd = γ) :
    klDiv (P t ∘ₘ ν) (P t ∘ₘ γ) ≤
      (∫⁻ w, ENNReal.ofReal (dist w.1 w.2 ^ 2) ∂ρ) / ENNReal.ofReal (4*t) := by
  let _ := hP.markov t
  have ht' : 0 < (t : ℝ) := ht
  have hρ : ∀ᵐ w ∂ρ, w.1 ∈ relativeBody k a ∧ w.2 ∈ relativeBody k a :=
    (ae_of_ae_map measurable_fst.aemeasurable (h₁.symm ▸ hn : ∀ᵐ x ∂ρ.fst, x ∈ relativeBody k a)).and
    (ae_of_ae_map measurable_snd.aemeasurable (h₂.symm ▸ hg : ∀ᵐ x ∂ρ.snd, x ∈ relativeBody k a))
  let D := fun w : V k × V k => dist w.1 w.2 ^ 2
  have hd : Continuous D := (continuous_fst.dist continuous_snd).pow 2
  obtain ⟨R,hR⟩ := ((compact_relativeBody k a).prod (compact_relativeBody k a)).exists_bound_of_continuousOn hd.continuousOn
  have hi : Integrable D ρ := .of_bound hd.aestronglyMeasurable R
    (hρ.mono fun w hw => hR w hw)
  change _ ≤ (∫⁻ w, ENNReal.ofReal (D w) ∂ρ) / _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun w => sq_nonneg _),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply kl_of_tests
  intro f hf M hb
  obtain ⟨i₁,e₁⟩ := marginal ρ _ measurable_fst h₁ (P t) hf hb
  obtain ⟨i₂,e₂⟩ := marginal ρ _ measurable_snd h₂ (P t) hf.exp (M := exp M) fun z => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hb z))
  rw [e₁, e₂, ← integral_div]
  have H : (∫ w, (∫ z, f z ∂P t w.1) + 1 ∂ρ) ≤
      ∫ w, (∫ z, exp (f z) ∂P t w.2) + D w / (4*t) ∂ρ := by
    refine integral_mono_ae (i₁.add (integrable_const 1)) (i₂.add (hi.div_const _)) ?_
    filter_upwards [hρ] with w hw
    apply log_test (C := D w / (4*t)) (by unfold D; positivity) _ hf hb
    intro p hp g mg ng bg
    have E : p * (D w / (4*t)) / (p-1) = p * dist w.1 w.2 ^ 2 / (4*(p-1)*t) := by
      unfold D
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [E]
    exact hX t ht p hp _ hw.1 _ hw.2 g mg ng bg
  rw [integral_add i₁ (integrable_const _), integral_add i₂ (hi.div_const _)] at H
  simpa [D] using H

end Smoothing

/-- Cost-entropy regularization for any two initial laws on the closed body.
The generator is Δ, with variance rate 2 and no time rescaling. -/
theorem smoothing [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    (hP : NeumannSpec k a P) (hX : Smoothing.PowerBound a P)
    (hn : ∀ᵐ x ∂ν, x ∈ relativeBody k a) (hg : ∀ᵐ x ∂γ, x ∈ relativeBody k a)
    {t : ℝ≥0} (ht : 0 < t) :
    klDiv (P t ∘ₘ ν) (P t ∘ₘ γ) ≤ costSq ν γ / ENNReal.ofReal (4 * t) := by
  have ht' : 0 < (t : ℝ) := ht
  have hd : 0 < 4 * (t : ℝ) := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hd).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  refine le_iInf fun ρ => le_iInf fun hρ => le_iInf fun h₁ => le_iInf fun h₂ => ?_
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hd).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp (Smoothing.coupling_bound hP hX hn hg ht ρ h₁ h₂)

end BirkhoffMix
