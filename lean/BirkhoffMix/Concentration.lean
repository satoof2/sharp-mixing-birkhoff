module
public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.LogSobolev.Gaussian

public section

namespace BirkhoffMix

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Sharp two-sided concentration on the product of finitely many standard normal laws.
The Lipschitz constant uses the Euclidean metric on the coordinates. -/
def GaussianLipschitzTail : Prop :=
  ∀ (n : ℕ) (K : ℝ≥0) (f : (Fin n → ℝ) → ℝ),
    LipschitzWith K (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp) →
    ∀ ε : ℝ, 0 ≤ ε →
      let γ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
      γ.real {x | ε ≤ |f x - ∫ y, f y ∂γ|} ≤
        2 * Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2))

/-- Gross's Gaussian concentration bound for a finite product of standard normals. -/
theorem gaussianLipschitzTail : GaussianLipschitzTail := by
  intro n K f hf ε hε
  exact measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith hf hε

/-- Apply Gaussian concentration on an arbitrary probability space carrying the independent
standard normal coordinates. -/
theorem gaussianLipschitzTail_of_independent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {G : Fin n → Ω → ℝ}
    (hind : iIndepFun G μ)
    (hG : ∀ i, AEMeasurable (G i) μ) (hlaw : ∀ i, μ.map (G i) = gaussianReal 0 1)
    {K : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf : LipschitzWith K (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |f (fun i ↦ G i ω) - ∫ x, f (fun i ↦ G i x) ∂μ|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  let g (ω : Ω) (i : Fin n) := G i ω
  have hg : AEMeasurable g μ := AEMeasurable.of_eval hG
  have hmap : μ.map g = Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
    simpa only [hlaw] using hind.map_fun_eq_pi_map hG
  have hfm : Measurable f := (hf.continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have htail {m : ℝ} : MeasurableSet {x | ε ≤ |f x - m|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hfm.sub_const m))
  have h := gaussianLipschitzTail n K f hf ε hε
  dsimp at h
  rw [← hmap, map_measureReal_apply_of_aemeasurable hg htail,
    integral_map hg hfm.aestronglyMeasurable] at h
  exact h

section Bounded

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem centeredSum_subgaussian {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc (a i) (b i)) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ))
      (∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2) μ := by
  have hcenter := hind.comp₀ (fun i x ↦ x - ∫ ω, X i ω ∂μ) hX
    (fun _ ↦ (measurable_id.sub_const _).aemeasurable)
  exact HasSubgaussianMGF.sum_of_iIndepFun hcenter
    (fun i hi ↦ hasSubgaussianMGF_of_mem_Icc (hX i) (hb i hi))

private theorem subgaussian_strict_upper {X : Ω → ℝ} {c : ℝ≥0} {C z : ℝ}
    (hX : HasSubgaussianMGF X c μ) (hc : (c : ℝ) ≤ C / 4) (hC : 0 < C) (hz : 0 ≤ z) :
    μ.real {ω | z < X ω} ≤ Real.exp (-2 * z ^ 2 / C) := by
  by_cases hzero : c = 0
  · subst c
    have hnull : μ {ω | z < X ω} = 0 := by
      have h : ∀ᵐ ω ∂μ, ¬ z < X ω := by
        filter_upwards [hX.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
        simpa [show X ω = 0 from hω] using hz
      simpa only [not_not] using (ae_iff.mp h)
    simp [Measure.real, hnull, Real.exp_nonneg]
  have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hzero)
  calc
    μ.real {ω | z < X ω} ≤ μ.real {ω | z ≤ X ω} :=
      measureReal_mono fun _ h ↦ show z ≤ X _ from le_of_lt (mem_ofPred_eq.mp h)
    _ ≤ Real.exp (-z ^ 2 / (2 * (c : ℝ))) := hX.measure_ge_le hz
    _ ≤ Real.exp (-2 * z ^ 2 / C) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff₀ (by positivity : 0 < 2 * (c : ℝ)) hC]
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg z)]

private theorem varianceProxy_le {s : Finset ι} {a b : ι → ℝ} {C : ℝ}
    (hwidth : ∑ i ∈ s, (b i - a i) ^ 2 ≤ C) :
    (↑(∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ C / 4 := by
  calc
    _ = ∑ i ∈ s, (b i - a i) ^ 2 / 4 := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs, div_pow, sq_abs]
      norm_num
    _ = (∑ i ∈ s, (b i - a i) ^ 2) / 4 := (Finset.sum_div _ _ _).symm
    _ ≤ C / 4 := div_le_div_of_nonneg_right hwidth (by norm_num)

/-- One-sided Hoeffding bound with a positive upper bound for the sum of squared
interval widths. The strict tail includes the case of zero total width. -/
theorem independentBoundedTailUpper {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc (a i) (b i))
    {C z : ℝ} (hwidth : ∑ i ∈ s, (b i - a i) ^ 2 ≤ C) (hC : 0 < C) (hz : 0 ≤ z) :
    μ.real {ω | z < ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)} ≤
      Real.exp (-2 * z ^ 2 / C) :=
  subgaussian_strict_upper (centeredSum_subgaussian hind hX hb) (varianceProxy_le hwidth) hC hz

/-- Two-sided Hoeffding bound for independent, interval-bounded variables, centered
coordinate by coordinate. -/
theorem independentBoundedTail {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Icc (a i) (b i))
    {C z : ℝ} (hwidth : ∑ i ∈ s, (b i - a i) ^ 2 ≤ C) (hC : 0 < C) (hz : 0 ≤ z) :
    μ.real {ω | z < |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-2 * z ^ 2 / C) := by
  let Y : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)
  have hsub : HasSubgaussianMGF Y _ μ := centeredSum_subgaussian hind hX hb
  have hc := varianceProxy_le hwidth
  have hsubset : {ω | z < |Y ω|} ⊆ {ω | z < Y ω} ∪ {ω | z < (-Y) ω} := by
    intro ω hω
    simpa only [mem_ofPred_eq, mem_union, Pi.neg_apply, lt_abs, neg_lt] using hω
  calc
    μ.real {ω | z < |Y ω|} ≤ μ.real {ω | z < Y ω} + μ.real {ω | z < (-Y) ω} :=
      (measureReal_mono hsubset).trans (measureReal_union_le _ _)
    _ ≤ _ + _ := add_le_add (subgaussian_strict_upper hsub hc hC hz)
      (subgaussian_strict_upper hsub.neg hc hC hz)
    _ = _ := (two_mul _).symm

end Bounded

section Bernoulli

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hoeffding for a deterministic weighted sum of independent, centered Bernoulli
indicators. Signed weights contribute their squares to the width bound. -/
theorem weightedBernoulliTail {s : Finset ι} {E : ι → Set Ω} (hind : iIndepSet E μ)
    (hE : ∀ i, MeasurableSet (E i)) (w : ι → ℝ)
    {C z : ℝ} (hw : ∑ i ∈ s, w i ^ 2 ≤ C) (hC : 0 < C) (hz : 0 ≤ z) :
    μ.real {ω | z < |∑ i ∈ s, w i * ((E i).indicator (fun _ ↦ (1 : ℝ)) ω - μ.real (E i))|} ≤
      2 * Real.exp (-2 * z ^ 2 / C) := by
  let B (i : ι) : Ω → ℝ := (E i).indicator (fun _ ↦ 1)
  let X (i : ι) (ω : Ω) : ℝ := w i * B i ω
  have hm (i : ι) : Measurable (B i) := measurable_const.indicator (hE i)
  have hindB : iIndepFun B μ := hind.iIndepFun_indicator
  have hindX : iIndepFun X μ :=
    hindB.comp (fun i (x : ℝ) ↦ w i * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hwidth : ∑ i ∈ s, (max 0 (w i) - min 0 (w i)) ^ 2 ≤ C := by
    convert hw using 1
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 (w i) with hi | hi
    · simp [max_eq_right hi, min_eq_left hi]
    · simp [max_eq_left hi, min_eq_right hi]
  have hbound (i : ι) (ω : Ω) : X i ω ∈ Icc (min 0 (w i)) (max 0 (w i)) := by
    classical
    by_cases h : ω ∈ E i <;> simp [X, B, h]
  have hmean (i : ι) : ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (E i) := by
    exact integral_indicator_one (hE i)
  have h := independentBoundedTail hindX
    (fun i ↦ (measurable_const.mul (hm i)).aemeasurable)
    (fun i _ ↦ ae_of_all _ (hbound i)) hwidth hC hz
  simpa only [X, B, integral_const_mul, hmean, mul_sub] using h

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]

/-- Conditional Hoeffding in intersection form. The parameter with law ν is independent
of the Bernoulli sample with law μ. The inequality holds on every measurable event D
of the parameter, by applying the fixed-weight bound under each section of the product. -/
theorem conditionalWeightedBernoulliTail {s : Finset ι} {E : ι → Set Ω}
    (hind : iIndepSet E μ) (hE : ∀ i, MeasurableSet (E i))
    (w : ι → A → ℝ) (hm : ∀ i, Measurable (w i))
    {C z : ℝ} (hw : ∀ᵐ a ∂ν, ∑ i ∈ s, w i a ^ 2 ≤ C) (hC : 0 < C) (hz : 0 ≤ z)
    {D : Set A} (hD : MeasurableSet D) :
    (ν.prod μ).real
      {p | p.1 ∈ D ∧
        z < |∑ i ∈ s, w i p.1 * ((E i).indicator (fun _ ↦ (1 : ℝ)) p.2 - μ.real (E i))|} ≤
      ν.real D * (2 * Real.exp (-2 * z ^ 2 / C)) := by
  let B (p : A × Ω) : ℝ :=
    ∑ i ∈ s, w i p.1 * ((E i).indicator (fun _ ↦ (1 : ℝ)) p.2 - μ.real (E i))
  let F : Set (A × Ω) := {p | p.1 ∈ D ∧ z < |B p|}
  let q : ℝ := 2 * Real.exp (-2 * z ^ 2 / C)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hB : Measurable B :=
    Finset.measurable_sum _ fun i _ ↦ ((hm i).comp measurable_fst).mul
      (((measurable_const.indicator (hE i)).comp measurable_snd).sub_const _)
  have hF : MeasurableSet F := (hD.preimage measurable_fst).inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hB))
  have hprod : (ν.prod μ) F ≤ ENNReal.ofReal q * ν D := by
    rw [Measure.prod_apply hF, ← lintegral_indicator_const hD]
    apply lintegral_mono_ae
    filter_upwards [hw] with a ha
    by_cases haD : a ∈ D
    · rw [indicator_of_mem haD]
      have h := ENNReal.ofReal_le_ofReal (weightedBernoulliTail hind hE (fun i ↦ w i a) ha hC hz)
      rw [ofReal_measureReal] at h
      simpa only [F, B, preimage_ofPred_eq, haD, true_and, q] using h
    · simp [F, haD]
  calc
    (ν.prod μ).real F ≤ (ENNReal.ofReal q * ν D).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hprod
    _ = ν.real D * q := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq, mul_comm]; rfl

/-- The intersection bound on the original probability space, using the product law
of the independent parameter and sample. -/
theorem conditionalWeightedBernoulliTail_of_independent
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {param : Ξ → A} {sample : Ξ → Ω}
    (hparam : AEMeasurable param P) (hsample : AEMeasurable sample P)
    (hind : IndepFun param sample P) {s : Finset ι} {E : ι → Set Ω}
    (hindE : iIndepSet E (P.map sample)) (hE : ∀ i, MeasurableSet (E i))
    (w : ι → A → ℝ) (hm : ∀ i, Measurable (w i))
    {C z : ℝ} (hw : ∀ᵐ a ∂P.map param, ∑ i ∈ s, w i a ^ 2 ≤ C)
    (hC : 0 < C) (hz : 0 ≤ z) {D : Set A} (hD : MeasurableSet D) :
    P.real {ω | param ω ∈ D ∧ z < |∑ i ∈ s, w i (param ω) *
      ((E i).indicator (fun _ ↦ (1 : ℝ)) (sample ω) - (P.map sample).real (E i))|} ≤
      P.real (param ⁻¹' D) * (2 * Real.exp (-2 * z ^ 2 / C)) := by
  let B (p : A × Ω) : ℝ := ∑ i ∈ s, w i p.1 *
    ((E i).indicator (fun _ ↦ (1 : ℝ)) p.2 - (P.map sample).real (E i))
  let F : Set (A × Ω) := {p | p.1 ∈ D ∧ z < |B p|}
  have hB : Measurable B :=
    Finset.measurable_sum _ fun i _ ↦ ((hm i).comp measurable_fst).mul
      (((measurable_const.indicator (hE i)).comp measurable_snd).sub_const _)
  have hF : MeasurableSet F := (hD.preimage measurable_fst).inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hB))
  have h := conditionalWeightedBernoulliTail hindE hE w hm hw hC hz hD
  change ((P.map param).prod (P.map sample)).real F ≤ _ at h
  rw [← hind.map_prod_eq_prod_map_map hparam hsample,
    map_measureReal_apply_of_aemeasurable (hparam.prodMk hsample) hF,
    map_measureReal_apply_of_aemeasurable hparam hD] at h
  exact h

end Bernoulli

end BirkhoffMix
