module
public import BirkhoffMix.Distance
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.RadonNikodym

public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma klFun_bound {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    x * u + 1 - exp u ≤ klFun x := by
  unfold klFun
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [exp_pos u |>.le]
  have g := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u - log x)) hx
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at g
  linarith

variable {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Entropy controls the mean of any normalized exponential test. -/
private lemma kl_test (h : klDiv μ ν ≠ ∞) {f : α → ℝ} (hi : Integrable f μ)
    (he : Integrable (fun x => exp (f x)) ν) (hb : ∫ x, exp (f x) ∂ν ≤ 1) :
    ∫ x, f x ∂μ ≤ (klDiv μ ν).toReal := by
  obtain ⟨hac,hint⟩ := klDiv_ne_top_iff.mp h
  have hi' := (integrable_toReal_rnDeriv_mul_iff hac).mpr hi
  have hg := (integrable_klFun_rnDeriv_iff hac).mpr hint
  have hle := integral_mono ((hi'.add (integrable_const (1 : ℝ))).sub he) hg
    (fun x => klFun_bound ENNReal.toReal_nonneg (f x))
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (hi'.add (integrable_const (1 : ℝ))) he] at hle
  simp only [Pi.add_apply] at hle
  rw [integral_add hi' (integrable_const _),
    integral_toReal_rnDeriv_mul hac, integral_const, probReal_univ, one_smul] at hle
  rw [toReal_klDiv_eq_integral_klFun hac]
  linarith

/-- Pinsker in the paper's half-variation convention, with natural logarithms. -/
theorem pinsker_sq (h : klDiv μ ν ≠ ∞) :
    2 * tv μ ν ^ 2 ≤ (klDiv μ ν).toReal := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition ν μ
  let X := s.indicator (fun _ => (1 : ℝ))
  have hX : Measurable X := measurable_const.indicator hs.measurableSet
  have hB (x) : X x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ s <;> simp [X,hx]
  have hsg := hasSubgaussianMGF_of_mem_Icc (hX.aemeasurable (μ := ν)) (ae_of_all _ hB)
  let t := 4 * tv μ ν
  let Y := fun x => t * (X x - ∫ y, X y ∂ν)
  have hmg : ∫ x, exp (Y x) ∂ν ≤ exp (t^2 / 8) := by
    refine (hsg.mgf_le t).trans_eq ?_
    congr 1
    norm_num
    ring
  have hi : Integrable X μ := Integrable.of_mem_Icc 0 1 hX.aemeasurable (ae_of_all _ hB)
  have hy : Integrable Y μ := (hi.sub (integrable_const _)).const_mul _
  have he : Integrable (fun x => exp (Y x - t^2 / 8)) ν := by
    simp_rw [exp_sub]
    exact (hsg.integrable_exp_mul t).div_const _
  have hb : ∫ x, exp (Y x - t^2 / 8) ∂ν ≤ 1 := by
    simp_rw [exp_sub]
    rw [integral_div]
    exact (div_le_one (exp_pos _)).mpr hmg
  have hh := kl_test h (hy.sub (integrable_const _)) he hb
  have hx (ρ : Measure α) : ∫ x, X x ∂ρ = ρ.real s := by
    rw [show X = _ from rfl, integral_indicator hs.measurableSet, setIntegral_const, smul_eq_mul,
      mul_one]
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hy (integrable_const _), integral_const, probReal_univ, one_smul] at hh
  unfold Y at hh
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const, probReal_univ,
    one_smul, hx, hx] at hh
  unfold t at hh
  rw [← tv_hahn hs, tv_comm ν μ] at hh
  linarith

section KernelCoupling
variable [StandardBorelSpace β] (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]

private def region : Set (α × β) := {p |
  κ.rnDerivAux (κ + η) p.1 p.2 ≤ η.rnDerivAux (η + κ) p.1 p.2}

omit [IsMarkovKernel κ] [IsMarkovKernel η] in
private lemma region_meas : MeasurableSet (region κ η) :=
  measurableSet_le (Kernel.measurable_rnDerivAux _ _) (Kernel.measurable_rnDerivAux _ _)

private lemma region_hahn (x : α) :
    IsHahnDecomposition (κ x) (η x) (Prod.mk x ⁻¹' region κ η) := by
  have hs := measurable_prodMk_left (x := x) (region_meas κ η)
  refine ⟨hs, Measure.le_iff.mpr ?_, Measure.le_iff.mpr ?_⟩
  · intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      ← Kernel.setLIntegral_rnDerivAux κ η x (ht.inter hs),
      ← Kernel.setLIntegral_rnDerivAux η κ x (ht.inter hs)]
    rw [add_comm η κ]
    apply setLIntegral_mono (by fun_prop)
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    simpa only [mem_preimage, region, mem_ofPred_eq, add_comm η κ] using hy.2
  · intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      ← Kernel.setLIntegral_rnDerivAux η κ x (ht.inter hs.compl),
      ← Kernel.setLIntegral_rnDerivAux κ η x (ht.inter hs.compl)]
    rw [add_comm η κ]
    apply setLIntegral_mono (by fun_prop)
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    apply le_of_not_ge
    simpa only [mem_compl_iff, mem_preimage, region, mem_ofPred_eq, add_comm η κ] using hy.2

private def commonPart (x : α) : Measure β :=
  (κ x).restrict (Prod.mk x ⁻¹' region κ η) + (η x).restrict (Prod.mk x ⁻¹' region κ η)ᶜ

private lemma common_left (x : α) : commonPart κ η x ≤ κ x :=
  (add_le_add le_rfl (region_hahn κ η x).ge_on_compl).trans_eq
    (Measure.restrict_add_restrict_compl (region_hahn κ η x).measurableSet)

private lemma common_right (x : α) : commonPart κ η x ≤ η x :=
  (add_le_add (region_hahn κ η x).le_on le_rfl).trans_eq
    (Measure.restrict_add_restrict_compl (region_hahn κ η x).measurableSet)

def commonKernel : Kernel α β where
  toFun := commonPart κ η
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [commonPart, add_apply, Measure.restrict_apply hs]
    have h₁ := Kernel.measurable_kernel_prodMk_left (κ := κ)
      ((measurable_snd hs).inter (region_meas κ η))
    have h₂ := Kernel.measurable_kernel_prodMk_left (κ := η)
      ((measurable_snd hs).inter (region_meas κ η).compl)
    exact h₁.add h₂

instance : IsFiniteKernel (commonKernel κ η) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => (common_left κ η x univ).trans_eq (measure_univ)⟩⟩

private def residual (K L : Kernel α β) [IsFiniteKernel L] (h : ∀ x, L x ≤ K x) :
    Kernel α β where
  toFun x := K x - L x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.sub_apply hs (h _)]
    exact (K.measurable_coe hs).sub (L.measurable_coe hs)

omit [StandardBorelSpace β] in
private lemma residual_finite (K L : Kernel α β) [IsMarkovKernel K] [IsFiniteKernel L]
    (h : ∀ x, L x ≤ K x) : IsFiniteKernel (residual K L h) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x =>
    (Measure.sub_le (μ := K x) (ν := L x) univ).trans_eq measure_univ⟩⟩

private def leftRest := residual κ (commonKernel κ η) (common_left κ η)
private def rightRest := residual η (commonKernel κ η) (common_right κ η)

private instance : IsFiniteKernel (leftRest κ η) := residual_finite κ _ (common_left κ η)
private instance : IsFiniteKernel (rightRest κ η) := residual_finite η _ (common_right κ η)

private lemma rest_mass (x : α) :
    leftRest κ η x univ = rightRest κ η x univ := by
  change (κ x - commonKernel κ η x) univ = (η x - commonKernel κ η x) univ
  rw [Measure.sub_apply MeasurableSet.univ (show commonKernel κ η x ≤ κ x from common_left κ η x),
    Measure.sub_apply MeasurableSet.univ (show commonKernel κ η x ≤ η x from common_right κ η x),
    measure_univ (μ := κ x), measure_univ (μ := η x)]

/-- Put the overlap on the diagonal and couple the residuals independently.
At zero residual mass the second summand vanishes even with the ENNReal inverse. -/
def maximalKernel : Kernel α (β × β) where
  toFun x := (commonKernel κ η x).map (fun y => (y,y)) +
    (leftRest κ η x univ)⁻¹ • (leftRest κ η x).prod (rightRest κ η x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hd : Measurable (fun y : β => (y,y)) := measurable_id.prodMk measurable_id
    simp only [add_apply, Measure.map_apply hd hs, smul_apply, smul_eq_mul,
      ← Kernel.prod_apply]
    exact ((commonKernel κ η).measurable_coe (hd hs)).add
      (((leftRest κ η).measurable_coe MeasurableSet.univ).inv.mul
        ((leftRest κ η ×ₖ rightRest κ η).measurable_coe hs))

private lemma cancel_mass {r z : ℝ≥0∞} (hr : r ≠ ∞) (hz : z ≤ r) :
    r⁻¹ * (r * z) = z := by
  by_cases h : r = 0
  · simp [nonpos_iff_eq_zero.mp (hz.trans_eq h)]
  rw [← mul_assoc, ENNReal.inv_mul_cancel h hr, one_mul]

theorem maximalKernel_left (x : α) {s : Set β} (hs : MeasurableSet s) :
    maximalKernel κ η x (Prod.fst ⁻¹' s) = κ x s := by
  change ((commonKernel κ η x).map (fun y => (y,y)) +
    (leftRest κ η x univ)⁻¹ • (leftRest κ η x).prod (rightRest κ η x)) _ = _
  rw [add_apply, Measure.map_apply (show Measurable (fun y : β => (y,y)) by fun_prop)
    (measurable_fst hs), smul_apply, smul_eq_mul, show Prod.fst ⁻¹' s = s ×ˢ (univ : Set β) by
      ext; simp, Measure.prod_prod, ← rest_mass, mul_comm (leftRest κ η x s),
    cancel_mass (measure_ne_top _ _) (measure_mono (subset_univ s))]
  rw [show (fun y : β => (y,y)) ⁻¹' (s ×ˢ univ) = s by ext; simp]
  change commonKernel κ η x s + (κ x - commonKernel κ η x) s = _
  rw [add_comm, ← add_apply, Measure.sub_add_cancel_of_le
    (show commonKernel κ η x ≤ κ x from common_left κ η x)]

theorem maximalKernel_right (x : α) {s : Set β} (hs : MeasurableSet s) :
    maximalKernel κ η x (Prod.snd ⁻¹' s) = η x s := by
  change ((commonKernel κ η x).map (fun y => (y,y)) +
    (leftRest κ η x univ)⁻¹ • (leftRest κ η x).prod (rightRest κ η x)) _ = _
  rw [add_apply, Measure.map_apply (show Measurable (fun y : β => (y,y)) by fun_prop)
    (measurable_snd hs), smul_apply, smul_eq_mul, show Prod.snd ⁻¹' s = (univ : Set β) ×ˢ s by
      ext; simp, Measure.prod_prod, rest_mass,
    cancel_mass (measure_ne_top _ _) (measure_mono (subset_univ s))]
  rw [show (fun y : β => (y,y)) ⁻¹' (univ ×ˢ s) = s by ext; simp]
  change commonKernel κ η x s + (η x - commonKernel κ η x) s = _
  rw [add_comm, ← add_apply, Measure.sub_add_cancel_of_le
    (show commonKernel κ η x ≤ η x from common_right κ η x)]

instance : IsMarkovKernel (maximalKernel κ η) := by
  refine ⟨fun x => ⟨?_⟩⟩
  simpa using maximalKernel_left κ η x MeasurableSet.univ

private theorem maximalKernel_agree (x : α) :
    κ x (Prod.mk x ⁻¹' region κ η) + η x (Prod.mk x ⁻¹' (region κ η)ᶜ) ≤
      maximalKernel κ η x {p | p.1 = p.2} := by
  have hd : MeasurableSet {p : β × β | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  calc
    _ = commonKernel κ η x univ := by
      change _ = commonPart κ η x univ
      simp [commonPart, preimage_compl]
    _ = (commonKernel κ η x).map (fun y => (y,y)) {p | p.1 = p.2} := by
      rw [Measure.map_apply (show Measurable (fun y : β => (y,y)) by fun_prop) hd]
      congr 1
      ext; simp
    _ ≤ _ := by
      change _ ≤ _ + (leftRest κ η x univ)⁻¹ * ((leftRest κ η x).prod (rightRest κ η x)) _
      exact le_add_of_nonneg_right bot_le

/-- The one-step kernel realizes the total variation lower bound at every history. -/
theorem maximalKernel_mismatch (x : α) :
    (maximalKernel κ η x).real {p | p.1 ≠ p.2} = tv (κ x) (η x) := by
  let s := Prod.mk x ⁻¹' region κ η
  have hs : MeasurableSet s := (region_hahn κ η x).measurableSet
  rw [tv_hahn (region_hahn κ η x)]
  apply le_antisymm
  · have hd : MeasurableSet {p : β × β | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have ha := ENNReal.toReal_mono (measure_ne_top _ _) (maximalKernel_agree κ η x)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at ha
    change (κ x).real s + (η x).real sᶜ ≤ (maximalKernel κ η x).real {p | p.1 = p.2} at ha
    rw [probReal_compl_eq_one_sub hs] at ha
    change (maximalKernel κ η x).real {p | p.1 = p.2}ᶜ ≤ (η x).real s - (κ x).real s
    rw [probReal_compl_eq_one_sub hd]
    linarith
  · have hsub : Prod.snd ⁻¹' s ⊆ (Prod.fst ⁻¹' s) ∪ {p : β × β | p.1 ≠ p.2} := by
      rintro ⟨u,v⟩ hv
      by_cases h : u = v
      · subst u; exact Or.inl hv
      · exact Or.inr h
    have h := (measureReal_mono (μ := maximalKernel κ η x) hsub).trans (measureReal_union_le _ _)
    rw [measureReal_def, maximalKernel_right κ η x hs, measureReal_def, maximalKernel_left κ η x hs] at h
    exact sub_le_iff_le_add'.mpr h

end KernelCoupling

/-- A joint law with the specified marginals. -/
structure Coupling (ρ : Measure (α × α)) (μ ν : Measure α) : Prop where
  prob : IsProbabilityMeasure ρ
  left : ρ.map Prod.fst = μ
  right : ρ.map Prod.snd = ν

section Step
variable [StandardBorelSpace β] {ρ : Measure (α × α)}
  (κ : Kernel α β) [IsMarkovKernel κ] (q : Measure β) [IsProbabilityMeasure q]

private def transition : Kernel (α × α) (β × β) :=
  (maximalKernel κ (Kernel.const α q)).comap Prod.fst measurable_fst

private instance : IsMarkovKernel (transition κ q) := by unfold transition; infer_instance

private lemma project_step [IsProbabilityMeasure ρ]
    (f : α × α → α) (g : β × β → β) (hf : Measurable f) (hg : Measurable g)
    (K : Kernel α β) [IsMarkovKernel K]
    (h : ∀ x s, MeasurableSet s → transition κ q x (g ⁻¹' s) = K (f x) s) :
    (ρ ⊗ₘ transition κ q).map (Prod.map f g) = ρ.map f ⊗ₘ K := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap hg) hs, Measure.compProd_apply (hf.prodMap hg hs),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  exact lintegral_congr fun x => h x _ (measurable_prodMk_left hs)

omit [IsProbabilityMeasure μ] in
private lemma step_agree [IsProbabilityMeasure ρ] (hρ : ρ.map Prod.fst = μ) :
    (μ ⊗ₘ κ) (region κ (Kernel.const α q)) +
      (μ ⊗ₘ Kernel.const α q) (region κ (Kernel.const α q))ᶜ ≤
    (ρ ⊗ₘ transition κ q) {p | p.2.1 = p.2.2} := by
  have hs := region_meas κ (Kernel.const α q)
  have hd : MeasurableSet {p : (α × α) × β × β | p.2.1 = p.2.2} :=
    measurableSet_eq_fun measurable_snd.fst measurable_snd.snd
  rw [← hρ, Measure.compProd_apply hs, Measure.compProd_apply hs.compl,
    Measure.compProd_apply hd, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs.compl) measurable_fst,
    ← lintegral_add_left]
  swap
  · exact (Kernel.measurable_kernel_prodMk_left (κ := κ) hs).comp measurable_fst
  exact lintegral_mono fun x => maximalKernel_agree κ (Kernel.const α q) x.1

private lemma step_bound [IsProbabilityMeasure ρ] (hρ : ρ.map Prod.fst = μ)
    (h : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const α q) ≠ ∞) :
    2 * ((ρ ⊗ₘ transition κ q).real {p | p.2.1 ≠ p.2.2})^2 ≤
      (klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const α q)).toReal := by
  refine le_trans ?_ (pinsker_sq h)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ measureReal_nonneg
  have hs := region_meas κ (Kernel.const α q)
  have hd : MeasurableSet {p : (α × α) × β × β | p.2.1 = p.2.2} :=
    measurableSet_eq_fun measurable_snd.fst measurable_snd.snd
  have ha := ENNReal.toReal_mono (measure_ne_top _ _) (step_agree κ q hρ)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at ha
  simp only [← measureReal_def, probReal_compl_eq_one_sub hs] at ha
  rw [show {p : (α × α) × β × β | p.2.1 ≠ p.2.2} = {p | p.2.1 = p.2.2}ᶜ from rfl,
    probReal_compl_eq_one_sub hd, tv_comm]
  exact (by linarith : _ ≤ (μ ⊗ₘ Kernel.const α q).real (region κ (Kernel.const α q)) -
    (μ ⊗ₘ κ).real (region κ (Kernel.const α q))).trans (event_sub_le_tv hs)

end Step

/-- Expected Hamming distance, written as the sum of mismatch probabilities. -/
def mismatch {m : ℕ} (ρ : Measure ((Fin m → β) × (Fin m → β))) : ℝ :=
  ∑ i, ρ.real {p | p.1 i ≠ p.2 i}

/-- Integral form for use with transport costs. -/
theorem mismatch_eq_integral [StandardBorelSpace β] {m : ℕ}
    (ρ : Measure ((Fin m → β) × (Fin m → β))) [IsFiniteMeasure ρ] :
    mismatch ρ = ∫ p, ∑ i, ({z | z.1 i ≠ z.2 i} : Set ((Fin m → β) × (Fin m → β))).indicator
      (fun _ => (1 : ℝ)) p ∂ρ := by
  have hm (i : Fin m) : MeasurableSet {p : (Fin m → β) × (Fin m → β) | p.1 i ≠ p.2 i} :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).compl
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hm i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator (hm i), setIntegral_const, smul_eq_mul, mul_one]

section Coordinates
variable {n : ℕ}

private def splitCoord (n : ℕ) :
    (Fin (n+1) → β) ≃ᵐ (Fin n → β) × β :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => β) 0).trans MeasurableEquiv.prodComm

private lemma split_pi (q : Fin (n+1) → Measure β) [∀ i, IsProbabilityMeasure (q i)] :
    (Measure.pi q).map (splitCoord n) =
      (Measure.pi (fun i : Fin n => q i.succ)).prod (q 0) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => β) 0
  change (Measure.pi q).map (Prod.swap ∘ e) = _
  rw [← Measure.map_map measurable_swap e.measurable,
    show (Measure.pi q).map e = _ from (measurePreserving_piFinSuccAbove q 0).map_eq,
    Measure.prod_swap]
  simp

private abbrev History (n : ℕ) (β : Type*) := (Fin n → β) × (Fin n → β)
private abbrev Next (n : ℕ) (β : Type*) := History n β × β × β

private def assemble (p : Next n β) : History (n+1) β :=
  ((splitCoord n).symm (p.1.1,p.2.1), (splitCoord n).symm (p.1.2,p.2.2))

private lemma measurable_assemble :
    Measurable (assemble (n := n) (β := β)) :=
  ((splitCoord n).symm.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((splitCoord n).symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))

private lemma assemble_succ (p : Next n β) (i : Fin n) :
    (assemble p).1 i.succ = p.1.1 i ∧ (assemble p).2 i.succ = p.1.2 i := by
  simp [assemble, splitCoord]
  exact ⟨rfl,rfl⟩

variable [StandardBorelSpace β]

private lemma mismatch_step (ρ : Measure (History n β)) [IsProbabilityMeasure ρ]
    (K : Kernel (History n β) (β × β)) [IsMarkovKernel K] :
    mismatch ((ρ ⊗ₘ K).map assemble) =
      (ρ ⊗ₘ K).real {p | p.2.1 ≠ p.2.2} + mismatch ρ := by
  have hm (i : Fin (n+1)) : MeasurableSet {p : History (n+1) β | p.1 i ≠ p.2 i} :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).compl
  unfold mismatch
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [measureReal_def, Measure.map_apply measurable_assemble (hm 0)]
    congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : MeasurableSet {p : History n β | p.1 i ≠ p.2 i} :=
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd)).compl
    have he : assemble ⁻¹' {p : History (n+1) β | p.1 i.succ ≠ p.2 i.succ} =
        Prod.fst ⁻¹' {p : History n β | p.1 i ≠ p.2 i} := by
      ext p
      simp [(assemble_succ p i).1, (assemble_succ p i).2]
    rw [measureReal_def, Measure.map_apply measurable_assemble (hm _), he,
      ← Measure.map_apply measurable_fst hi, show (ρ ⊗ₘ K).map Prod.fst = ρ from
        Measure.fst_compProd ρ K]
    rfl

private lemma extend_coupling {ρ : Measure (History n β)} {P Q : Measure (Fin n → β)}
    [IsProbabilityMeasure Q] (hρ : Coupling ρ P Q) (κ : Kernel (Fin n → β) β) [IsMarkovKernel κ]
    (q : Measure β) [IsProbabilityMeasure q] :
    Coupling ((ρ ⊗ₘ transition κ q).map assemble)
      ((P ⊗ₘ κ).map (splitCoord n).symm) ((Q.prod q).map (splitCoord n).symm) := by
  have := hρ.prob
  have h₁ := project_step (ρ := ρ) κ q Prod.fst Prod.fst measurable_fst measurable_fst κ
    (fun x _ hs => maximalKernel_left κ (Kernel.const _ q) x.1 hs)
  have h₂ := project_step (ρ := ρ) κ q Prod.snd Prod.snd measurable_snd measurable_snd
    (Kernel.const _ q) (fun x _ hs => maximalKernel_right κ (Kernel.const _ q) x.1 hs)
  rw [hρ.left] at h₁
  rw [hρ.right, Measure.compProd_const] at h₂
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_assemble.aemeasurable).mpr
    inferInstance, ?_, ?_⟩
  · rw [← h₁, Measure.map_map measurable_fst measurable_assemble,
      Measure.map_map (splitCoord n).symm.measurable (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [← h₂, Measure.map_map measurable_snd measurable_assemble,
      Measure.map_map (splitCoord n).symm.measurable (measurable_snd.prodMap measurable_snd)]
    rfl

private lemma add_cost {x y A B : ℝ} (hx : 2 * x^2 ≤ n * A) (hy : 2 * y^2 ≤ B)
    (ha : 0 ≤ A) : 2 * (y + x)^2 ≤ (↑n + 1 : ℝ) * (A + B) := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_mul] at hx ⊢
    have : x = 0 := by nlinarith
    rw [this]
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply le_of_mul_le_mul_left _ hn'
  nlinarith [sq_nonneg (x - n * y), mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ n + 1),
    mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ n * ((n : ℝ) + 1))]

omit [StandardBorelSpace β] in
private lemma unsplit (P : Measure (Fin (n+1) → β)) :
    (P.map (splitCoord n)).map (splitCoord n).symm = P := by
  rw [Measure.map_map (splitCoord n).symm.measurable (splitCoord n).measurable]
  simp

private theorem exists_coupling_sq (m : ℕ) (P : Measure (Fin m → β)) [IsProbabilityMeasure P]
    (q : Fin m → Measure β) [∀ i, IsProbabilityMeasure (q i)]
    (h : klDiv P (Measure.pi q) ≠ ∞) :
    ∃ ρ, Coupling ρ P (Measure.pi q) ∧
      2 * mismatch ρ ^ 2 ≤ m * (klDiv P (Measure.pi q)).toReal := by
  induction m with
  | zero =>
    refine ⟨P.prod (Measure.pi q), ⟨inferInstance, Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
    simp [mismatch]
  | succ n ih =>
    have : Nonempty β := nonempty_of_isProbabilityMeasure (q 0)
    let R := P.map (splitCoord n)
    let Q := Measure.pi (fun i : Fin n => q i.succ)
    let K := R.condKernel
    let L := Kernel.const (Fin n → β) (q 0)
    have hR : R.fst ⊗ₘ K = R := Measure.disintegrate R R.condKernel
    have hQ : Q ⊗ₘ L = (Measure.pi q).map (splitCoord n) :=
      Measure.compProd_const.trans (split_pi q).symm
    have hkl : klDiv R.fst Q + klDiv (R.fst ⊗ₘ K) (R.fst ⊗ₘ L) ≤ klDiv P (Measure.pi q) := by
      rw [← klDiv_compProd_eq_add, hQ, hR]
      exact klDiv_map_le P (Measure.pi q) (splitCoord n).measurable
    have hfin := ne_top_of_le_ne_top h hkl
    obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp hfin
    obtain ⟨ρ,hρ,hcost⟩ := ih R.fst (fun i => q i.succ) h₁
    have := hρ.prob
    have hc := extend_coupling hρ K (q 0)
    have hq : Q.prod (q 0) = (Measure.pi q).map (splitCoord n) := (split_pi q).symm
    change Coupling _ ((R.fst ⊗ₘ K).map (splitCoord n).symm)
      ((Q.prod (q 0)).map (splitCoord n).symm) at hc
    rw [hR, hq, unsplit P, unsplit (Measure.pi q)] at hc
    refine ⟨_,hc,?_⟩
    rw [mismatch_step, Nat.cast_succ]
    have ht := ENNReal.toReal_mono h hkl
    rw [ENNReal.toReal_add h₁ h₂] at ht
    exact (add_cost hcost (step_bound K (q 0) hρ.left h₂) ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))

/-- Coordinate coupling for a finite product reference on a standard Borel space. -/
theorem exists_coordinate_coupling (P : Measure (Fin n → β)) [IsProbabilityMeasure P]
    (q : Fin n → Measure β) [∀ i, IsProbabilityMeasure (q i)]
    (h : klDiv P (Measure.pi q) ≠ ∞) :
    ∃ ρ, Coupling ρ P (Measure.pi q) ∧
      mismatch ρ ≤ √(n * (klDiv P (Measure.pi q)).toReal / 2) := by
  obtain ⟨ρ,hρ,hb⟩ := exists_coupling_sq n P q h
  exact ⟨ρ,hρ,Real.le_sqrt_of_sq_le (by linarith)⟩

end Coordinates
end BirkhoffMix
