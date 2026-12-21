module
public import BirkhoffMix.Thicken
public import BirkhoffMix.Coupling
public import BirkhoffMix.Smoothing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal Topology Classical
namespace Transport
variable {k : ℕ}

local instance expProb : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

lemma exp_on {s : Set ℝ} (hs : MeasurableSet s) :
    ((expMeasure 1) s).toReal = ∫ x in s, exponentialPDFReal 1 x := by
  change ((volume.withDensity (exponentialPDF 1)) s).toReal = _
  rw [withDensity_apply _ hs, ← integral_toReal]
  · exact integral_congr_ae (Eventually.of_forall fun x =>
      ENNReal.toReal_ofReal (exponentialPDFReal_nonneg zero_lt_one x))
  · exact (measurable_exponentialPDFReal 1).ennreal_ofReal.aemeasurable
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- The ambient exponential density factors on every rectangle. -/
lemma tableLaw_pi (k : ℕ) :
    (tableLaw k).map (fun x => x.ofLp) = Measure.pi (fun _ : Cell k => expMeasure 1) := by
  have hm : Measurable (fun x : E k => x.ofLp) :=
    (MeasurableEquiv.toLp 2 (Cell k → ℝ)).symm.measurable
  symm
  apply Measure.pi_eq
  intro s hs
  have hu := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hm hu]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top (by finiteness))).mp
  rw [tableLaw,withDensity_apply _ (hm hu),← (PiLp.volume_preserving_toLp (Cell k)).setLIntegral_comp_preimage
    (hm hu) (measurable_expTableDensity k),ENNReal.toReal_prod]
  change (∫⁻ x : Cell k → ℝ in univ.pi s, expTableDensity (WithLp.toLp 2 x)).toReal = _
  rw [← integral_toReal (f := fun x : Cell k → ℝ => expTableDensity (WithLp.toLp 2 x)) ((measurable_expTableDensity k).comp
    (PiLp.volume_preserving_toLp (Cell k)).measurable).aemeasurable
      (Eventually.of_forall fun x => by simp [expTableDensity_prod])]
  have e (x : Cell k → ℝ) : (expTableDensity (WithLp.toLp 2 x)).toReal =
      ∏ i, exponentialPDFReal 1 (x i) := by
    rw [expTableDensity_prod, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun i _ => exponentialPDFReal_nonneg zero_lt_one _)]
  simp_rw [e,exp_on (hs _)]
  change (∫ x, ∏ i, exponentialPDFReal 1 (x i)
    ∂(Measure.pi (fun _ : Cell k => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun _ : Cell k => exponentialPDFReal 1)

abbrev Flat (k : ℕ) := Fin (k^2) → ℝ

def order (k : ℕ) : Cell k ≃ Fin (k^2) :=
  Fintype.equivFinOfCardEq (by simp [Cell,sq])

def pack (k : ℕ) : E k ≃ᵐ Flat k :=
  (MeasurableEquiv.toLp 2 (Cell k → ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (order k))

abbrev reference (k : ℕ) := Measure.pi (fun _ : Fin (k^2) => expMeasure 1)

lemma reference_eq (k : ℕ) : (tableLaw k).map (pack k) = reference k := by
  have hm : Measurable (fun x : E k => x.ofLp) :=
    (MeasurableEquiv.toLp 2 (Cell k → ℝ)).symm.measurable
  rw [reference,← Measure.pi_map_piCongrLeft (order k) (fun _ => expMeasure 1),
    ← tableLaw_pi,Measure.map_map (MeasurableEquiv.measurable _) hm]
  rfl

lemma packed (x : E k) (p : Cell k) : pack k x (order k p) = x p := by
  simp [pack,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]

/-- Remove the deterministic translation and discard the normal perturbation. -/
def recover (x : Flat k) : V k :=
  (V k).orthogonalProjectionOnto ((pack k).symm x -
    WithLp.toLp 2 (fun _ => 1 / (k:ℝ) + 1))

lemma recover_meas : Measurable (recover (k := k)) :=
  (V k).orthogonalProjectionOnto.continuous.measurable.comp
    ((pack k).symm.measurable.sub measurable_const)

lemma recover_thick (z : NormalSpace k × V k) :
    recover (pack k (thickTable z)) = z.2 := by
  have e : thickTable z - WithLp.toLp 2 (fun _ => 1 / (k:ℝ) + 1) =
      z.2.val + z.1.val := by
    ext p
    change 1 / (k:ℝ) + (1 + z.1.val p + z.2.val p) - (1 / (k:ℝ) + 1) = _
    simp only [PiLp.add_apply]
    ring
  rw [recover,MeasurableEquiv.symm_apply_apply,e,map_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr z.1.property,add_zero]

lemma recover_bound (x y : Flat k) :
    dist (recover x) (recover y) ^ 2 ≤ ∑ i, (x i - y i)^2 := by
  have e (u : Flat k) (p : Cell k) : (pack k).symm u p = u (order k p) := by
    rw [← packed,MeasurableEquiv.apply_symm_apply]
  rw [dist_eq_norm,recover,recover,← map_sub,sub_sub_sub_cancel_right,← (order k).sum_comp]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((V k).orthogonalProjectionOnto.le_of_opNorm_le
    (V k).orthogonalProjectionOnto_norm_le _) 2) ?_
  simp only [one_mul,BirkhoffMix.norm_sq,PiLp.sub_apply,e,le_refl]

section Glue
variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

/-- Conditional independence given the common second marginal. -/
theorem glue {ρ σ : Measure (α × α)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {Q : Measure α} [IsProbabilityMeasure Q] (hr : ρ.map Prod.snd = Q) (hs : σ.map Prod.snd = Q) :
    ∃ τ : Measure (α × α × α), IsProbabilityMeasure τ ∧
      τ.map (fun z => (z.2.1,z.1)) = ρ ∧ τ.map (fun z => (z.2.2,z.1)) = σ := by
  let κ := (ρ.map Prod.swap).condKernel
  let η := (σ.map Prod.swap).condKernel
  have er : Q ⊗ₘ κ = ρ.map Prod.swap := by
    have e : (ρ.map Prod.swap).fst = Q := by
      rw [Measure.fst,Measure.map_map measurable_fst measurable_swap]
      exact hr
    rw [← e]
    exact Measure.disintegrate _ _
  have es : Q ⊗ₘ η = σ.map Prod.swap := by
    have e : (σ.map Prod.swap).fst = Q := by
      rw [Measure.fst,Measure.map_map measurable_fst measurable_swap]
      exact hs
    rw [← e]
    exact Measure.disintegrate _ _
  let τ := Q ⊗ₘ (κ ×ₖ η)
  refine ⟨τ,inferInstance,?_,?_⟩
  · have e : τ.map (fun z => (z.1,z.2.1)) = Q ⊗ₘ κ := by
      ext s h
      have m : Measurable (fun z : α × α × α => (z.1,z.2.1)) := by fun_prop
      unfold τ
      rw [Measure.map_apply m h,Measure.compProd_apply (m h),Measure.compProd_apply h]
      apply lintegral_congr
      intro x
      rw [Kernel.prod_apply]
      exact (Measure.map_apply measurable_fst (measurable_prodMk_left h)).symm.trans
        (congrArg (fun p : Measure α => p (Prod.mk x ⁻¹' s)) Measure.fst_prod)
    have g := congrArg (Measure.map Prod.swap) (e.trans er)
    rw [Measure.map_map measurable_swap (by fun_prop),Measure.map_map measurable_swap measurable_swap,
      show (Prod.swap ∘ Prod.swap : α × α → α × α) = id from rfl,Measure.map_id] at g
    exact g
  · have e : τ.map (fun z => (z.1,z.2.2)) = Q ⊗ₘ η := by
      ext s h
      have m : Measurable (fun z : α × α × α => (z.1,z.2.2)) := by fun_prop
      unfold τ
      rw [Measure.map_apply m h,Measure.compProd_apply (m h),Measure.compProd_apply h]
      apply lintegral_congr
      intro x
      rw [Kernel.prod_apply]
      exact (Measure.map_apply measurable_snd (measurable_prodMk_left h)).symm.trans
        (congrArg (fun p : Measure α => p (Prod.mk x ⁻¹' s)) Measure.snd_prod)
    have g := congrArg (Measure.map Prod.swap) (e.trans es)
    rw [Measure.map_map measurable_swap (by fun_prop),Measure.map_map measurable_swap measurable_swap,
      show (Prod.swap ∘ Prod.swap : α × α → α × α) = id from rfl,Measure.map_id] at g
    exact g
end Glue

def count (z : Flat k × Flat k) :=
  ∑ i, ({p : Flat k × Flat k | p.1 i ≠ p.2 i}).indicator (fun _ => (1:ℝ)) z

lemma count_meas : Measurable (count (k := k)) := by
  unfold count
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.indicator (measurableSet_eq_fun
    ((measurable_pi_apply i).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)).compl

lemma count_integral {Ω : Type*} [MeasurableSpace Ω] {τ : Measure Ω}
    [IsProbabilityMeasure τ] {ρ : Measure (Flat k × Flat k)} [IsProbabilityMeasure ρ]
    {g : Ω → Flat k × Flat k} (mg : Measurable g) (eg : τ.map g = ρ) :
    Integrable (fun z => count (g z)) τ ∧ (∫ z, count (g z) ∂τ) = mismatch ρ := by
  constructor
  · unfold count
    apply integrable_finsetSum
    intro i _
    exact (integrable_const _).indicator (mg (measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).compl)
  · rw [← integral_map mg.aemeasurable count_meas.aestronglyMeasurable,eg,mismatch_eq_integral]
    rfl

def box (k : ℕ) (R : ℝ) : Set (Flat k) := {x | ∀ i, x i ∈ Icc 0 R}

lemma agreed_cost {R : ℝ} {x y : Flat k} (hx : x ∈ box k R) (hy : y ∈ box k R) (w : Flat k) :
    dist (recover x) (recover y) ^ 2 ≤ R^2 * (count (x,w) + count (y,w)) := by
  apply (recover_bound x y).trans
  rw [count,count,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hb : (x i - y i)^2 ≤ R^2 := by
    have h := mul_nonneg (show 0 ≤ R - (x i - y i) by linarith [(hx i).2,(hy i).1])
      (show 0 ≤ R + (x i - y i) by linarith [(hx i).1,(hy i).2])
    linarith
  simp only [Set.indicator,mem_ofPred_eq]
  split_ifs with h g g
  · linarith [sq_nonneg R]
  · simpa using hb
  · simpa using hb
  · simp [not_ne_iff.mp h,not_ne_iff.mp g]

abbrev encoded (ν : Measure (V k)) := (thicken ν).map (pack k)

lemma recover_encoded (hk : 0 < k) (ν : Measure (V k)) [IsProbabilityMeasure ν] :
    (encoded ν).map recover = ν := by
  let := thickNoise_prob hk
  rw [encoded,thicken,Measure.map_map (pack k).measurable (thickTable_preserving k).measurable,
    Measure.map_map recover_meas ((pack k).measurable.comp (thickTable_preserving k).measurable)]
  simp only [Function.comp_def,recover_thick]
  exact Measure.snd_prod

lemma cost_of_glue (hk : 0 < k) {ν γ : Measure (V k)} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure γ] {ρ σ : Measure (Flat k × Flat k)} {R : ℝ}
    (hr : Coupling ρ (encoded ν) (reference k)) (hs : Coupling σ (encoded γ) (reference k))
    (hx : ∀ᵐ x ∂encoded ν, x ∈ box k R) (hy : ∀ᵐ y ∂encoded γ, y ∈ box k R) :
    costSq ν γ ≤ ENNReal.ofReal (R^2 * (mismatch ρ + mismatch σ)) := by
  let := hr.prob
  let := hs.prob
  obtain ⟨τ,hτ,hr',hs'⟩ := glue hr.right hs.right
  let Z := Flat k × Flat k × Flat k
  let x := fun z : Z => z.2.1
  let y := fun z : Z => z.2.2
  have mx : Measurable x := measurable_fst.comp measurable_snd
  have my : Measurable y := measurable_snd.comp measurable_snd
  have ex : τ.map x = encoded ν := by
    rw [← hr.left,← hr',Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have ey : τ.map y = encoded γ := by
    rw [← hs.left,← hs',Measure.map_map measurable_fst (by fun_prop)]
    rfl
  let f := fun z : Z => ((recover ∘ x) z,(recover ∘ y) z)
  have mf : Measurable f := (recover_meas.comp mx).prodMk (recover_meas.comp my)
  have h₁ : (τ.map f).fst = ν := by
    unfold f
    rw [Measure.fst_map_prodMk (recover_meas.comp mx) (recover_meas.comp my),
      ← Measure.map_map recover_meas mx,ex,recover_encoded hk]
  have h₂ : (τ.map f).snd = γ := by
    unfold f
    rw [Measure.snd_map_prodMk (recover_meas.comp mx) (recover_meas.comp my),
      ← Measure.map_map recover_meas my,ey,recover_encoded hk]
  obtain ⟨ir,er⟩ := count_integral (mx.prodMk measurable_fst) hr'
  obtain ⟨is,es⟩ := count_integral (my.prodMk measurable_fst) hs'
  refine iInf_le_of_le (τ.map f) (iInf_le_of_le ((Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr hτ)
    (iInf_le_of_le h₁ (iInf_le_of_le h₂ ?_)))
  have ib : Integrable (fun z : Z => R^2 * (count (x z,z.1) + count (y z,z.1))) τ :=
    (ir.add is).const_mul _
  rw [lintegral_map (by fun_prop) mf,← er,← es,← integral_add ir is,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ib _]
  · apply lintegral_mono_ae
    rw [← ex] at hx
    rw [← ey] at hy
    filter_upwards [ae_of_ae_map mx.aemeasurable hx,ae_of_ae_map my.aemeasurable hy] with z h g
    exact ENNReal.ofReal_le_ofReal (agreed_cost h g z.1)
  · filter_upwards with z
    exact mul_nonneg (sq_nonneg _) (add_nonneg
      (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _))

/-- Exact scalar cost of clipping a rate-one exponential at b. -/
lemma clip_scalar {b : ℝ} (hb : 0 ≤ b) :
    ∫ x, (x - min x b)^2 ∂expMeasure 1 = 2 * exp (-b) := by
  change (∫ x, (x - min x b)^2 ∂volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  rw [← integral_add_left_eq_self _ b]
  have he (x : ℝ) : (exponentialPDF 1 (b+x)).toReal * (b+x - min (b+x) b)^2 =
      exp (-b) * (exponentialPDFReal 1 x * x^2) := by
    rw [exponentialPDF,ENNReal.toReal_ofReal (exponentialPDFReal_nonneg zero_lt_one _)]
    by_cases hx : 0 ≤ x
    · rw [min_eq_right (by linarith : b ≤ b+x),add_sub_cancel_left]
      simp [exponentialPDFReal,gammaPDFReal,hx,add_nonneg hb hx,Real.exp_add,mul_assoc,mul_left_comm]
    · rw [min_eq_left (by linarith : b+x ≤ b)]
      simp [exponentialPDFReal,gammaPDFReal,hx]
  simp_rw [he]
  rw [integral_const_mul,unitExp_moment]
  norm_num [Nat.factorial,mul_comm]

/-- Squared clipping error under the common product law, at level 2L. -/
theorem clip_error (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ w, ∑ i, (w i - min (w i) (2*L))^2 ∂reference k) =
      2 * (k:ℝ)^2 * exp (-(2*L)) := by
  have h := clip_scalar (show 0 ≤ 2*L by positivity)
  have hi : Integrable (fun x => (x - min x (2*L))^2) (expMeasure 1) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact (by positivity : 0 < 2 * exp (-(2*L))).ne h
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval (i := i) hi)]
  have e (i : Fin (k^2)) : (∫ w, (w i - min (w i) (2*L))^2 ∂reference k) =
      2 * exp (-(2*L)) := by
    have em : (reference k).map (Function.eval i) = expMeasure 1 := by
      simp [reference,Measure.pi_map_eval]
    rw [← h,← em,integral_map (measurable_pi_apply _).aemeasurable (by fun_prop)]
  simp_rw [e]
  simp
  ring

end Transport
variable {k : ℕ}

/-- At scale k, x is the centered table, so the physical entries are 1+xᵢⱼ. -/
structure SupportedKL (C : ℝ) (ν : Measure (V k)) : Prop where
  prob : IsProbabilityMeasure ν
  support : ∀ᵐ x ∂ν, x ∈ relativeBody k k ∧ ∀ p, 1 + x.val p ≤ (log k)^2
  entropy : klDiv ν (relativeUniform k k) ≤ ENNReal.ofReal (C*k*log k)

namespace Transport
variable {k : ℕ} {C : ℝ} {ν γ : Measure (V k)}

lemma encoded_box (hk : 2 ≤ k) (hl : 1 ≤ log k) (h : SupportedKL C ν) :
    ∀ᵐ x ∂encoded ν, x ∈ box k (2*(log k)^2) := by
  have hk' : 0 < k := by omega
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hb : ∀ᵐ x ∂thickNoise k, x ∈ thickBall k :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_closedBall) _
  let := h.prob
  let := thickNoise_prob hk'
  rw [encoded,thicken,Measure.map_map (pack k).measurable (thickTable_preserving k).measurable]
  have hm : MeasurableSet (box k (2*(log k)^2)) := by
    unfold box
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Icc
  apply (ae_map_iff (p := fun x => x ∈ box k (2*(log k)^2)) ((pack k).measurable.comp (thickTable_preserving k).measurable).aemeasurable hm).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae h.support] with z hz hx
  intro i
  obtain ⟨p,rfl⟩ := (order k).surjective i
  rw [Function.comp_apply,packed]
  have h0 := (mem_relativeBody _).mp hx.1 p
  rw [div_self (by positivity : (k:ℝ) ≠ 0)] at h0
  have ht := thickTable_entry hz p
  have h2 : 2/(k:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact ⟨h0.trans ht.1,by nlinarith [hx.2 p,ht.2]⟩

/-- All dependence on the entropy allowance is in this scalar. -/
def factor (C : ℝ) := |C| + |thickConstant|

lemma encoded_entropy (hk : 2 ≤ k) (h : SupportedKL C ν) :
    klDiv (encoded ν) (reference k) ≤ ENNReal.ofReal (factor C * k * log k) := by
  let := h.prob
  let := thicken_prob (by omega : 0 < k) ν
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.entropy
  have hl : 0 ≤ log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hv : klDiv ν (relativeUniform k k) ≤ ENNReal.ofReal (|C| * k * log k) :=
    h.entropy.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hl))
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (by positivity)] at hu
  rw [← reference_eq]
  apply (klDiv_map_le _ _ (pack k).measurable).trans
  apply (thicken_klDiv hk ν hfin).trans
  apply ENNReal.ofReal_le_ofReal
  rw [factor,add_mul,add_mul]
  exact add_le_add hu (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self thickConstant) (by positivity)) hl)

lemma bounded_mismatch (hk : 2 ≤ k) (h : SupportedKL C ν) :
    ∃ ρ, Coupling ρ (encoded ν) (reference k) ∧
      mismatch ρ ≤ √((k:ℝ)^2 * (factor C * k * log k) / 2) := by
  let := h.prob
  let := thicken_prob (by omega : 0 < k) ν
  let : IsProbabilityMeasure (encoded ν) :=
    (Measure.isProbabilityMeasure_map_iff (pack k).measurable.aemeasurable).mpr inferInstance
  have he := encoded_entropy hk h
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  let := expProb
  obtain ⟨ρ,hρ,hr⟩ := exists_coordinate_coupling (encoded ν) (fun _ => expMeasure 1) hf
  refine ⟨ρ,hρ,hr.trans ?_⟩
  have hl : 0 ≤ log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by unfold factor; positivity)] at hu
  rw [Nat.cast_pow]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (by norm_num))

lemma rate_identity {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d) :
    (2*y^2)^2 * (√(x^2*(d*x*y)/2) + √(x^2*(d*x*y)/2)) =
      8 * √(d/2) * x^(3/2:ℝ) * y^(9/2:ℝ) := by
  have e : √(x^2*(d*x*y)/2) = √(d/2) * (x * √x) * √y := by
    rw [show x^2*(d*x*y)/2 = d/2 * (x^2*x) * y by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_mul (sq_nonneg x),Real.sqrt_sq hx.le]
  rw [e,show (3/2:ℝ) = (1:ℕ) + (1/2:ℝ) by norm_num,
    show (9/2:ℝ) = (4:ℕ) + (1/2:ℝ) by norm_num,
    Real.rpow_add hx,Real.rpow_add hy,Real.rpow_natCast,Real.rpow_natCast,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  ring

end Transport

open Transport
def transportConstant (C : ℝ) := 8 * √(factor C / 2)

def transportBound (C : ℝ) (k : ℕ) : ℝ :=
  transportConstant C * (k:ℝ)^(3/2:ℝ) * (log k)^(9/2:ℝ)

/-- Proposition on transportation through independent exponentials.
The same exponential table serves both endpoints. A cell where both
couplings match contributes zero, even before clipping. -/
theorem transport {C : ℝ} {ν γ : Measure (V k)} (hk : 2 ≤ k) (hl : 1 ≤ log k)
    (hν : SupportedKL C ν) (hγ : SupportedKL C γ) :
    costSq ν γ ≤ ENNReal.ofReal (transportBound C k) := by
  let := hν.prob
  let := hγ.prob
  obtain ⟨ρ,hr,h₁⟩ := bounded_mismatch hk hν
  obtain ⟨σ,hs,h₂⟩ := bounded_mismatch hk hγ
  apply (cost_of_glue (by omega) hr hs (encoded_box hk hl hν) (encoded_box hk hl hγ)).trans
  apply ENNReal.ofReal_le_ofReal
  unfold transportBound transportConstant
  have hx : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [← rate_identity hx (zero_lt_one.trans_le hl) (by unfold factor; positivity : 0 ≤ factor C)]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg _)

theorem eventually_transport (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ν γ : Measure (V n), SupportedKL C ν → SupportedKL C γ →
      costSq ν γ ≤ ENNReal.ofReal (transportBound C n) := by
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with n hk hl ν γ
  exact transport hk hl

end BirkhoffMix
