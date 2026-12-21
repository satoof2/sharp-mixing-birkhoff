module

public import BirkhoffMix.Tail
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Log-concavity and inverse Cheeger bounds

The section and tail estimates use Prékopa–Leindler alone. The separate
`BirkhoffMix.Concavity.KLS` module proves the universal Cheeger input, so
consumers of the reductions below need no stochastic localization imports.
-/

@[expose] public section
noncomputable section

namespace BirkhoffMix

open Filter MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

section Sections

variable {X : Type*} [MeasurableSpace X] [AddCommMonoid X] [Module ℝ X]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Testing the functional inequality on three indicators gives the multiplicative
set inequality. The target may be any measurable superset of the interpolation. -/
theorem measure_interpolation_le {μ : Measure X} {θ : ℝ}
    (hpl : μ.HasPrekopaLeindler θ) (h₀ : 0 < θ) (h₁ : θ < 1)
    {A B S : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) (hs : MeasurableSet S)
    (hm : ∀ x ∈ A, ∀ y ∈ B, (1 - θ) • x + θ • y ∈ S) :
    μ A ^ (1 - θ) * μ B ^ θ ≤ μ S := by
  rw [Measure.hasPrekopaLeindler_def] at hpl
  have hi := hpl (f := A.indicator (fun _ => (1 : ℝ≥0∞)))
    (g := B.indicator (fun _ => (1 : ℝ≥0∞))) (h := S.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator ha) (measurable_const.indicator hb)
    (measurable_const.indicator hs)
  simp only [lintegral_indicator_const ha, lintegral_indicator_const hb,
    lintegral_indicator_const hs, one_mul] at hi
  apply hi
  intro x y
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · simp [hx, hy, hm x hx y hy]
    · simp [hy, ENNReal.zero_rpow_of_pos h₀]
  · simp [hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr h₁)]

/-- The multiplicative Brunn–Minkowski bound for two sections whose weighted sum lies in
a third section. All volumes are in the common fiber space. -/
theorem sectionVolume_brunnMinkowski {A B C : Set F}
    (hB : MeasurableSet B) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hC : (1 - θ) • A + θ • B ⊆ C) :
    (volume : Measure F) A ^ (1 - θ) * volume B ^ θ ≤ volume C :=
  (TauCeti.volume_rpow_mul_volume_rpow_le hB.nullMeasurableSet hθ₀ hθ₁).trans
    (measure_mono hC)

/-- Prékopa marginalization with pointwise measurable representatives on all sections. -/
theorem logConcave_volume_marginal {f : X × F → ℝ≥0∞}
    (hf : Measurable f) (hlog : TauCeti.LogConcave f) :
    TauCeti.LogConcave (fun x => ∫⁻ y, f (x, y)) :=
  hlog.lintegral_prod_right (fun _ h₀ h₁ => TauCeti.hasPrekopaLeindler_volume F h₀ h₁) hf

/-- Brunn's principle for section volumes on a fixed finite-dimensional fiber space. -/
theorem logConcave_sectionVolume {K : Set (X × F)} (hK : MeasurableSet K)
    (hconv : Convex ℝ K) :
    TauCeti.LogConcave (fun x => (volume : Measure F) (Prod.mk x ⁻¹' K)) :=
  hconv.logConcave_measure_preimage_prodMk
    (fun _ h₀ h₁ => TauCeti.hasPrekopaLeindler_volume F h₀ h₁) hK

/-- A slice-wise exponential of a linear functional preserves section log-concavity. -/
theorem logConcave_weightedSectionVolume {K : Set (X × F)} (hK : MeasurableSet K)
    (hconv : Convex ℝ K) (L : X →ₗ[ℝ] ℝ) :
    TauCeti.LogConcave
      (fun x => ENNReal.ofReal (Real.exp (L x)) * (volume : Measure F) (Prod.mk x ⁻¹' K)) := by
  have hL : ConcaveOn ℝ (univ : Set X) L := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    exact le_of_eq (by rw [map_add, map_smul, map_smul])
  exact (TauCeti.logConcave_ofReal_exp_iff.mpr hL).mul (logConcave_sectionVolume hK hconv)

end Sections

private theorem concaveOn_log_toReal {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → ℝ≥0∞} (hf : TauCeti.LogConcave f) (hfin : ∀ x, f x ≠ ∞) :
    ConcaveOn ℝ {x | 0 < (f x).toReal} (fun x => Real.log (f x).toReal) := by
  refine ⟨?_, ?_⟩
  · convert hf.convex_gt 0 using 1
    ext x
    simp [ENNReal.toReal_pos_iff, lt_top_iff_ne_top, hfin x]
  · intro x hx y hy a b ha hb hab
    have hxy := ENNReal.toReal_mono (hfin (a • x + b • y)) (hf.rpow_mul_rpow_le ha hb hab)
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hxy
    have hx' : 0 < (f x).toReal ^ a := Real.rpow_pos_of_pos hx a
    have hy' : 0 < (f y).toReal ^ b := Real.rpow_pos_of_pos hy b
    have hlog := Real.log_le_log (mul_pos hx' hy') hxy
    rw [Real.log_mul hx'.ne' hy'.ne', Real.log_rpow hx, Real.log_rpow hy] at hlog
    simpa [smul_eq_mul, mul_comm] using hlog

section Body

variable {k : ℕ} {a θ : ℝ}

/-- Normalized intrinsic volume inherits Prékopa–Leindler by convex restriction and scaling. -/
theorem relativeUniform_hasPrekopaLeindler (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (relativeUniform k a).HasPrekopaLeindler θ := by
  unfold relativeUniform
  exact ((TauCeti.hasPrekopaLeindler_volume (V k) hθ₀ hθ₁).restrict hθ₀ hθ₁
    (compact_relativeBody k a).isClosed.measurableSet (convex_relativeBody k a)).smul
    hθ₀ hθ₁ _

/-- Translation from the tangent space preserves the Prékopa–Leindler property. -/
theorem bodyUniform_hasPrekopaLeindler (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (bodyUniform k a).HasPrekopaLeindler θ := by
  refine (relativeUniform_hasPrekopaLeindler hθ₀ hθ₁).map (translate a)
    ⟨continuous_translate.measurable, rfl⟩ ?_
  intro x y
  have hc : (1 - θ) • center k a + θ • center k a = center k a := by
    rw [← add_smul, sub_add_cancel, one_smul]
  simp only [translate, Submodule.coe_add, Submodule.coe_smul, smul_add]
  nth_rewrite 1 [← hc]
  abel

/-- The stationary survival log-concavity assumption of ticket 11 holds for each
positive matrix size. The sections include their boundary. -/
theorem bodySurvivalLogConcave (hk : 0 < k) : BodySurvivalLogConcave k := by
  intro p
  let K : Set (ℝ × E k) := {z | z.1 ≤ z.2 p}
  have hK : MeasurableSet K := measurableSet_le measurable_fst
    ((PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).measurable.comp measurable_snd)
  have hconv : Convex ℝ K := by
    intro x hx y hy s t hs ht _
    change x.1 ≤ x.2 p at hx
    change y.1 ≤ y.2 p at hy
    change s * x.1 + t * y.1 ≤ s * x.2 p + t * y.2 p
    exact add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  have : IsProbabilityMeasure (bodyUniform k k) := bodyUniform_prob hk (by exact_mod_cast hk)
  have h := hconv.logConcave_measure_preimage_prodMk
    (fun _ h₀ h₁ => bodyUniform_hasPrekopaLeindler (k := k) (a := (k : ℝ)) h₀ h₁) hK
  have hreal := concaveOn_log_toReal h (fun _ => measure_ne_top _ _)
  exact hreal.subset (fun _ hx => hx.2) (convex_Ici (0 : ℝ) |>.inter hreal.1)

end Body

/-- The dimension-free inputs for the slice and tail arguments. Each statement
is pointwise and uses the given fiber space, including degenerate fibers. -/
structure LogConcaveToolbox : Prop where
  sections : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {A B C : Set F}, MeasurableSet B → ∀ {θ : ℝ}, 0 < θ → θ < 1 →
    (1 - θ) • A + θ • B ⊆ C →
    (volume : Measure F) A ^ (1 - θ) * volume B ^ θ ≤ volume C
  marginal : ∀ {X F : Type} [MeasurableSpace X] [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {f : X × F → ℝ≥0∞}, Measurable f →
    TauCeti.LogConcave f → TauCeti.LogConcave (fun x => ∫⁻ y, f (x, y))
  weightedSections : ∀ {X F : Type} [MeasurableSpace X] [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {K : Set (X × F)}, MeasurableSet K →
    Convex ℝ K → ∀ L : X →ₗ[ℝ] ℝ, TauCeti.LogConcave
      (fun x => ENNReal.ofReal (Real.exp (L x)) * (volume : Measure F) (Prod.mk x ⁻¹' K))
  survival : ∀ {k : ℕ}, 0 < k → BodySurvivalLogConcave k

theorem logConcaveToolbox : LogConcaveToolbox where
  sections := sectionVolume_brunnMinkowski
  marginal := logConcave_volume_marginal
  weightedSections := logConcave_weightedSectionVolume
  survival := bodySurvivalLogConcave

section Cheeger

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]

/-- Centered identity covariance with square-integrable linear observables. -/
def IsIsotropicLaw (μ : Measure F) : Prop :=
  ∀ v : F, MemLp (fun x => ⟪v, x⟫) 2 μ ∧
    (∫ x, ⟪v, x⟫ ∂μ = 0) ∧ (∫ x, ⟪v, x⟫ ^ 2 ∂μ = ‖v‖ ^ 2)

/-- Lower outer Minkowski boundary mass, taking radii down to zero from above. -/
def outerBoundaryMass (μ : Measure F) (A : Set F) : ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ => μ (Metric.thickening ε A \ A) / ENNReal.ofReal ε)
    (𝓝[>] (0 : ℝ))

/-- An upper bound for the inverse Cheeger constant expressed as a set inequality. -/
def InverseCheegerLE (μ : Measure F) (c : ℝ) : Prop :=
  ∀ A : Set F, MeasurableSet A →
    min (μ A) (μ Aᶜ) ≤ ENNReal.ofReal c * outerBoundaryMass μ A

private theorem power_gain {p θ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hθ : 0 ≤ θ) :
    θ * min p (1 - p) ≤ 2 * (p ^ (1 - θ) - p) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp only [sub_zero, min_eq_left zero_le_one, mul_zero]
    positivity
  have hm : min p (1 - p) ≤ 2 * p * (1 - p) := by
    rcases le_total p (1 - p) with ha | ha
    · rw [min_eq_left ha]
      nlinarith
    · rw [min_eq_right ha]
      nlinarith
  have he : θ * (1 - p) + 1 ≤ Real.exp (Real.log p * (-θ)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hθ]
  rw [sub_eq_add_neg (1 : ℝ) θ, Real.rpow_add h, Real.rpow_one,
    Real.rpow_def_of_pos h]
  linarith [mul_le_mul_of_nonneg_left hm hθ, mul_le_mul_of_nonneg_left he hp]

/-- A finite-radius expansion estimate for a law carried by a set of diameter at most D. -/
theorem thickening_gain [BorelSpace F] {μ : Measure F} [IsProbabilityMeasure μ]
    (hlc : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ)
    {K : Set F} (hK : MeasurableSet K) (hm : μ K = 1)
    {D : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    {A : Set F} (hA : MeasurableSet A) {θ ε : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (he : θ * D < ε) :
    θ * min (μ.real A) (μ.real Aᶜ) ≤ 2 * μ.real (Metric.thickening ε A \ A) := by
  rcases hθ.eq_or_lt with h | h
  · subst θ
    rw [zero_mul]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  let U := Metric.thickening ε A
  have hU : MeasurableSet U := Metric.isOpen_thickening.measurableSet
  have hmem : ∀ x ∈ A ∩ K, ∀ y ∈ K, (1 - θ) • x + θ • y ∈ U := by
    intro x hx y hy
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x, hx.1, ?_⟩
    rw [dist_eq_norm, show (1 - θ) • x + θ • y - x = θ • (y - x) by
      rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ,
      ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hd y hy x hx.2) hθ).trans_lt he
  have hpow : μ A ^ (1 - θ) ≤ μ U := by
    have hfull : ∀ᵐ x ∂μ, x ∈ K := by
      rw [ae_iff, show {x | x ∉ K} = Kᶜ from rfl, prob_compl_eq_one_sub hK, hm, tsub_self]
    have heq : μ (A ∩ K) = μ A := measure_congr (by
      filter_upwards [hfull] with x hx
      simp [hx])
    have hi := measure_interpolation_le (hlc h.le hθ'.le) h hθ' (hA.inter hK) hK hU hmem
    simpa only [heq, hm, ENNReal.one_rpow, mul_one] using hi
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) hpow
  rw [← ENNReal.toReal_rpow] at hr
  rw [measureReal_compl hA, probReal_univ]
  have hp : μ.real A ≤ 1 := by
    simp
  exact (power_gain measureReal_nonneg hp hθ).trans
    (mul_le_mul_of_nonneg_left ((sub_le_sub hr le_rfl).trans
      (le_measureReal_sdiff (μ := μ) (s₁ := U) (s₂ := A))) (by norm_num))

/-- Diameter bound for the inverse Cheeger constant, including dimension one. -/
theorem inverseCheeger_of_diameter [BorelSpace F] {μ : Measure F} [IsProbabilityMeasure μ]
    (hlc : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ)
    {K : Set F} (hK : MeasurableSet K) (hm : μ K = 1)
    {D : ℝ} (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    InverseCheegerLE μ (4 * D) := by
  intro A hA
  rw [← ENNReal.div_le_iff' (by positivity) ENNReal.ofReal_ne_top]
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < 2 * D by positivity))] with ε hε hsmall
  change 0 < ε at hε
  change ε < 2 * D at hsmall
  have h := thickening_gain hlc hK hm hd hA (θ := ε / (2 * D)) (ε := ε)
    (by positivity) ((div_lt_one (by positivity)).mpr hsmall)
    (by field_simp; linarith)
  have hr : min (μ.real A) (μ.real Aᶜ) * ε ≤
      4 * D * μ.real (Metric.thickening ε A \ A) := by
    field_simp at h
    linarith
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.div_le_iff' (by positivity) ENNReal.ofReal_ne_top]
  have hn : 0 ≤ min (μ.real A) (μ.real Aᶜ) := le_min measureReal_nonneg measureReal_nonneg
  have hbound := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_mul (show 0 < 4 * D by positivity).le,
    ENNReal.ofReal_min] at hbound
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hbound

end Cheeger

section CheegerMap

variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
  [MeasurableSpace F] [MeasurableSpace G] [BorelSpace F] [BorelSpace G]
  {μ : Measure F} {D L : ℝ}

omit [BorelSpace F] in
/-- A Lipschitz image expands the inverse Cheeger constant by at most its
Lipschitz factor. The limit uses radii ε/L in the domain. -/
theorem InverseCheegerLE.map (h : InverseCheegerLE μ D) {f : F → G}
    (hf : Measurable f) (hL : 0 < L) (hd : ∀ x y, dist (f x) (f y) ≤ L * dist x y) :
    InverseCheegerLE (μ.map f) (D * L) := by
  intro A hA
  have ht : Tendsto (fun r : ℝ => r / L) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.div_const L
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_pos hr hL
  have hs (r : ℝ) :
      Metric.thickening (r / L) (f ⁻¹' A) \ (f ⁻¹' A) ⊆
        f ⁻¹' (Metric.thickening r A \ A) := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    exact ⟨Metric.mem_thickening_iff.mpr
      ⟨f y, hy, (hd x y).trans_lt ((lt_div_iff₀' hL).mp hxy)⟩, hx'⟩
  have hb : outerBoundaryMass μ (f ⁻¹' A) ≤
      ENNReal.ofReal L * outerBoundaryMass (μ.map f) A := by
    unfold outerBoundaryMass
    rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine (ht.liminf_le_liminf_comp (u := fun r : ℝ =>
      μ (Metric.thickening r (f ⁻¹' A) \ f ⁻¹' A) / ENNReal.ofReal r)).trans ?_
    refine liminf_le_liminf ?_
    filter_upwards with r
    simp only [Function.comp_apply, Measure.map_apply hf
        (Metric.isOpen_thickening.measurableSet.diff hA), ENNReal.ofReal_div_of_pos hL]
    rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
      (Or.inl (ENNReal.ofReal_pos.mpr hL).ne'), div_eq_mul_inv, div_eq_mul_inv,
      mul_left_comm]
    exact mul_le_mul_right (mul_le_mul_left (measure_mono (hs r)) _) _
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA.compl, preimage_compl,
    ENNReal.ofReal_mul' hL.le, mul_assoc]
  exact (h _ (hf hA)).trans (mul_le_mul_right hb _)

variable [NormedSpace ℝ F]

/-- Undo the isotropic dilation. The inverse Cheeger scale is multiplied by
the standard deviation. -/
theorem InverseCheegerLE.of_div_scale (hL : 0 < L)
    (h : InverseCheegerLE (μ.map (fun x => L⁻¹ • x)) D) :
    InverseCheegerLE μ (D * L) := by
  have hm (a : ℝ) : Measurable fun x : F => a • x := by fun_prop
  have h' := h.map (hm L) hL (by
    intro x y
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    exact le_rfl)
  rwa [Measure.map_map (hm L) (hm _), show (fun x : F => L • x) ∘ (fun x => L⁻¹ • x) = id by
    funext x
    simp [smul_smul, hL.ne'], Measure.map_id] at h'

end CheegerMap

/-- A direct estimate for every size. For k = 2 it gives the one-dimensional case
without the logarithmic isoperimetric input. -/
theorem bodyUniform_inverseCheeger {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    InverseCheegerLE (bodyUniform k a) (4 * Real.sqrt (2 * k * a ^ 2)) := by
  have := bodyUniform_prob hk ha
  refine inverseCheeger_of_diameter (fun _ h₀ h₁ => bodyUniform_hasPrekopaLeindler h₀ h₁)
    (closed_body k a).measurableSet ?_ (by positivity)
    (fun _ hx _ hy => Real.le_sqrt_of_sq_le (body_dist_sq_le hx hy))
  rw [← bodyUniform_support hk ha]
  exact (mem_ae_iff_prob_eq_one Measure.isClosed_support.measurableSet).mp Measure.support_mem_ae

/-- The same bound on the intrinsic space used for isotropic rescaling. -/
theorem relativeUniform_inverseCheeger {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    InverseCheegerLE (relativeUniform k a) (4 * Real.sqrt (2 * k * a ^ 2)) := by
  have := relativeUniform_prob hk ha
  have hK := (compact_relativeBody k a).isClosed.measurableSet
  refine inverseCheeger_of_diameter (fun _ h₀ h₁ => relativeUniform_hasPrekopaLeindler h₀ h₁)
    hK ?_ (by positivity) ?_
  · rw [relativeUniform, smul_apply, smul_eq_mul, Measure.restrict_apply hK,
      inter_self]
    exact ENNReal.inv_mul_cancel (relative_volume_pos hk ha).ne' (relative_volume_lt_top k a).ne
  · intro x hx y hy
    have hd := body_dist_sq_le (x := translate a x) (y := translate a y) hx hy
    rw [translate, translate, dist_add_left] at hd
    exact Real.le_sqrt_of_sq_le hd

/-- The Klartag-type input for ticket 12 in outer Minkowski boundary form.
The constant is universal and the dimension is that of the isotropic law. -/
def IsotropicCheegerBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      (μ : Measure F) [IsProbabilityMeasure μ],
      (∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) →
      IsIsotropicLaw μ → 2 ≤ Module.finrank ℝ F →
      InverseCheegerLE μ (C * Real.sqrt (Real.log (Module.finrank ℝ F)))

/-- Candidate upper bounds, common to every isotropic log-concave law of dimension n.
Using all admissible constants avoids assuming that an extremizing law exists. -/
def CheegerAdmissible (n : ℕ) (R : ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [IsProbabilityMeasure μ],
    (∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) →
    IsIsotropicLaw μ → Module.finrank ℝ F = n → InverseCheegerLE μ R

section WeakVariance

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {μ : Measure F}

omit [BorelSpace F] in
/-- Parseval and identity covariance give the exact radial second moment. -/
theorem IsIsotropicLaw.radial_secondMoment (h : IsIsotropicLaw μ) :
    Integrable (fun x => ‖x‖ ^ 2) μ ∧
    (∫ x, ‖x‖ ^ 2 ∂μ) = (Module.finrank ℝ F : ℝ) := by
  let e := stdOrthonormalBasis ℝ F
  have he : (fun x : F => ‖x‖ ^ 2) = fun x => ∑ i, ⟪e i, x⟫ ^ 2 := by
    funext x
    simpa [Real.norm_eq_abs] using (e.sum_sq_norm_inner_right x).symm
  have hi (i) : Integrable (fun x => ⟪e i, x⟫ ^ 2) μ := (h (e i)).1.integrable_sq
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hm (i) : (∫ x, ⟪e i, x⟫ ^ 2 ∂μ) = 1 := by
    rw [(h (e i)).2.2, e.orthonormal.1 i, one_pow]
  simp [hm]

/-- A bound on the variance of every 1-Lipschitz observable, expressed using
a choice of center. Integrability is part of the assertion. -/
def LipschitzVarianceLE (μ : Measure F) (v : ℝ) : Prop :=
  ∀ f : F → ℝ, LipschitzWith 1 f → ∃ a : ℝ,
    Integrable (fun x => (f x - a) ^ 2) μ ∧ (∫ x, (f x - a) ^ 2 ∂μ) ≤ v

theorem IsIsotropicLaw.lipschitzVarianceLE (h : IsIsotropicLaw μ) :
    LipschitzVarianceLE μ (Module.finrank ℝ F) := by
  intro f hf
  obtain ⟨hi, he⟩ := h.radial_secondMoment
  have hb (x : F) : (f x - f 0) ^ 2 ≤ ‖x‖ ^ 2 := by
    have hd : |f x - f 0| ≤ ‖x‖ := by
      simpa [Real.dist_eq] using hf.dist_le_mul x 0
    simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hj : Integrable (fun x => (f x - f 0) ^ 2) μ := by
    refine hi.mono' ((hf.continuous.sub continuous_const).pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg] using hb x
  exact ⟨f 0, hj, (integral_mono hj hi hb).trans_eq he⟩

end WeakVariance

section LogConcaveMoments

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F}

/-- Compact-set log-concavity follows by testing Prékopa–Leindler on indicators. -/
theorem compact_interpolation_le
    (hlc : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ)
    (A B : Set F) (ha : IsCompact A) (hb : IsCompact B)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    μ A ^ t * μ B ^ (1 - t) ≤
      μ {z | ∃ x ∈ A, ∃ y ∈ B, z = t • x + (1 - t) • y} := by
  let S := {z | ∃ x ∈ A, ∃ y ∈ B, z = t • x + (1 - t) • y}
  have hs : MeasurableSet S := by
    have he : S = (fun p : F × F => t • p.1 + (1 - t) • p.2) '' (A ×ˢ B) := by
      ext z
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
    rw [he]
    exact ((ha.prod hb).image (by fun_prop)).measurableSet
  rw [mul_comm]
  exact measure_interpolation_le (hlc ht.le ht'.le) ht ht' hb.measurableSet ha.measurableSet hs
    (fun y hy x hx => ⟨x, hx, y, hy, add_comm _ _⟩)

omit [BorelSpace F] in
/-- Polarization of the directional second moments. -/
theorem IsIsotropicLaw.integral_inner_mul_inner (h : IsIsotropicLaw μ) (u v : F) :
    (∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂μ) = ⟪u, v⟫ := by
  have hi : Integrable (fun x => ⟪u, x⟫ * ⟪v, x⟫) μ :=
    (h u).1.integrable_mul (h v).1
  have he (x : F) : ⟪u + v, x⟫ ^ 2 = ⟪u, x⟫ ^ 2 + 2 * (⟪u, x⟫ * ⟪v, x⟫) + ⟪v, x⟫ ^ 2 := by
    rw [inner_add_left]
    ring
  have hp := (h (u + v)).2.2
  simp_rw [he] at hp
  have hsum : Integrable (fun x => ⟪u, x⟫ ^ 2 + 2 * (⟪u, x⟫ * ⟪v, x⟫)) μ :=
    (h u).1.integrable_sq.add (hi.const_mul 2)
  rw [integral_add hsum (h v).1.integrable_sq,
    integral_add (h u).1.integrable_sq (hi.const_mul 2), integral_const_mul,
    (h u).2.2, (h v).2.2, norm_add_sq_real] at hp
  linarith

variable [FiniteDimensional ℝ F]

theorem IsIsotropicLaw.memLp_id (h : IsIsotropicLaw μ) : MemLp id 2 μ :=
  (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
    h.radial_secondMoment.1

theorem IsIsotropicLaw.mean_zero [IsFiniteMeasure μ] (h : IsIsotropicLaw μ) :
    (∫ x, x ∂μ) = 0 :=
  integral_eq_zero_of_forall_integral_inner_eq_zero ℝ id
    (h.memLp_id.integrable (by norm_num)) (fun u => (h u).2.1)

end LogConcaveMoments

/-- A dimension-independent estimate implies the logarithmic one for all n ≥ 2.
The logarithm in the denominator is evaluated only at 2. -/
theorem isotropicCheegerBound_of_uniform
    {D : ℝ} (hD : 0 < D) (hall : ∀ n : ℕ, CheegerAdmissible n D) :
    IsotropicCheegerBound := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨D / Real.sqrt (Real.log 2), by positivity, ?_⟩
  intro F _ _ _ _ _ μ _ hlc hiso hn
  have hl' := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ Module.finrank ℝ F by exact_mod_cast hn)
  have hb : D ≤ D / Real.sqrt (Real.log 2) * Real.sqrt (Real.log (Module.finrank ℝ F)) :=
    calc
      D = D / Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) :=
        (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl') (by positivity)
  intro A hA
  exact (hall _ F μ hlc hiso rfl A hA).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)

/-- Subtracting the original mass agrees with measuring the added shell. -/
theorem outerBoundaryMass_eq_liminf_sub {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] {μ : Measure F} [IsFiniteMeasure μ]
    {A : Set F} (hA : MeasurableSet A) :
    outerBoundaryMass μ A = liminf (fun r : ℝ =>
      (μ (Metric.thickening r A) - μ A) / ENNReal.ofReal r) (𝓝[>] 0) := by
  apply liminf_congr
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [measure_sdiff (Metric.self_subset_thickening (show 0 < r from hr) A)
    hA.nullMeasurableSet (measure_ne_top μ A)]

/-- The Milman comparison needed for both the initial bound and localization.
The squared inverse Cheeger constant is bounded by B times the weak variance. -/
def WeakVarianceComparison (B : ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [IsProbabilityMeasure μ],
    (∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) →
    IsIsotropicLaw μ → ∀ v : ℝ, 0 ≤ v → LipschitzVarianceLE μ v →
    InverseCheegerLE μ (Real.sqrt (B * v))

/-- Separation at mass one quarter, expressed via distance to the first set. -/
def QuarterSeparationLE {F : Type*} [MetricSpace F] [MeasurableSpace F]
    (μ : Measure F) (r : ℝ) : Prop :=
  ∀ A D : Set F, MeasurableSet A → MeasurableSet D →
    1 / 4 ≤ μ.real A → 1 / 4 ≤ μ.real D →
    ∀ d : ℝ, (∀ x ∈ D, d ≤ Metric.infDist x A) → d ≤ r

/-- A distance observable detects any two separated sets of mass at least 1/4. -/
theorem LipschitzVarianceLE.quarterSeparation {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F]
    {μ : Measure F} [IsProbabilityMeasure μ] {v : ℝ} (h : LipschitzVarianceLE μ v)
    (hv : 0 ≤ v) : QuarterSeparationLE μ (4 * Real.sqrt v) := by
  intro A D hA hD hp hq d hd
  obtain ⟨a, hi, hu⟩ := h _ (Metric.lipschitz_infDist_pt A)
  have bound (S : Set F) (hs : MeasurableSet S) (hm : 1 / 4 ≤ μ.real S)
      (b : ℝ) (hb : ∀ x ∈ S, b ^ 2 ≤ (Metric.infDist x A - a) ^ 2) :
      b ≤ 2 * Real.sqrt v := by
    have hle : S.indicator (fun _ => b ^ 2) ≤ fun x => (Metric.infDist x A - a) ^ 2 := by
      intro x
      by_cases hx : x ∈ S
      · simpa [hx] using hb x hx
      · simp [hx, sq_nonneg]
    have hint := (integral_mono ((integrable_const _).indicator hs) hi hle).trans hu
    rw [integral_indicator_const _ hs, smul_eq_mul] at hint
    have hsq := (mul_le_mul_of_nonneg_right hm (sq_nonneg b)).trans hint
    nlinarith [Real.sq_sqrt hv, Real.sqrt_nonneg v]
  have ha := bound A hA hp a (fun x hx => by simp [Metric.infDist_zero_of_mem hx])
  by_cases hda : d ≤ a
  · linarith [Real.sqrt_nonneg v]
  have hb := bound D hD hq (d - a) (fun x hx =>
    pow_le_pow_left₀ (by linarith) (by linarith [hd x hx]) 2)
  linarith

/-- It suffices to compare inverse Cheeger with separation at one fixed mass. -/
theorem weakVarianceComparison_of_quarterSeparation {K : ℝ} (hK : 0 < K)
    (hsep : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      (μ : Measure F) [IsProbabilityMeasure μ],
      (∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) →
      IsIsotropicLaw μ → ∀ r : ℝ, 0 ≤ r → QuarterSeparationLE μ r →
      InverseCheegerLE μ (K * r)) :
    WeakVarianceComparison ((K * 4) ^ 2) := by
  intro F _ _ _ _ _ μ _ hlc hiso v hv h
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ K * 4), mul_assoc]
  exact hsep F μ hlc hiso _ (by positivity) (h.quarterSeparation hv)

theorem WeakVarianceComparison.initial {B : ℝ} (h : WeakVarianceComparison B) (n : ℕ) :
    CheegerAdmissible n (Real.sqrt (B * n)) := by
  intro F _ _ _ _ _ μ _ hlc hiso hd
  subst n
  exact h F μ hlc hiso _ (Nat.cast_nonneg _) hiso.lipschitzVarianceLE

/-- The algebraic step of Klartag (3.16)–(3.18). At localization time
`c / (R² log n)`, the two estimates give a bound linear in R for the square
of the new Cheeger constant. -/
theorem localization_gain {n : ℕ} (hn : 2 ≤ n) {c R M B : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hB : 0 ≤ B)
    {t v : ℝ} (ht : t = c / (R ^ 2 * Real.log n))
    (hcov : v ≤ M) (htransfer : CheegerAdmissible n (Real.sqrt (B * v / Real.sqrt t))) :
    CheegerAdmissible n (Real.sqrt ((B * M / Real.sqrt c) * R * Real.sqrt (Real.log n))) := by
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs : Real.sqrt t = Real.sqrt c / (R * Real.sqrt (Real.log n)) := by
    rw [ht, Real.sqrt_div hc.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]
  have hle : B * v / Real.sqrt t ≤ B * M / Real.sqrt c * R * Real.sqrt (Real.log n) := by
    rw [hs, div_div_eq_mul_div]
    calc
      _ ≤ B * M * (R * Real.sqrt (Real.log n)) / Real.sqrt c := by gcongr
      _ = _ := by ring
  intro F _ _ _ _ _ μ _ hlog hiso hdim A hA
  exact (htransfer F μ hlog hiso hdim A hA).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle)) _)

/-- A finite initial bound in each dimension and a uniform improvement at every
admissible radius imply the logarithmic estimate. The infimum may be zero. -/
theorem isotropicCheegerBound_of_improvement
    (hfinite : ∀ n ≥ 2, ∃ R : ℝ, 0 < R ∧ CheegerAdmissible n R)
    {K : ℝ} (hK : 0 < K)
    (himprove : ∀ n ≥ 2, ∀ R : ℝ, 0 < R → CheegerAdmissible n R →
      CheegerAdmissible n (Real.sqrt (K * R * Real.sqrt (Real.log n)))) :
    IsotropicCheegerBound := by
  refine ⟨2 * K, by positivity, ?_⟩
  intro F _ _ _ _ _ μ _ hlog hiso hn
  let n := Module.finrank ℝ F
  let S := {R : ℝ | 0 < R ∧ CheegerAdmissible n R}
  let L := K * Real.sqrt (Real.log n)
  have hlogn : 0 < Real.log n := Real.log_pos (by
    exact_mod_cast (show 1 < n from lt_of_lt_of_le one_lt_two hn))
  have hL : 0 < L := by unfold L; positivity
  have hne : S.Nonempty := hfinite n hn
  have hb : BddBelow S := ⟨0, fun _ h => h.1.le⟩
  have hinf : sInf S ≤ 2 * L := by
    by_contra! h
    obtain ⟨R, hR, hlt⟩ := exists_lt_of_csInf_lt hne
      (show sInf S < 2 * sInf S by linarith)
    have hp : 0 < R := hR.1
    have hnew : Real.sqrt (K * R * Real.sqrt (Real.log n)) ∈ S :=
      ⟨by positivity, himprove n hn R hp hR.2⟩
    have hsmall : Real.sqrt (K * R * Real.sqrt (Real.log n)) < sInf S := by
      apply (Real.sqrt_lt (by positivity : 0 ≤ K * R * Real.sqrt (Real.log n))
        (by linarith : 0 ≤ sInf S)).mpr
      rw [show K * R * Real.sqrt (Real.log n) = L * R by unfold L; ring]
      nlinarith [mul_lt_mul_of_pos_left hlt hL]
    exact hsmall.not_ge (csInf_le hb hnew)
  obtain ⟨R, hR, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < 4 * L by linarith)
  have hle : Real.sqrt (K * R * Real.sqrt (Real.log n)) ≤ 2 * K * Real.sqrt (Real.log n) := by
    rw [show K * R * Real.sqrt (Real.log n) = L * R by unfold L; ring, mul_assoc (2 : ℝ) K]
    change Real.sqrt (L * R) ≤ 2 * L
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_lt_mul_of_pos_left hlt hL]⟩
  intro A hA
  exact (himprove n hn R hR.1 hR.2 F μ hlog hiso rfl A hA).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _)

/-- Conditional reduction of the logarithmic estimate to a finite initial bound,
a uniform bound on the localization statistic, and transfer at the same time.
The statistic V is indexed by dimension and time. The application must supply
both estimates for the same V and universal positive constants. -/
theorem isotropicCheegerBound_of_localization
    (hfinite : ∀ n ≥ 2, ∃ R : ℝ, 0 < R ∧ CheegerAdmissible n R)
    (V : ℕ → ℝ → ℝ) {c M B : ℝ} (hc : 0 < c) (hM : 0 < M) (hB : 0 < B)
    (hcov : ∀ n ≥ 2, ∀ R : ℝ, 0 < R → CheegerAdmissible n R →
      V n (c / (R ^ 2 * Real.log n)) ≤ M)
    (htransfer : ∀ n ≥ 2, ∀ R : ℝ, 0 < R → CheegerAdmissible n R →
      ∀ t : ℝ, 0 < t → t ≤ c / (R ^ 2 * Real.log n) →
      CheegerAdmissible n (Real.sqrt (B * V n t / Real.sqrt t))) :
    IsotropicCheegerBound := by
  refine isotropicCheegerBound_of_improvement hfinite
    (K := B * M / Real.sqrt c) (by positivity) ?_
  intro n hn R hR hadm
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact localization_gain hn hc hR hB.le rfl (hcov n hn R hR hadm)
    (htransfer n hn R hR hadm _ (by positivity) le_rfl)

/-- Use the same weak-variance comparison before and after the localization
estimate. The transfer hypothesis now concerns only Lipschitz observables. -/
theorem isotropicCheegerBound_of_weakVariance
    {B c M : ℝ} (hB : 0 < B) (hc : 0 < c) (hM : 0 < M)
    (hcompare : WeakVarianceComparison B) (V : ℕ → ℝ → ℝ)
    (hcov : ∀ n ≥ 2, ∀ R : ℝ, 0 < R → CheegerAdmissible n R →
      V n (c / (R ^ 2 * Real.log n)) ≤ M)
    (htransfer : ∀ n ≥ 2, ∀ R : ℝ, 0 < R → CheegerAdmissible n R →
      ∀ t : ℝ, 0 < t → t ≤ c / (R ^ 2 * Real.log n) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
        (μ : Measure F) [IsProbabilityMeasure μ],
        (∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) →
        IsIsotropicLaw μ → Module.finrank ℝ F = n →
        LipschitzVarianceLE μ (V n t / Real.sqrt t)) :
    IsotropicCheegerBound := by
  refine isotropicCheegerBound_of_localization ?_ V hc hM hB hcov ?_
  · intro n hn
    have hn' : 0 < n := by omega
    exact ⟨_, Real.sqrt_pos_of_pos (mul_pos hB (by exact_mod_cast hn')), hcompare.initial n⟩
  intro n hn R hR hadm t ht htime F _ _ _ _ _ μ _ hlc hiso hd
  have hv := htransfer n hn R hR hadm t ht htime F μ hlc hiso hd
  have hnonneg : 0 ≤ V n t / Real.sqrt t := by
    obtain ⟨a, _, ha⟩ := hv (fun _ => 0) (by intro x y; simp)
    exact (integral_nonneg fun _ => sq_nonneg _).trans ha
  rw [mul_div_assoc]
  exact hcompare F μ hlc hiso _ hnonneg hv

/-- Apply the independent Cheeger input to an isotropic linear rescaling of the
intrinsic uniform law. Its dimension is `d k`. -/
theorem isotropic_relativeUniform_cheeger (hKlartag : IsotropicCheegerBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (a : ℝ) (T : V k →L[ℝ] V k),
      0 < k → 0 < a → 2 ≤ d k →
      IsIsotropicLaw ((relativeUniform k a).map T) →
      InverseCheegerLE ((relativeUniform k a).map T) (C * Real.sqrt (Real.log (d k))) := by
  obtain ⟨C, hC, h⟩ := hKlartag
  refine ⟨C, hC, fun k a T hk ha hd hIso => ?_⟩
  have : IsProbabilityMeasure (relativeUniform k a) := relativeUniform_prob hk ha
  have : IsProbabilityMeasure ((relativeUniform k a).map T) := inferInstance
  have hlc {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
      ((relativeUniform k a).map T).HasPrekopaLeindler θ :=
    (relativeUniform_hasPrekopaLeindler h₀ h₁).map T
      ⟨T.continuous.measurable, rfl⟩ (fun x y => by simp)
  have hd' : 2 ≤ Module.finrank ℝ (V k) := by simpa only [finrank_V] using hd
  simpa only [finrank_V] using h (V k) _ (fun _ h₀ h₁ => hlc h₀ h₁) hIso hd'

end BirkhoffMix
