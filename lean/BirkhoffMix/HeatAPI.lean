module
public import BirkhoffMix.Body
public import BirkhoffMix.Distance
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology NNReal InnerProductSpace

set_option backward.isDefEq.respectTransparency false

namespace BirkhoffMix

variable {k : ℕ} {a b : ℝ}

/-- Heat kernels in centered affine coordinates, with nonnegative time. -/
abbrev HeatKernel (k : ℕ) := ℝ≥0 → Kernel (V k) (V k)

/-- The spatial test class has no restriction on boundary traces. -/
def SmoothGradient (f : V k → ℝ) (g : V k → V k) : Prop :=
  Continuous g ∧ ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x

/-- Graph closure of continuously differentiable functions in the intrinsic
normalized volume, representing a function and its weak gradient. -/
def HeatSobolev (a : ℝ) (f : V k → ℝ) (g : V k → V k) : Prop :=
  MemLp f 2 (relativeUniform k a) ∧ MemLp g 2 (relativeUniform k a) ∧
  ∃ (fs : ℕ → V k → ℝ) (gs : ℕ → V k → V k),
    (∀ n, SmoothGradient (fs n) (gs n)) ∧
    Tendsto (fun n => eLpNorm (fs n - f) 2 (relativeUniform k a)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (gs n - g) 2 (relativeUniform k a)) atTop (𝓝 0)

/-- A spatially weak Neumann heat equation, with scalar time derivatives
at positive times and the initial trace at zero. The generator is Δ. -/
structure WeakNeumann (a : ℝ) (f : V k → ℝ) (u : ℝ → V k → ℝ) : Prop where
  initial : EqOn (u 0) f (relativeBody k a)
  spatial : ∀ t ≥ 0, ContinuousOn (u t) (relativeBody k a)
  gradient : ∃ g : ℝ → V k → V k,
    (∀ t > 0, HeatSobolev a (u t) (g t)) ∧
    ∀ φ ψ, HeatSobolev a φ ψ →
      ContinuousOn (fun t => ∫ x, u t x * φ x ∂relativeUniform k a) (Ici 0) ∧
      ∀ t > 0, HasDerivAt (fun s => ∫ x, u s x * φ x ∂relativeUniform k a)
        (-(∫ x, ⟪g t x, ψ x⟫_ℝ ∂relativeUniform k a)) t

/-- X2 supplies a conservative semigroup whose action has this continuous
weak Neumann representative, including for boundary initial points. -/
structure NeumannSpec (k : ℕ) (a : ℝ) (P : HeatKernel k) : Prop where
  markov : ∀ t, IsMarkovKernel (P t)
  zero : ∀ x ∈ relativeBody k a, P 0 x = Measure.dirac x
  supported : ∀ t x, x ∈ relativeBody k a → P t x (relativeBody k a)ᶜ = 0
  semigroup : ∀ s t x, x ∈ relativeBody k a → P (s + t) x = (P t ∘ₖ P s) x
  weak : ∀ f : (BoundedContinuousFunction (V k) ℝ), WeakNeumann a f
    (fun t x => ∫ y, f y ∂P t.toNNReal x)

/-- The analytic uniqueness input for the continuous representative of the
weak Neumann equation. -/
def NeumannUnique (k : ℕ) (a : ℝ) : Prop :=
  ∀ (f : BoundedContinuousFunction (V k) ℝ) (u v : ℝ → V k → ℝ), WeakNeumann a f u →
    WeakNeumann a f v → ∀ t ≥ 0, EqOn (u t) (v t) (relativeBody k a)

variable {e : V k ≃L[ℝ] V k} {r : ℝ}

private def pullGradient (e : V k ≃L[ℝ] V k) (r : ℝ) (g : V k → V k) :
    V k → V k := fun x => r ^ 2 • e.symm (g (e x))

private theorem pull_inner
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ) (v w : V k) :
    ⟪r ^ 2 • e.symm v, w⟫_ℝ = ⟪v, e w⟫_ℝ := by
  calc
    _ = r ^ 2 * ⟪e.symm v, w⟫_ℝ := real_inner_smul_left (e.symm v) w (r ^ 2)
    _ = _ := by rw [← he, e.apply_symm_apply]

private theorem SmoothGradient.pull {f : V k → ℝ} {g : V k → V k}
    (hf : SmoothGradient f g)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ) :
    SmoothGradient (f ∘ e) (pullGradient e r g) := by
  refine ⟨(e.symm.continuous.comp (hf.1.comp e.continuous)).const_smul (r ^ 2),
    fun x => ?_⟩
  convert (hf.2 (e x)).comp x e.toContinuousLinearMap.hasFDerivAt using 1
  ext v
  exact pull_inner he _ _

private theorem similarity_norm (hr : 0 < r)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ) (x : V k) :
    ‖e x‖ = r * ‖x‖ := by
  have h := he x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at h
  nlinarith [norm_nonneg (e x), mul_nonneg hr.le (norm_nonneg x)]

private theorem norm_pull (hr : 0 < r)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ) (v : V k) :
    ‖r ^ 2 • e.symm v‖ = r * ‖v‖ := by
  have h := similarity_norm hr he (e.symm v)
  rw [e.apply_symm_apply] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), h]
  ring

private theorem HeatSobolev.pull {f : V k → ℝ} {g : V k → V k}
    (hf : HeatSobolev b f g) (hr : 0 < r)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ)
    (hm : MeasurePreserving e (relativeUniform k a) (relativeUniform k b)) :
    HeatSobolev a (f ∘ e) (pullGradient e r g) := by
  obtain ⟨hf, hg, fs, gs, hs, hfs, hgs⟩ := hf
  have eNorm {F : Type} [NormedAddCommGroup F] {h : V k → F}
      (hh : AEStronglyMeasurable h (relativeUniform k b)) :
      eLpNorm (h ∘ e) 2 (relativeUniform k a) = eLpNorm h 2 (relativeUniform k b) := by
    rw [← hm.map_eq] at hh
    rw [← eLpNorm_map_measure hh hm.measurable.aemeasurable, hm.map_eq]
  have gNorm (h : V k → V k) (hh : AEStronglyMeasurable h (relativeUniform k b)) :
      eLpNorm (pullGradient e r h) 2 (relativeUniform k a) =
        eLpNorm h 2 (relativeUniform k b) * ENNReal.ofReal r := by
    calc
      _ = eLpNorm (r • (h ∘ (e : V k → V k))) 2 (relativeUniform k a) := by
        have hh' := (hm.map_eq.symm ▸ hh : AEStronglyMeasurable h
          ((relativeUniform k a).map e)).comp_aemeasurable hm.measurable.aemeasurable
        refine eLpNorm_congr_norm_ae
          ((e.symm.continuous.comp_aestronglyMeasurable hh').const_smul (r ^ 2))
          (hh'.const_smul r) ?_
        exact Eventually.of_forall (fun x => by
          change ‖r ^ 2 • e.symm (h (e x))‖ = ‖r • h (e x)‖
          rw [norm_pull hr he, norm_smul, Real.norm_eq_abs, abs_of_pos hr])
      _ = _ := by rw [eLpNorm_const_smul r (h ∘ e), eNorm hh, Real.eNorm_eq_ofReal hr.le, mul_comm]
  refine ⟨hf.comp_measurePreserving hm, ?_, fun n => fs n ∘ e,
    fun n => pullGradient e r (gs n), fun n => (hs n).pull he, ?_, ?_⟩
  · apply (memLp_congr_norm
      ((e.symm.continuous.comp_aestronglyMeasurable
        (MemLp.aestronglyMeasurable (hg.comp_measurePreserving hm))).const_smul (r ^ 2))
      (MemLp.aestronglyMeasurable ((hg.comp_measurePreserving hm).const_smul r))
      (Eventually.of_forall fun x => by
        simp [norm_pull hr he, norm_smul, Real.norm_eq_abs, abs_of_pos hr])).mpr
    exact (hg.comp_measurePreserving hm).const_smul r
  · convert hfs using 1
    ext n
    have hc : Continuous (fs n) := continuous_iff_continuousAt.mpr
      fun x => ((hs n).2 x).continuousAt
    exact eNorm (hc.aestronglyMeasurable.sub (MemLp.aestronglyMeasurable hf))
  · have h := ((ENNReal.continuous_mul_const
        (a := ENNReal.ofReal r) ENNReal.ofReal_ne_top).tendsto 0).comp hgs
    rw [zero_mul] at h
    convert h using 1
    ext n
    rw [show pullGradient e r (gs n) - pullGradient e r g =
        pullGradient e r (gs n - g) by
          ext x
          simp [pullGradient, map_sub, smul_sub]]
    exact gNorm _ ((hs n).1.aestronglyMeasurable.sub (MemLp.aestronglyMeasurable hg))

private theorem inverse_inner (hr : 0 < r)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ) (x y : V k) :
    ⟪e.symm x, e.symm y⟫_ℝ = r⁻¹ ^ 2 * ⟪x, y⟫_ℝ := by
  have h := he (e.symm x) (e.symm y)
  simp only [e.apply_symm_apply] at h
  rw [h]
  field_simp

private theorem WeakNeumann.pull {f : V k → ℝ} {u : ℝ → V k → ℝ}
    (hu : WeakNeumann b f u) (hr : 0 < r)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ)
    (hbody : e ⁻¹' relativeBody k b = relativeBody k a)
    (hm : MeasurePreserving e (relativeUniform k a) (relativeUniform k b)) :
    WeakNeumann a (f ∘ e) (fun t x => u (r ^ 2 * t) (e x)) := by
  have maps : MapsTo e (relativeBody k a) (relativeBody k b) :=
    fun x hx => show x ∈ e ⁻¹' relativeBody k b from hbody.symm ▸ hx
  refine ⟨fun x hx => ?_, fun t ht => (hu.spatial _ (mul_nonneg (sq_nonneg r) ht)).comp e.continuous.continuousOn
      maps, ?_⟩
  · simpa using hu.initial (maps hx)
  obtain ⟨g, hg, hweak⟩ := hu.gradient
  refine ⟨fun t => pullGradient e r (g (r ^ 2 * t)), fun t ht => ?_, fun φ ψ hφ => ?_⟩
  · exact (hg _ (mul_pos (sq_pos_of_pos hr) ht)).pull hr he hm
  let φ' := φ ∘ e.symm
  let ψ' := pullGradient e.symm r⁻¹ ψ
  let em := e.toHomeomorph.toMeasurableEquiv
  have hemb : MeasurableEmbedding (e : V k → V k) := em.measurableEmbedding
  have hφ' : HeatSobolev b φ' ψ' :=
    hφ.pull (inv_pos.mpr hr) (inverse_inner hr he) (MeasurePreserving.symm em hm)
  have hchange (t : ℝ) :
      (∫ x, u (r ^ 2 * t) (e x) * φ x ∂relativeUniform k a) =
        ∫ y, u (r ^ 2 * t) y * φ' y ∂relativeUniform k b := by
    rw [← hm.map_eq, hemb.integral_map (fun y => u (r ^ 2 * t) y * φ' y)]
    simp [φ']
  simp only [hchange]
  have htime : Continuous (fun t : ℝ => r ^ 2 * t) := continuous_const.mul continuous_id
  refine ⟨(hweak φ' ψ' hφ').1.comp htime.continuousOn
    (fun t ht => mul_nonneg (sq_nonneg r) ht), fun t ht => ?_⟩
  have hh := (hweak φ' ψ' hφ').2 _ (mul_pos (sq_pos_of_pos hr) ht)
  have hder := hh.comp t ((hasDerivAt_id t).const_mul (r ^ 2))
  simp only [mul_one] at hder
  have hchangeG :
      (∫ x, ⟪pullGradient e r (g (r ^ 2 * t)) x, ψ x⟫_ℝ ∂relativeUniform k a) =
        r ^ 2 * ∫ y, ⟪g (r ^ 2 * t) y, ψ' y⟫_ℝ ∂relativeUniform k b := by
    rw [← integral_const_mul, ← hm.map_eq,
      hemb.integral_map (fun y => r ^ 2 * ⟪g (r ^ 2 * t) y, ψ' y⟫_ℝ)]
    apply integral_congr_ae
    filter_upwards with x
    rw [pullGradient, pull_inner he]
    simp only [ψ', pullGradient, e.symm_symm, e.symm_apply_apply, real_inner_smul_right]
    field_simp
  rw [hchangeG, ← mul_neg, mul_comm (r ^ 2)]
  exact hder

/-- A similarity transports every time marginal, including at boundary
starting points and at time zero. Its clock runs at the square of its scale. -/
theorem NeumannSpec.transport {P Q : HeatKernel k}
    (hP : NeumannSpec k a P) (hQ : NeumannSpec k b Q)
    (hu : NeumannUnique k a) (hr : 0 < r)
    (he : ∀ x y, ⟪e x, e y⟫_ℝ = r ^ 2 * ⟪x, y⟫_ℝ)
    (hbody : e ⁻¹' relativeBody k b = relativeBody k a)
    (hm : MeasurePreserving e (relativeUniform k a) (relativeUniform k b))
    (t : ℝ≥0) {x : V k} (hx : x ∈ relativeBody k a) :
    (P t x).map e = Q (Real.toNNReal (r ^ 2 * t)) (e x) := by
  have := hP.markov t
  have := hQ.markov (Real.toNNReal (r ^ 2 * t))
  have : IsProbabilityMeasure ((P t x).map e) := (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let fe := f.compContinuous ⟨e, e.continuous⟩
  have h := hu fe _ _ (hP.weak fe) ((hQ.weak f).pull hr he hbody hm)
    (t : ℝ) t.property hx
  rw [integral_map hm.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  simpa [fe] using h

private def heatScale (k : ℕ) (r : ℝ) (hr : 0 < r) : V k ≃L[ℝ] V k :=
  (LinearEquiv.smulOfNeZero ℝ (V k) r hr.ne').toContinuousLinearEquiv

private theorem scale_body (hr : 0 < r) :
    heatScale k r hr ⁻¹' relativeBody k (r * a) = relativeBody k a := by
  ext v
  rw [mem_preimage, mem_relativeBody, mem_relativeBody]
  apply forall_congr'
  intro p
  change 0 ≤ r * a / (k : ℝ) + r * v.val p ↔ _
  rw [mul_div_assoc, ← mul_add, mul_nonneg_iff_of_pos_left hr]

/-- Scaling margins by r scales physical time by r². -/
theorem NeumannSpec.rescale {P Q : HeatKernel k}
    (hP : NeumannSpec k a P) (hQ : NeumannSpec k (r * a) Q)
    (hu : NeumannUnique k a) (hk : 2 ≤ k) (ha : 0 < a) (hr : 0 < r)
    (t : ℝ≥0) {x : V k} (hx : x ∈ relativeBody k a) :
    (P t x).map (fun y => r • y) = Q (Real.toNNReal (r ^ 2 * t)) (r • x) := by
  let e := heatScale k r hr
  have hb : e ⁻¹' relativeBody k (r * a) = relativeBody k a := scale_body hr
  apply hP.transport hQ hu hr (e := e) _ hb
    ⟨e.continuous.measurable, map_relativeUniform (by omega) ha (mul_pos hr ha) e hb⟩ t hx
  intro v w
  change ⟪r • v, r • w⟫_ℝ = r ^ 2 * ⟪v, w⟫_ℝ
  calc
    _ = r * ⟪v, r • w⟫_ℝ := real_inner_smul_left v (r • w) r
    _ = r * (r * ⟪v, w⟫_ℝ) := congrArg (r * ·) (real_inner_smul_right v w r)
    _ = _ := by ring

private theorem permute_body (σ τ : Equiv.Perm (Fin k)) :
    (permuteV σ τ).toContinuousLinearEquiv ⁻¹' relativeBody k a = relativeBody k a := by
  ext v
  rw [mem_preimage, mem_relativeBody, mem_relativeBody]
  constructor
  · intro h
    rintro ⟨i,j⟩
    have h' : 0 ≤ a / k + v.val (σ (σ.symm i), τ (τ.symm j)) := h (σ.symm i, τ.symm j)
    simpa using h'
  · exact fun h p => h (σ p.1, τ p.2)

private theorem permuteV_inner (σ τ : Equiv.Perm (Fin k)) (v w : V k) :
    ⟪permuteV σ τ v, permuteV σ τ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  change ⟪permute σ τ v.val, permute σ τ w.val⟫_ℝ = ⟪v.val, w.val⟫_ℝ
  simp only [PiLp.inner_apply]
  exact Equiv.sum_comp (Equiv.prodCongr σ τ)
    (fun p => ⟪v.val p, w.val p⟫_ℝ)

/-- The kernel is equivariant under independent row and column permutations. -/
theorem NeumannSpec.permute {P : HeatKernel k}
    (hP : NeumannSpec k a P) (hu : NeumannUnique k a) (hk : 2 ≤ k) (ha : 0 < a)
    (σ τ : Equiv.Perm (Fin k)) (t : ℝ≥0) {x : V k} (hx : x ∈ relativeBody k a) :
    (P t x).map (permuteV σ τ) = P t (permuteV σ τ x) := by
  let e := (permuteV σ τ).toContinuousLinearEquiv
  have hb : e ⁻¹' relativeBody k a = relativeBody k a := permute_body σ τ
  have he (v w) : ⟪e v, e w⟫_ℝ = (1 : ℝ) ^ 2 * ⟪v, w⟫_ℝ := by
    simpa [e] using permuteV_inner σ τ v w
  simpa [e] using hP.transport hP hu one_pos he hb
    ⟨e.continuous.measurable, map_relativeUniform (by omega) ha ha e hb⟩ t hx

private theorem tv_map_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → B} (hf : Measurable f) : tv (μ.map f) (ν.map f) ≤ tv μ ν := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨ρ, hμ, hν, hmass⟩ := exists_common μ ν
  have h := tv_le_of_common (Measure.map_mono hμ hf) (Measure.map_mono hν hf)
  rw [measureReal_def, Measure.map_apply hf MeasurableSet.univ,
    preimage_univ, ← measureReal_def, hmass, sub_sub_cancel] at h
  exact h

/-- Total variation from normalized volume, in intrinsic coordinates. -/
def heatTV (P : HeatKernel k) (a : ℝ) (t : ℝ≥0) (x : V k) : ℝ :=
  tv (P t x) (relativeUniform k a)

theorem NeumannSpec.symmetricTV {P : HeatKernel k}
    (hP : NeumannSpec k a P) (hu : NeumannUnique k a) (hk : 2 ≤ k) (ha : 0 < a)
    (σ τ : Equiv.Perm (Fin k)) (t : ℝ≥0) {x : V k} (hx : x ∈ relativeBody k a) :
    heatTV P a t (permuteV σ τ x) = heatTV P a t x := by
  let e := (permuteV σ τ).toContinuousLinearEquiv
  have hb : e ⁻¹' relativeBody k a = relativeBody k a := permute_body σ τ
  have hμ := map_relativeUniform (by omega) ha ha e hb
  have hP' : (P t x).map e = P t (e x) := hP.permute hu hk ha σ τ t hx
  have := hP.markov t
  have := relativeUniform_prob (by omega : 0 < k) ha
  have hm := e.continuous.measurable
  have hmi := e.symm.continuous.measurable
  have hback (μ : Measure (V k)) : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map hmi hm]
    simp [Function.comp_def]
  apply le_antisymm
  · have h := tv_map_le (P t x) (relativeUniform k a) hm
    rw [hP', hμ] at h
    exact h
  · have hbackP : (P t (e x)).map e.symm = P t x := by rw [← hP', hback]
    have hbackμ : (relativeUniform k a).map e.symm = relativeUniform k a :=
      (congrArg (fun μ : Measure (V k) => μ.map e.symm) hμ.symm).trans (hback _)
    have h := tv_map_le (P t (e x)) (relativeUniform k a) hmi
    rw [hbackP, hbackμ] at h
    exact h

/-- The heat law in the original affine coordinates of Body k a. -/
def affineHeatLaw (P : HeatKernel k) (a : ℝ) (t : ℝ≥0) (x : V k) :
    Measure (E k) := (P t x).map (translate a)

theorem NeumannSpec.affine_rescale {P Q : HeatKernel k}
    (hP : NeumannSpec k a P) (hQ : NeumannSpec k (r * a) Q)
    (hu : NeumannUnique k a) (hk : 2 ≤ k) (ha : 0 < a) (hr : 0 < r)
    (t : ℝ≥0) {x : V k} (hx : x ∈ relativeBody k a) :
    (affineHeatLaw P a t x).map (fun y => r • y) =
      affineHeatLaw Q (r * a) (Real.toNNReal (r ^ 2 * t)) (r • x) := by
  have hs : Continuous (fun y : E k => r • y) := continuous_id.const_smul r
  have hv : Continuous (fun y : V k => r • y) := continuous_id.const_smul r
  rw [affineHeatLaw, affineHeatLaw, ← hP.rescale hQ hu hk ha hr t hx,
    Measure.map_map hs.measurable continuous_translate.measurable,
    Measure.map_map continuous_translate.measurable hv.measurable]
  congr 1
  funext v
  ext p
  change r * (a / (k : ℝ) + v.val p) = r * a / (k : ℝ) + r * v.val p
  ring

/-- The fixed-k discrete clock at dimensionless time s. -/
def heatWalkSteps (k n : ℕ) (s : ℝ≥0) : ℕ :=
  ⌊(n : ℝ)^2 * (d k : ℝ) * (s : ℝ) / k⌋₊

/-- Dilation on a common path space. -/
def dilatedHeatPath {Ω : Type*} (k : ℕ) (X : ℝ → Ω → E k) (v : ℝ) (ω : Ω) :
    E k := (k : ℝ) • X (v / (k : ℝ)^2) ω

theorem heat_clock_time (hk : 2 ≤ k) (s : ℝ) :
    ((k : ℝ) * s) / (k : ℝ)^2 = s / k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp

theorem heat_clock_path {Ω : Type*} (hk : 2 ≤ k) (X : ℝ → Ω → E k)
    (s : ℝ) (ω : Ω) :
    X (s / k) ω = (k : ℝ)⁻¹ • dilatedHeatPath k X ((k : ℝ) * s) ω := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp [dilatedHeatPath, heat_clock_time hk, smul_smul, hk']

/-- With separate constructions the clock comparison is an equality of laws. -/
theorem heat_clock_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (hk : 2 ≤ k) (μ : Measure Ω) (ν : Measure Ω')
    (X : ℝ → Ω → E k) (Y : ℝ → Ω' → E k) (s : ℝ)
    (hX : Measurable (X (s / k))) (hY : Measurable (Y ((k : ℝ) * s)))
    (hLaw : ν.map (Y ((k : ℝ) * s)) = μ.map (dilatedHeatPath k X ((k : ℝ) * s))) :
    μ.map (X (s / k)) = ν.map (fun ω => (k : ℝ)⁻¹ • Y ((k : ℝ) * s) ω) := by
  have hi : Measurable (fun y : E k => (k : ℝ)⁻¹ • y) :=
    (continuous_id.const_smul (k : ℝ)⁻¹).measurable
  have hD : Measurable (dilatedHeatPath k X ((k : ℝ) * s)) := by
    unfold dilatedHeatPath
    rw [heat_clock_time hk]
    exact hX.const_smul (k : ℝ)
  change μ.map (X (s / k)) = ν.map ((fun y : E k => (k : ℝ)⁻¹ • y) ∘ Y ((k : ℝ) * s))
  rw [← Measure.map_map hi hY, hLaw, Measure.map_map hi hD]
  congr 1
  exact funext (heat_clock_path hk X s)

theorem NeumannSpec.affine_dimensionless {P Q : HeatKernel k}
    (hP : NeumannSpec k 1 P) (hQ : NeumannSpec k (k : ℝ) Q)
    (hu : NeumannUnique k 1) (hk : 2 ≤ k) (s : ℝ≥0)
    {x : V k} (hx : x ∈ relativeBody k 1) :
    (affineHeatLaw P 1 (s / (k : ℝ≥0)) x).map (fun y => (k : ℝ) • y) =
      affineHeatLaw Q (k : ℝ) ((k : ℝ≥0) * s) ((k : ℝ) • x) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hQ' : NeumannSpec k ((k : ℝ) * 1) Q := by simpa using hQ
  have ht : Real.toNNReal ((k : ℝ)^2 * (↑(s / (k : ℝ≥0)) : ℝ)) =
      (k : ℝ≥0) * s := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _))]
    push_cast
    field_simp
  simpa only [ht, mul_one] using
    hP.affine_rescale hQ' hu hk one_pos hk' (s / (k : ℝ≥0)) hx

end BirkhoffMix
