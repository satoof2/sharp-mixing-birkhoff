module
import BirkhoffMix.Delmotte.Handoff
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import BirkhoffMix.Weak
public import BirkhoffMix.HeatAPI
public import BirkhoffMix.Neumann
import all BirkhoffMix.Neumann
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Filter MeasureTheory WalkCompact WalkWeak
open scoped Topology RealInnerProductSpace Classical
variable {k : ℕ} {N : ℕ → ℕ} {H J : ℝ → E k → E k → ℝ} {T : ℝ}

/-- Uniform convergence on embedded tables, including starting points on faces.
The time argument of the target is in heat units. -/
def UniformKernelLimit (k : ℕ) (h : ℝ → E k → E k → ℝ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc a b, ∀ x y : Table k n,
    |walkDensity ⌊(n : ℝ)^2*t⌋₊ x y - h (t / d k) (embed x) (embed y)| < ε

namespace Unique

theorem uniform_of_identification (hc : SubseqCompactOnPositiveSlabs k)
    (h : ℝ → E k → E k → ℝ)
    (hi : ∀ N H, KernelLimit k N H → ∀ t > 0, ∀ x ∈ Body k 1, ∀ y ∈ Body k 1,
      H t x y = h (t / d k) x y) {a b : ℝ} (ha : 0 < a) : UniformKernelLimit k h a b := by
  intro ε he
  by_contra hn
  have hf := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨M,hM,hm⟩ := hf
  obtain ⟨φ,hφ,H,hH⟩ := hc M hM
  obtain ⟨i,hi',hn'⟩ := ((hH.uniform a b ha ε he).and
    (hH.margins.eventually (eventually_ge_atTop 1))).exists
  apply hm (φ i)
  intro t ht x y
  rw [← hi _ _ hH t (ha.trans_le ht.1) _ (embed_mem x hn') _ (embed_mem y hn')]
  exact hi' t ht x y



lemma body_ae (hk : 2 ≤ k) : ∀ᵐ x ∂bodyUniform k 1, x ∈ Body k 1 := by
  rw [← bodyUniform_support (by omega : 0 < k) zero_lt_one]
  exact Measure.support_mem_ae

lemma on_body (hk : 2 ≤ k) {f g : E k → ℝ} (hf : ContinuousOn f (Body k 1))
    (hg : ContinuousOn g (Body k 1)) (he : f =ᵐ[bodyUniform k 1] g) :
    Set.EqOn f g (Body k 1) := by
  intro x hx
  by_contra hn
  have hs : x ∈ (bodyUniform k 1).support := by
    rwa [bodyUniform_support (by omega : 0 < k) zero_lt_one]
  have hne := ((hf x hx).sub (hg x hx)).eventually_ne (sub_ne_zero.mpr hn)
  obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne
  apply (Measure.mem_support_iff_forall x |>.mp hs U hU).ne'
  apply measure_mono_null _ (ae_iff.mp ((body_ae hk).and he))
  intro y hy hy'
  exact hu ⟨hy,hy'.1⟩ (sub_eq_zero.mpr hy'.2)

lemma pointwise (hk : 2 ≤ k) {u v : ℝ → E k → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (positiveRegion k))
    (hv : ContinuousOn (Function.uncurry v) (positiveRegion k))
    (he : Function.uncurry u =ᵐ[spacetime k T] Function.uncurry v)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {x : E k} (hx : x ∈ Body k 1) : u t x = v t x := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  have h : (fun s => u s x) =ᵐ[volume.restrict (Set.Ioo 0 T)] (fun s => v s x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod he,ae_restrict_mem measurableSet_Ioo] with s hs hs'
    exact on_body hk (f := u s) (g := v s)
      (hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hs'.1,hy⟩))
      (hv.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hs'.1,hy⟩))
      hs hx
  exact Measure.eqOn_of_ae_eq h
    (hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs.1,hx⟩))
    (hv.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs.1,hx⟩))
    (by rw [isOpen_Ioo.interior_eq]; exact subset_closure) ht

lemma separate (hk : 2 ≤ k) {g j : E k → ℝ}
    (hg : ContinuousOn g (Body k 1)) (hj : ContinuousOn j (Body k 1))
    (he : ∀ f : E k → ℝ, Continuous f →
      (∫ y, g y * f y ∂bodyUniform k 1) = ∫ y, j y * f y ∂bodyUniform k 1) :
    Set.EqOn g j (Body k 1) := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  let := isCompact_iff_compactSpace.mp (compact_body k 1)
  let f : BoundedContinuousFunction (Body k 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_,continuousOn_iff_continuous_domRestrict.mp (hg.sub hj)⟩
  obtain ⟨F,_,hF⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding
    (closed_body k 1).isClosedEmbedding_subtypeVal
  have hi {r : E k → ℝ} (hr : ContinuousOn r (Body k 1)) :
      Integrable (fun y => r y * F y) (bodyUniform k 1) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (body_ae hk)]
    exact (hr.mul F.continuous.continuousOn).integrableOn_compact (compact_body k 1)
  have hz := sub_eq_zero.mpr (he F F.continuous)
  rw [← integral_sub (hi hg) (hi hj)] at hz
  have hsq : ∀ᵐ y ∂bodyUniform k 1, g y * F y - j y * F y = (g y - j y)^2 := by
    filter_upwards [body_ae hk] with y hy
    rw [show F y = g y - j y from congrFun hF ⟨y,hy⟩]
    ring
  have hn := (integral_eq_zero_iff_of_nonneg_ae
    (hsq.mono fun y h => h.ge.trans' (sq_nonneg _)) ((hi hg).sub (hi hj))).mp hz
  apply on_body hk hg hj
  filter_upwards [hn,hsq] with y hy hy'
  change g y * F y - j y * F y = 0 at hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hy'.symm.trans hy))

/-- A backward primitive has L² norm at most twice the horizon times
the L² norm of its derivative. This estimate applies to differences. -/
lemma backward_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g w : ℝ → F} (hT : 0 < T) (hg : Continuous g) (hw : Continuous w)
    (hz : g T = 0) (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (-w t) t) :
    (∫ t in Set.Ioo 0 T, ‖g t‖^2) ≤
      (2*T)^2 * ∫ t in Set.Ioo 0 T, ‖w t‖^2 := by
  let D := fun t => ‖g t‖^2 + t * (2 * ⟪g t,-w t⟫)
  have hc : Continuous D := by unfold D; fun_prop
  have hder (t) (ht : t ∈ Set.uIcc 0 T) :
      HasDerivAt (fun s => s * ‖g s‖^2) (D t) t := by
    rw [Set.uIcc_of_le hT.le] at ht
    simpa [D,Pi.mul_def] using (hasDerivAt_id' t).mul (hd t ht).norm_sq
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo,hz] at hzero
  norm_num at hzero
  have hi (f : ℝ → ℝ) (h : Continuous f) : IntegrableOn f (Set.Ioo 0 T) volume :=
    (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hb : (∫ t in Set.Ioo 0 T, ‖g t‖^2) ≤
      ∫ t in Set.Ioo 0 T, 2 * D t + (2*T)^2 * ‖w t‖^2 := by
    apply integral_mono_ae (hi _ (by fun_prop)) (hi _ (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have e : ⟪g t,w t⟫ ≤ ‖g t‖*‖w t‖ := real_inner_le_norm _ _
    change ‖g t‖^2 ≤ 2 * D t + (2*T)^2 * ‖w t‖^2
    unfold D
    rw [inner_neg_right]
    nlinarith only [sq_nonneg (‖g t‖ - 2*T*‖w t‖),
      mul_le_mul_of_nonneg_left e ht.1.le,
      mul_le_mul_of_nonneg_right ht.2.le (mul_nonneg (norm_nonneg (g t)) (norm_nonneg (w t)))]
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_const_mul, integral_const_mul,hzero,mul_zero,zero_add] at hb
  exact hb


set_option backward.isDefEq.respectTransparency false in
lemma field_square {W : Field k T} {w : ℝ → E k → V k}
    (hw : ∀ᵐ z ∂spacetime k T, W z = w z.1 z.2) :
    Integrable (fun z => ‖w z.1 z.2‖^2) (spacetime k T) ∧
    ‖W‖^2 = ∫ z, ‖w z.1 z.2‖^2 ∂spacetime k T := by
  have he : (fun z => ⟪W z,W z⟫) =ᵐ[spacetime k T] fun z => ‖w z.1 z.2‖^2 := by
    filter_upwards [hw] with z hz
    rw [hz,real_inner_self_eq_norm_sq]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) W W).congr he,?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae he

set_option backward.isDefEq.respectTransparency false in
theorem primitive_bound (hk : 2 ≤ k) (hT : 0 < T)
    {W G : Field k T} {w g : ℝ → E k → V k}
    (hw : ∀ᵐ z ∂spacetime k T, W z = w z.1 z.2)
    (hg : ∀ᵐ z ∂spacetime k T, G z = g z.1 z.2)
    (cw : Continuous (Function.uncurry w)) (cg : Continuous (Function.uncurry g))
    (hz : ∀ x ∈ Body k 1, g T x = 0)
    (hd : ∀ x ∈ Body k 1, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => g s x) (-w t x) t) :
    ‖G‖ ≤ 2*T*‖W‖ := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  obtain ⟨ig,eg⟩ := field_square hg
  obtain ⟨iw,ew⟩ := field_square hw
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, eg, ew, spacetime, integral_prod_symm _ ig, integral_prod_symm _ iw,
    ← integral_const_mul]
  apply integral_mono_ae ig.integral_prod_right (iw.integral_prod_right.const_mul _)
  filter_upwards [body_ae hk] with x hx
  exact backward_bound (g := fun t => g t x) (w := fun t => w t x) hT
    (cg.comp (continuous_id.prodMk continuous_const))
    (cw.comp (continuous_id.prodMk continuous_const)) (hz x hx) (hd x hx)

namespace Integrated
variable {a b : ℝ} {f : E k → ℝ}

def Regular (H : ℝ → E k → E k → ℝ) :=
  ContinuousOn (fun z : Space k => H z.1 z.2.1 z.2.2) (domain k)

lemma body_integrable (hk : 2 ≤ k) (hf : ContinuousOn f (Body k 1)) :
    Integrable f (bodyUniform k 1) := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  rw [← Measure.restrict_eq_self_of_ae_mem (body_ae hk)]
  exact hf.integrableOn_compact (compact_body k 1)

lemma Regular.slice (h : Regular H) {t : ℝ} (ht : 0 < t) {x : E k} (hx : x ∈ Body k 1) :
    ContinuousOn (H t x) (Body k 1) :=
  ContinuousOn.comp (f := fun y : E k => (t,x,y)) h
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ hy => ⟨ht,hx,hy⟩)

lemma Regular.slab_solution (hk : 2 ≤ k) (h : Regular H) (hf : Continuous f) (ha : 0 < a) :
    ContinuousOn (Function.uncurry (solution H f)) (Set.Icc a b ×ˢ Body k 1) := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  have hc : ContinuousOn (fun z : Space k => H z.1 z.2.1 z.2.2 * f z.2.2) (slab k a b) :=
    (ContinuousOn.mono h (fun _ (hz : _ ∈ slab k a b) => ⟨ha.trans_le hz.1.1,hz.2⟩)).mul
      (hf.comp continuous_snd.snd).continuousOn
  obtain ⟨C,hC⟩ := (compact_slab k a b).exists_bound_of_continuousOn hc
  apply continuousOn_of_dominated (F := fun z : ℝ × E k => fun y => H z.1 z.2 y * f y)
    (bound := fun _ => C)
  · intro z hz
    exact (body_integrable hk ((h.slice (ha.trans_le hz.1.1) hz.2).mul hf.continuousOn)).aestronglyMeasurable
  · intro z hz
    filter_upwards [body_ae hk] with y hy
    exact hC (z.1,z.2,y) ⟨hz.1,hz.2,hy⟩
  · exact integrable_const _
  · filter_upwards [body_ae hk] with y hy
    exact hc.comp (f := fun z : ℝ × E k => (z.1,z.2,y))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      (fun _ hz => ⟨hz.1,hz.2,hy⟩)

theorem solution_eq (hk : 2 ≤ k) (h : Regular H) (j : Regular J) (hf : Continuous f)
    (he : Function.uncurry (solution H f) =ᵐ[spacetime k T] Function.uncurry (solution J f))
    {t : ℝ} (ht : 0 < t) (ht' : t < T) :
    Set.EqOn (solution H f t) (solution J f t) (Body k 1) := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  have e := Measure.ae_ae_of_ae_prod he
  let I := Set.Ioo (t/2) T
  have hs : I ⊆ Set.Ioo 0 T := fun _ hs => ⟨(half_pos ht).trans hs.1,hs.2⟩
  have hc {K} (hK : Regular K) {s : ℝ} (hs : s ∈ I) :
      ContinuousOn (solution K f s) (Body k 1) :=
    (hK.slab_solution hk hf (b := T) (half_pos ht)).comp (f := fun x => (s,x))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨⟨hs.1.le,hs.2.le⟩,hx⟩)
  intro x hx
  have ct {K} (hK : Regular K) : ContinuousOn (fun s => solution K f s x) I :=
    (hK.slab_solution hk hf (b := T) (half_pos ht)).comp (f := fun s => (s,x))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨⟨hs.1.le,hs.2.le⟩,hx⟩)
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo (ct h) (ct j)
    (show t ∈ I from ⟨half_lt_self ht,ht'⟩)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs e, ae_restrict_mem measurableSet_Ioo]
    with s es hs'
  exact on_body hk (hc h hs') (hc j hs') es hx

abbrev Scalar (k : ℕ) (T : ℝ) := Lp ℝ 2 (spacetime k T)

/-- A time-integrated test. Its negative time derivative has value Q and
gradient W. G is the gradient of the test itself. -/
structure Test (Q : Scalar k T) (W G : Field k T) where
  φ : ℝ → E k → ℝ
  q : ℝ → E k → ℝ
  g : ℝ → E k → V k
  w : ℝ → E k → V k
  initial : Continuous (φ 0)
  terminal : ∀ x ∈ Body k 1, φ T x = 0
  cg : Continuous (Function.uncurry g)
  cw : Continuous (Function.uncurry w)
  cq : Continuous (Function.uncurry q)
  spatial : ∃ C ≥ 0, TaylorBound T C φ g
  temporal : ∃ A ≥ 0, TimeTaylor T A φ q
  zero : ∀ x ∈ Body k 1, g T x = 0
  deriv : ∀ x ∈ Body k 1, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => g s x) (-w t x) t
  valQ : ∀ᵐ z ∂spacetime k T, Q z = -q z.1 z.2
  valW : ∀ᵐ z ∂spacetime k T, W z = w z.1 z.2
  valG : ∀ᵐ z ∂spacetime k T, G z = g z.1 z.2

variable {Q U : Scalar k T} {W G : Field k T}

theorem Test.energy (p : Test Q W G) (hk : 2 ≤ k) (hT : 0 < T) :
    ⟪W,G⟫ = ∫ x, ‖p.g 0 x‖^2 / 2 ∂bodyUniform k 1 := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  let F (z : ℝ × E k) := ⟪p.w z.1 z.2,p.g z.1 z.2⟫
  have e : (fun z => ⟪W z,G z⟫) =ᵐ[spacetime k T] F := by
    filter_upwards [p.valW,p.valG] with z hw hg
    rw [hw,hg]
  have hi := (L2.integrable_inner (𝕜 := ℝ) W G).congr e
  rw [L2.inner_def, integral_congr_ae e, spacetime, integral_prod_symm F hi]
  apply integral_congr_ae
  filter_upwards [body_ae hk] with x hx
  have hd (s : ℝ) (hs : s ∈ Set.uIcc 0 T) :
      HasDerivAt (fun t => ⟪p.g t x,p.g t x⟫) (-2 * F (s,x)) s := by
    rw [Set.uIcc_of_le hT.le] at hs
    have h := p.deriv x hx s hs
    convert h.inner ℝ h using 1
    simp only [F, inner_neg_left, inner_neg_right, real_inner_comm (p.w s x) (p.g s x)]
    ring
  have hc : Continuous (fun t => -2 * F (t,x)) :=
    continuous_const.mul ((p.cw.comp (continuous_id.prodMk continuous_const)).inner
      (p.cg.comp (continuous_id.prodMk continuous_const)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hT.le, integral_const_mul, p.zero x hx,
    inner_zero_right, real_inner_self_eq_norm_sq] at h
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc]
  linarith

theorem Test.pair (p : Test Q W G) (hk : 2 ≤ k)
    (hu : U =ᵐ[spacetime k T] Function.uncurry (solution H f)) :
    ⟪U,Q⟫ = -(∫ t in Set.Ioo 0 T, limitPair H f p.q t) := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  let F (z : ℝ × E k) := -(solution H f z.1 z.2 * p.q z.1 z.2)
  have e : (fun z => ⟪U z,Q z⟫) =ᵐ[spacetime k T] F := by
    filter_upwards [hu,p.valQ] with z hq hp
    rw [Real.inner_apply, hq, hp, mul_neg]; rfl
  have hi := (L2.integrable_inner (𝕜 := ℝ) U Q).congr e
  rw [L2.inner_def, integral_congr_ae e, spacetime, integral_prod F hi]
  simp only [F, integral_neg, limitPair]

theorem Test.flux (p : Test Q W G) (v : Field k T) :
    ⟪v,G⟫ = ∫ z, ⟪v z,Function.uncurry p.g z⟫ ∂spacetime k T := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.valG] with z hz
  rw [hz]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem Test.dist_bound {Q' : Scalar k T} {W' G' : Field k T}
    (p : Test Q W G) (r : Test Q' W' G') (hk : 2 ≤ k) (hT : 0 < T) :
    dist G G' ≤ 2*T*dist W W' := by
  rw [dist_eq_norm G G', dist_eq_norm W W']
  apply primitive_bound (w := fun s x => p.w s x - r.w s x)
    (g := fun s x => p.g s x - r.g s x) hk hT
  · filter_upwards [Lp.coeFn_sub W W',p.valW,r.valW] with z h e e'
    rw [h, Pi.sub_apply,e,e']
  · filter_upwards [Lp.coeFn_sub G G',p.valG,r.valG] with z h e e'
    rw [h, Pi.sub_apply,e,e']
  · exact p.cw.sub r.cw
  · exact p.cg.sub r.cg
  · intro x hx
    rw [p.zero x hx,r.zero x hx,sub_zero]
  · intro x hx t ht
    rw [neg_sub']
    exact (p.deriv x hx t ht).sub (r.deriv x hx t ht)

theorem primitive_limit (hk : 2 ≤ k) (hT : 0 < T) {q : ℕ → Scalar k T}
    {w g : ℕ → Field k T} (ht : ∀ i, Nonempty (Test (q i) (w i) (g i)))
    (hw : Tendsto w atTop (𝓝 W)) : ∃ P, Tendsto g atTop (𝓝 P) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (ε/(2*T)) (by positivity)
  refine ⟨n, fun i hi j hj => ?_⟩
  exact ((ht i).some.dist_bound (ht j).some hk hT).trans_lt
    ((lt_div_iff₀' (by positivity : 0 < 2*T)).mp (hn i hi j hj))

/-- Closure required of the time-integrated tests. -/
def Approximable (U : Scalar k T) (W : Field k T) : Prop :=
  ∃ (q : ℕ → Scalar k T) (w g : ℕ → Field k T),
    (∀ i, Nonempty (Test (q i) (w i) (g i))) ∧
    Tendsto q atTop (𝓝 U) ∧ Tendsto w atTop (𝓝 W)

theorem zero_of_tests (hk : 2 ≤ k) (hT : 0 < T) (ha : Approximable U W)
    (he : ∀ {q : Scalar k T} {w g : Field k T}, Test q w g →
      ⟪U,q⟫ + (d k : ℝ)⁻¹ * ⟪W,g⟫ = 0) : U = 0 := by
  obtain ⟨q,w,g,ht,hq,hw⟩ := ha
  obtain ⟨P,hg⟩ := primitive_limit hk hT ht hw
  have hp : 0 ≤ ⟪W,P⟫ :=
    ge_of_tendsto (hw.inner (𝕜 := ℝ) hg) (Eventually.of_forall fun i => by
      obtain ⟨p⟩ := ht i
      change 0 ≤ ⟪w i,g i⟫
      rw [p.energy hk hT]
      exact integral_nonneg fun _ => by positivity)
  have hz : ⟪U,U⟫ + (d k : ℝ)⁻¹ * ⟪W,P⟫ = 0 :=
    tendsto_nhds_unique (((tendsto_const_nhds (x := U)).inner (𝕜 := ℝ) hq).add
      (((tendsto_const_nhds (x := W)).inner (𝕜 := ℝ) hg).const_mul _))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he (ht i).some).symm))
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact le_antisymm (by linarith [mul_nonneg (show 0 ≤ (d k : ℝ)⁻¹ by positivity) hp])
    real_inner_self_nonneg

def Density (k : ℕ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ (H J : ℝ → E k → E k → ℝ) (f : E k → ℝ), Continuous f →
    ∀ (u v : Scalar k T) (w z : Field k T),
    u =ᵐ[spacetime k T] Function.uncurry (solution H f) →
    v =ᵐ[spacetime k T] Function.uncurry (solution J f) →
    IsWeakGradient H f T w → IsWeakGradient J f T z →
    Approximable (u-v) (w-z)

set_option backward.isDefEq.respectTransparency false in
theorem integrated_unique (hk : 2 ≤ k) (hd : Density k) (hT : 0 < T) (hf : Continuous f)
    (h : IntegratedNeumann H f T) (j : IntegratedNeumann J f T) :
    Function.uncurry (solution H f) =ᵐ[spacetime k T] Function.uncurry (solution J f) := by
  obtain ⟨hu,w,hw,eh⟩ := h
  obtain ⟨hv,z,hz,ej⟩ := j
  let u := hu.toLp _
  let v := hv.toLp _
  have eu : u =ᵐ[spacetime k T] Function.uncurry (solution H f) := hu.coeFn_toLp
  have ev : v =ᵐ[spacetime k T] Function.uncurry (solution J f) := hv.coeFn_toLp
  have he : u - v = 0 := by
    apply zero_of_tests hk hT (hd T hT H J f hf u v w z eu ev hw hz)
    intro q r g p
    rw [inner_sub_left,inner_sub_left,p.pair hk eu,p.pair hk ev,p.flux w,p.flux z]
    have a := eh p.φ p.q p.g p.initial p.terminal p.cg p.cq p.spatial p.temporal
    have b := ej p.φ p.q p.g p.initial p.terminal p.cg p.cq p.spatial p.temporal
    linarith only [a,b]
  rw [sub_eq_zero.mp he] at eu
  exact eu.symm.trans ev

theorem identify (hk : 2 ≤ k) (hd : Density k) (h : KernelLimit k N H) (j : Regular J)
    (hj : ∀ f : E k → ℝ, Continuous f → ∀ T : ℝ, 0 < T → IntegratedNeumann J f T)
    {t : ℝ} (ht : 0 < t) {x : E k} (hx : x ∈ Body k 1) :
    Set.EqOn (H t x) (J t x) (Body k 1) := by
  have hr : Regular H := h.continuous
  apply separate hk (hr.slice ht hx) (j.slice ht hx)
  intro f hf
  have hp : 0 < t+1 := by linarith
  exact solution_eq hk hr j hf (integrated_unique hk hd hp hf
    (kernelLimit_weak hk h hp hf) (hj f hf _ hp)) ht (by linarith) hx

/-- The target density is parametrized by heat time, the test equation by walk time. -/
theorem uniform (hk : 2 ≤ k) (hc : SubseqCompactOnPositiveSlabs k) (hd : Density k)
    (h : ℝ → E k → E k → ℝ) (hr : Regular (fun t => h (t / d k)))
    (hj : ∀ f : E k → ℝ, Continuous f → ∀ T : ℝ, 0 < T →
      IntegratedNeumann (fun t => h (t / d k)) f T) (ha : 0 < a) :
    UniformKernelLimit k h a b :=
  uniform_of_identification hc h
    (fun _ _ hl _ ht _ hx _ hy => identify hk hd hl hr hj ht hx hy) ha

/-- Compactness and graph density alone give a limit along the entire
sequence of margins, before identification with a particular heat kernel. -/
theorem full_limit (hk : 2 ≤ k) (hc : SubseqCompactOnPositiveSlabs k) (hd : Density k) :
    ∃ H, KernelLimit k id H := by
  obtain ⟨_,_,H,hH⟩ := hc id tendsto_id
  have hdim : (d k : ℝ) ≠ 0 := by
    exact_mod_cast (show d k ≠ 0 by unfold d; exact pow_ne_zero _ (by omega))
  let h := fun s : ℝ => H (s * d k)
  have e : (fun t => h (t / d k)) = H := by
    funext t
    dsimp [h]
    rw [div_mul_cancel₀ _ hdim]
  refine ⟨H,tendsto_id,hH.continuous,hH.positive,hH.symmetric,?_⟩
  intro a b ha
  have hu := uniform (b := b) hk hc hd h (by rw [e]; exact hH.continuous)
    (by rw [e]; exact fun f hf _ hp => kernelLimit_weak hk hH hp hf) ha
  simpa only [UniformKernelLimit,h,div_mul_cancel₀ _ hdim,id_eq] using hu

end Integrated

end Unique
end BirkhoffMix

namespace BirkhoffMix.Unique.Integrated
open Filter MeasureTheory WalkWeak
open scoped Topology RealInnerProductSpace
variable {k : ℕ} {T : ℝ} {U Q : Scalar k T} {W G Z F : Field k T}

def Test.sub (p : Test U W G) (r : Test Q Z F) : Test (U-Q) (W-Z) (G-F) where
  φ t x := p.φ t x - r.φ t x
  q t x := p.q t x - r.q t x
  g t x := p.g t x - r.g t x
  w t x := p.w t x - r.w t x
  initial := p.initial.sub r.initial
  terminal x hx := by rw [p.terminal x hx,r.terminal x hx,sub_self]
  cg := p.cg.sub r.cg
  cw := p.cw.sub r.cw
  cq := p.cq.sub r.cq
  spatial := by
    obtain ⟨a,ha,hp⟩ := p.spatial
    obtain ⟨b,hb,hr⟩ := r.spatial
    refine ⟨a+b,add_nonneg ha hb,?_⟩
    intro t ht x hx g s hs h
    rw [inner_sub_left,abs_le]
    constructor <;> linarith [abs_le.mp (hp t ht x hx g s hs h),abs_le.mp (hr t ht x hx g s hs h)]
  temporal := by
    obtain ⟨a,ha,hp⟩ := p.temporal
    obtain ⟨b,hb,hr⟩ := r.temporal
    refine ⟨a+b,add_nonneg ha hb,?_⟩
    intro s t hs hst ht x hx
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hp s t hs hst ht x hx),abs_le.mp (hr s t hs hst ht x hx)]
  zero x hx := by rw [p.zero x hx,r.zero x hx,sub_self]
  deriv x hx t ht := by
    rw [neg_sub']
    exact (p.deriv x hx t ht).sub (r.deriv x hx t ht)
  valQ := by
    filter_upwards [Lp.coeFn_sub U Q,p.valQ,r.valQ] with z h hp hr
    rw [h,Pi.sub_apply,hp,hr,neg_sub']
  valW := by
    filter_upwards [Lp.coeFn_sub W Z,p.valW,r.valW] with z h hp hr
    rw [h,Pi.sub_apply,hp,hr]
  valG := by
    filter_upwards [Lp.coeFn_sub G F,p.valG,r.valG] with z h hp hr
    rw [h,Pi.sub_apply,hp,hr]



theorem Approximable.sub (hu : Approximable U W) (hv : Approximable Q Z) :
    Approximable (U-Q) (W-Z) := by
  obtain ⟨u,w,g,p,hu,hw⟩ := hu
  obtain ⟨v,z,f,r,hv,hz⟩ := hv
  exact ⟨fun i => u i - v i,fun i => w i - z i,fun i => g i - f i,
    fun i => ⟨(p i).some.sub (r i).some⟩,hu.sub hv,hw.sub hz⟩

/-- Single-function graph density, with no hypothesis on differences of solutions. -/
def GraphDensity (k : ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (H : ℝ → E k → E k → ℝ) (f : E k → ℝ), Continuous f →
    ∀ (U : Scalar k T) (W : Field k T),
    U =ᵐ[spacetime k T] Function.uncurry (solution H f) →
    IsWeakGradient H f T W → Approximable U W

theorem GraphDensity.density (hd : GraphDensity k) : Density k := by
  intro T ht H J f hf u v w z hu hv hw hz
  exact (hd T ht H f hf u w hu hw).sub (hd T ht J f hf v z hv hz)

theorem uniform_kernel_limit (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hd : GraphDensity k) (h : ℝ → E k → E k → ℝ)
    (hr : Regular (fun t => h (t / d k)))
    (hj : ∀ f : E k → ℝ, Continuous f → ∀ T : ℝ, 0 < T →
      IntegratedNeumann (fun t => h (t / d k)) f T)
    {a b : ℝ} (ha : 0 < a) : UniformKernelLimit k h a b :=
  uniform hk (WalkCompact.subseq_compact hc hk) hd.density h hr hj ha

end BirkhoffMix.Unique.Integrated

namespace BirkhoffMix.Unique.Integrated
open WalkWeak MeasureTheory Filter Energy
open scoped RealInnerProductSpace Topology
variable {k : ℕ} {T : ℝ}

/-- The approximation is formulated before time integration. -/
structure Core (U : Scalar k T) (W : Field k T) where
  u : ℝ → E k → ℝ
  w : ℝ → E k → V k
  cu : Continuous (Function.uncurry u)
  cw : Continuous (Function.uncurry w)
  spatial : ∃ C ≥ 0, TaylorBound T C u w
  time : ∃ A ≥ 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x ∈ Body k 1,
    |u t x - u s x| ≤ A*(t-s)
  valU : ∀ᵐ z ∂spacetime k T, U z = u z.1 z.2
  valW : ∀ᵐ z ∂spacetime k T, W z = w z.1 z.2

def backward {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (f : ℝ → E k → F) (s : ℝ) (x : E k) := ∫ t in s..T, f t x

lemma backward_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → E k → F} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (backward T f)) := by
  simp only [Function.uncurry_def,backward,intervalIntegral.integral_symm T]
  apply Continuous.neg
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : ℝ × E k => fun s => f s z.2) _ continuous_fst
  exact hf.comp (continuous_snd.prodMk continuous_fst.snd)

variable {U : Scalar k T} {W : Field k T}

lemma Core.temporal (p : Core U W) :
    ∃ A ≥ 0, TimeTaylor T A (backward T p.u) (fun t x => -p.u t x) := by
  obtain ⟨A,hA,ha⟩ := p.time
  refine ⟨A,hA,?_⟩
  intro s t hs hst ht x hx
  have hc : Continuous (fun r => p.u r x) := p.cu.comp (continuous_id.prodMk continuous_const)
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable s t (μ := volume)) (hc.intervalIntegrable t T)
  have b : ‖∫ r in s..t, p.u t x - p.u r x‖ ≤ A*(t-s)*|t-s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [Set.uIoc_of_le hst]
    intro r hr
    rw [Real.norm_eq_abs]
    exact (ha r t (hs.trans hr.1.le) hr.2 ht x hx).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1.le _) hA)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst)] at b
  unfold backward
  rw [← e]
  convert b using 1
  · congr 1; ring
  · ring

lemma Core.spatial_primitive (p : Core U W) (hT : 0 < T) :
    ∃ C ≥ 0, TaylorBound T C (backward T p.u) (backward T p.w) := by
  obtain ⟨C,hC,ha⟩ := p.spatial
  refine ⟨C*T,by positivity,?_⟩
  intro t ht x hx g r hr hy
  let y := x + r • (direction g).val
  have hu (z) : Continuous (fun s => p.u s z) := p.cu.comp (continuous_id.prodMk continuous_const)
  have hw : Continuous (fun s => p.w s x) := p.cw.comp (continuous_id.prodMk continuous_const)
  let L := innerSL ℝ (direction g)
  have hi := hw.intervalIntegrable t T (μ := volume)
  have b : ‖∫ s in t..T, p.u s y - p.u s x - r * L (p.w s x)‖ ≤
      C*r^2*|T-t| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [Set.uIoc_of_le ht.2]
    intro s hs
    rw [Real.norm_eq_abs]
    change |p.u s y - p.u s x - r * ⟪direction g,p.w s x⟫| ≤ _
    rw [real_inner_comm]
    exact ha s ⟨ht.1.trans hs.1.le,hs.2⟩ x hx g r hr hy
  have h1 : Continuous (fun s => p.u s y - p.u s x) := (hu y).sub (hu x)
  have h2 : Continuous (fun s => r * L (p.w s x)) := continuous_const.mul (L.continuous.comp hw)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_sub ((hu y).intervalIntegrable _ _) ((hu x).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, L.intervalIntegral_comp_comm hi,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] at b
  unfold backward
  rw [real_inner_comm]
  exact b.trans (by nlinarith [mul_nonneg (mul_nonneg hC (sq_nonneg r)) ht.1])

theorem Core.test (p : Core U W) (hk : 2 ≤ k) (ht : 0 < T) :
    ∃ G : Field k T, Nonempty (Test U W G) := by
  have hc : Continuous (Function.uncurry (backward T p.w)) := backward_continuous p.cw
  have hm := field_mem hk T hc
  refine ⟨hm.toLp _,⟨{
    φ := backward T p.u
    q := fun t x => -p.u t x
    g := backward T p.w
    w := p.w
    initial := (backward_continuous (T := T) p.cu).comp (continuous_const.prodMk continuous_id)
    terminal := fun _ _ => by simp [backward]
    cg := hc
    cw := p.cw
    cq := p.cu.neg
    spatial := p.spatial_primitive ht
    temporal := p.temporal
    zero := fun _ _ => by simp [backward]
    deriv := ?_
    valQ := by simpa only [neg_neg] using p.valU
    valW := p.valW
    valG := hm.coeFn_toLp }⟩⟩
  intro x _ t _
  have h : Continuous (fun s => p.w s x) := p.cw.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- Only ordinary graph convergence of the approximants is needed. -/
theorem approximable_of_core (hk : 2 ≤ k) (ht : 0 < T)
    {u : ℕ → Scalar k T} {w : ℕ → Field k T}
    (p : ∀ n, Core (u n) (w n)) (hu : Tendsto u atTop (𝓝 U)) (hw : Tendsto w atTop (𝓝 W)) :
    Approximable U W := by
  choose g hg using fun n => (p n).test hk ht
  exact ⟨u,w,g,hg,hu,hw⟩

/-- Remaining spatial approximation statement for the distributional
gradient of ticket 48. The temporal primitive is constructed in this file. -/
def SobolevDensity (k : ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (H : ℝ → E k → E k → ℝ) (f : E k → ℝ), Continuous f →
    ∀ (U : Scalar k T) (W : Field k T),
    U =ᵐ[spacetime k T] Function.uncurry (solution H f) →
    IsWeakGradient H f T W →
    ∀ ε : ℝ, 0 < ε → ∃ u : Scalar k T, ∃ w : Field k T,
      Nonempty (Core u w) ∧ dist u U < ε ∧ dist w W < ε

theorem SobolevDensity.graph (hd : SobolevDensity k) (hk : 2 ≤ k) : GraphDensity k := by
  intro T ht H f hf U W hu hw
  choose u w hp using fun n : ℕ => hd T ht H f hf U W hu hw (1/(n+1 : ℝ)) (by positivity)
  refine approximable_of_core hk ht (fun n => (hp n).1.some) ?_ ?_
  · exact Metric.tendsto_nhds.mpr fun ε he =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).mono
        fun n hn => (hp n).2.1.trans hn
  · exact Metric.tendsto_nhds.mpr fun ε he =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).mono
        fun n hn => (hp n).2.2.trans hn

theorem kernel_limit (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hd : SobolevDensity k) : ∃ H, KernelLimit k id H :=
  full_limit hk (WalkCompact.subseq_compact hc hk) (hd.graph hk).density

end BirkhoffMix.Unique.Integrated

namespace BirkhoffMix.Unique
open MeasureTheory WalkWeak WalkCompact Integrated
open scoped NNReal
variable {k : ℕ}

/-- Extension of the inverse translation to the ambient matrix space. -/
def centered (x : E k) : V k :=
  ⟨«Π» k (x - center k 1),proj_mem _⟩

lemma continuous_centered : Continuous (centered (k := k)) :=
  ((«Π» k).continuous.comp (continuous_id.sub continuous_const)).subtype_mk _

@[simp] lemma centered_translate (x : V k) : centered (translate 1 x) = x := by
  apply Subtype.ext
  change «Π» k (center k 1 + x.val - center k 1) = x.val
  rw [add_sub_cancel_left]
  exact Submodule.starProjection_eq_self_iff.mpr x.property

lemma centered_mem {x : E k} (hx : x ∈ Body k 1) : centered x ∈ relativeBody k 1 := by
  rw [← translate_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rwa [centered_translate]

/-- Neumann density in physical coordinates and heat time. -/
def heatDensity (hk : 2 ≤ k) (s : ℝ) (x y : E k) :=
  neumannDensity (by omega : 0 < k) one_pos s (centered x) (centered y)

def walkHeat (hk : 2 ≤ k) (t : ℝ) := heatDensity hk (t / d k)

lemma heat_time_pos (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) : 0 < t / (d k : ℝ) := by
  have hd : 0 < d k := by unfold d; exact pow_pos (by omega) _
  positivity

lemma walkHeat_regular (hk : 2 ≤ k) : Regular (walkHeat hk) := by
  apply (neumannDensity_continuous (by omega : 0 < k) one_pos).comp
    (f := fun z : Space k => (z.1 / (d k : ℝ),centered z.2.1,centered z.2.2))
    ((continuous_fst.div_const _).prodMk
      ((continuous_centered.comp continuous_snd.fst).prodMk
       (continuous_centered.comp continuous_snd.snd))).continuousOn
  exact fun _ hz => ⟨heat_time_pos hk hz.1,centered_mem hz.2.1,centered_mem hz.2.2⟩

theorem solution_eq_heat (hk : 2 ≤ k) {P : HeatKernel k} (hP : NeumannSpec k 1 P)
    {t : ℝ} (ht : 0 < t) {x : E k} (hx : x ∈ Body k 1)
    {f : E k → ℝ} (hf : Continuous f) :
    solution (walkHeat hk) f t x =
      ∫ y, f (translate 1 y) ∂P (t / d k : ℝ).toNNReal (centered x) := by
  have hs := heat_time_pos hk ht
  have hm : Measurable (fun y => walkHeat hk t x y * f y) :=
    ((neumannDensity_measurable (by omega : 0 < k) one_pos hs (centered x)).comp
      continuous_centered.measurable).mul hf.measurable
  rw [solution,bodyUniform,integral_map continuous_translate.measurable.aemeasurable
    hm.aestronglyMeasurable,hP.integral_eq_density (by omega) one_pos hs (centered_mem hx)]
  simp only [walkHeat,heatDensity,centered_translate]

theorem uniform_neumann (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hd : SobolevDensity k)
    (he : ∀ f : E k → ℝ, Continuous f → ∀ T : ℝ, 0 < T →
      IntegratedNeumann (walkHeat hk) f T)
    {a b : ℝ} (ha : 0 < a) : UniformKernelLimit k (heatDensity hk) a b :=
  uniform_kernel_limit hk hc (hd.graph hk) _ (walkHeat_regular hk) he ha

end BirkhoffMix.Unique

namespace BirkhoffMix.Unique.Averaging
open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} {C : ℝ}

/-- Uniform column control suffices even when the smoothing centres are
contracted towards an interior point. -/
structure LocalAverage (μ : Measure X) (S : Set X) (C : ℝ) where
  K : X → X → ℝ
  continuous : Continuous (Function.uncurry K)
  nonneg : ∀ x y, 0 ≤ K x y
  row : ∀ x ∈ S, ∫ y, K x y ∂μ = 1
  col : ∀ y ∈ S, (∫ x, K x y ∂μ) ≤ C
  compact : IsCompact S
  full : ∀ᵐ x ∂μ, x ∈ S

namespace LocalAverage
variable (A : LocalAverage μ S C)

def apply (u : Lp F 2 μ) (x : X) := ∫ y, A.K x y • u y ∂μ

omit [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
lemma bounded : ∃ M : ℝ, ∀ x ∈ S, ∀ y ∈ S, ‖A.K x y‖ ≤ M := by
  obtain ⟨M,hM⟩ := (A.compact.prod A.compact).exists_bound_of_continuousOn A.continuous.continuousOn
  exact ⟨M,fun x hx y hy => hM (x,y) ⟨hx,hy⟩⟩

omit [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
lemma slice (x : X) : Continuous (A.K x) :=
  A.continuous.comp (continuous_const.prodMk continuous_id)

omit [CompleteSpace F] [SecondCountableTopology X] [IsFiniteMeasure μ] in
lemma mul_int {f : X → F} (hf : Integrable f μ) (x : X) :
    Integrable (fun y => A.K x y • f y) μ := by
  obtain ⟨M,hM⟩ := A.compact.exists_bound_of_continuousOn (A.slice x).continuousOn
  exact hf.bdd_smul M (A.slice x).aestronglyMeasurable (A.full.mono hM)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace F] [IsFiniteMeasure μ] in
lemma norm_sq (u : Lp F 2 μ) :
    Integrable (fun x => ‖u x‖^2) μ ∧ (∫ x, ‖u x‖^2 ∂μ) = ‖u‖^2 := by
  constructor
  · simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) u u
  · rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]

omit [SecondCountableTopology X] in
lemma row_int (x : X) : Integrable (A.K x) μ := by
  have h := (A.slice x).continuousOn.integrableOn_compact (μ := μ) A.compact
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem A.full] at h
  exact h

omit [CompleteSpace F] [SecondCountableTopology X] in
lemma jensen (u : Lp F 2 μ) {x : X} (hx : x ∈ S) :
    ‖A.apply u x‖^2 ≤ ∫ y, A.K x y * ‖u y‖^2 ∂μ := by
  let b := ‖A.apply u x‖
  have hi := (Lp.memLp u).integrable (by norm_num)
  have hl : b ≤ ∫ y, A.K x y * ‖u y‖ ∂μ := by
    apply norm_integral_le_of_norm_le (A.mul_int hi.norm x)
    exact Eventually.of_forall fun y => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (A.nonneg x y)]
      exact le_rfl
  have h1 : Integrable (fun y => A.K x y * ‖u y‖) μ := A.mul_int hi.norm x
  have h2 : Integrable (fun y => A.K x y * ‖u y‖^2) μ := A.mul_int (norm_sq u).1 x
  have h := integral_mono (h1.const_mul (2*b)) (h2.add ((A.row_int x).mul_const (b^2)))
    (fun y => show 2*b*(A.K x y * ‖u y‖) ≤ A.K x y * ‖u y‖^2 + A.K x y*b^2 from by
      nlinarith only [mul_nonneg (A.nonneg x y) (sq_nonneg (‖u y‖-b))])
  simp only [Pi.add_apply, integral_const_mul,integral_add h2 ((A.row_int x).mul_const (b^2)),
    integral_mul_const,A.row x hx] at h
  change b^2 ≤ _
  nlinarith only [h,mul_le_mul_of_nonneg_left hl (show 0 ≤ b from norm_nonneg _)]

omit [CompleteSpace F] in
lemma estimate (u v : Lp F 2 μ) (hv : ∀ᵐ x ∂μ, v x = A.apply u x) :
    ‖v‖^2 ≤ C * ‖u‖^2 := by
  let P (z : X × X) := A.K z.1 z.2 * ‖u z.2‖^2
  obtain ⟨M,hM⟩ := A.bounded
  have hfull : ∀ᵐ z ∂μ.prod μ, z ∈ S ×ˢ S := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (A.compact.prod A.compact).measurableSet).mpr
    exact A.full.mono fun _ hx => A.full.mono fun _ hy => ⟨hx,hy⟩
  have hi : Integrable P (μ.prod μ) :=
    ((norm_sq u).1.comp_snd μ).bdd_smul M A.continuous.aestronglyMeasurable
      (hfull.mono fun z hz => hM _ hz.1 _ hz.2)
  rw [← (norm_sq v).2, ← (norm_sq u).2, ← integral_const_mul]
  apply le_trans (b := ∫ z, P z ∂μ.prod μ)
  · rw [integral_prod P hi]
    apply integral_mono_ae (norm_sq v).1 hi.integral_prod_left
    filter_upwards [A.full,hv] with x hx he
    rw [he]
    exact A.jensen u hx
  · rw [integral_prod_symm P hi]
    apply integral_mono_ae hi.integral_prod_right ((norm_sq u).1.const_mul _)
    filter_upwards [A.full] with y hy
    simp only [P, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (A.col y hy) (sq_nonneg _)

omit [CompleteSpace F] in
lemma mem (u : Lp F 2 μ) : MemLp (A.apply u) 2 μ := by
  obtain ⟨M,hM⟩ := A.bounded
  have hi := (Lp.memLp u).integrable (by norm_num)
  have hb (x : X) (hx : x ∈ S) : ∀ᵐ y ∂μ, ‖A.K x y • u y‖ ≤ M * ‖u y‖ :=
    A.full.mono fun y hy => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM x hx y hy) (norm_nonneg _)
  have hc : ContinuousOn (A.apply u) S :=
    continuousOn_of_dominated (F := fun x y => A.K x y • u y)
      (fun x _ => (A.mul_int hi x).aestronglyMeasurable) hb (hi.norm.const_mul _)
      (Eventually.of_forall fun y =>
        ((A.continuous.comp (continuous_id.prodMk continuous_const)).smul continuous_const).continuousOn)
  have hm := hc.aestronglyMeasurable (μ := μ) A.compact.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem A.full] at hm
  exact MemLp.of_bound hm (∫ y, M * ‖u y‖ ∂μ) (A.full.mono fun x hx =>
    norm_integral_le_of_norm_le (hi.norm.const_mul _) (hb x hx))

def smooth (u : Lp F 2 μ) : Lp F 2 μ := (A.mem u).toLp _

omit [CompleteSpace F] in
lemma smooth_ae (u : Lp F 2 μ) : ∀ᵐ x ∂μ, A.smooth u x = A.apply u x :=
  (A.mem u).coeFn_toLp

omit [CompleteSpace F] in
lemma stable (u v : Lp F 2 μ) :
    dist (A.smooth u) (A.smooth v) ≤ Real.sqrt C * dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine le_trans (A.estimate (u-v) _ ?_) (mul_le_mul_of_nonneg_right
    (show C ≤ Real.sqrt C ^ 2 by rcases le_total C 0 with h|h; exact h.trans (sq_nonneg _); exact (Real.sq_sqrt h).ge) (sq_nonneg _))
  filter_upwards [Lp.coeFn_sub (A.smooth u) (A.smooth v), A.smooth_ae u, A.smooth_ae v]
    with x hx hu hv
  rw [hx, Pi.sub_apply, hu, hv]
  unfold apply
  rw [← integral_sub (A.mul_int ((Lp.memLp u).integrable (by norm_num)) x)
    (A.mul_int ((Lp.memLp v).integrable (by norm_num)) x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with y hy
  rw [hy,Pi.sub_apply,smul_sub]

lemma local_error (f : BoundedContinuousFunction X F) {δ ε : ℝ} (he : 0 < ε)
    (hf : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → dist (f x) (f y) < ε)
    (ha : ∀ x ∈ S, ∀ y ∈ S, A.K x y ≠ 0 → dist x y < δ) :
    let v := BoundedContinuousFunction.toLp 2 μ ℝ f
    dist (A.smooth v) v ≤ (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * ε := by
  intro v
  rw [dist_eq_norm]
  apply Lp.norm_le_of_ae_bound he.le
  have hv : ∀ᵐ x ∂μ, v x = f x := BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f
  filter_upwards [Lp.coeFn_sub (A.smooth v) v,A.smooth_ae v,A.full,hv] with x h e hx ex
  rw [h,Pi.sub_apply,e,ex]
  have hconst : (∫ y, A.K x y • f x ∂μ) = f x := by
    rw [integral_smul_const,A.row x hx,one_smul]
  unfold apply
  rw [← hconst, ← integral_sub (A.mul_int ((Lp.memLp v).integrable (by norm_num)) x)
    ((A.row_int x).smul_const _)]
  refine (norm_integral_le_of_norm_le ((A.row_int x).mul_const ε) ?_).trans ?_
  swap
  · rw [integral_mul_const,A.row x hx,one_mul]
  filter_upwards [A.full,hv] with y hy ey
  rw [ey,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (A.nonneg x y)]
  by_cases hz : A.K x y = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (A.nonneg x y)
  rw [← dist_eq_norm,dist_comm]
  exact (hf x hx y hy (ha x hx y hy hz)).le

theorem tendsto [μ.WeaklyRegular] (B : ℕ → LocalAverage μ S C)
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ x ∈ S, ∀ y ∈ S, (B n).K x y ≠ 0 → dist x y < δ) (u : Lp F 2 μ) :
    Tendsto (fun n => (B n).smooth u) atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let M := (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹
  have hM : 0 ≤ M := by unfold M; positivity
  let r := ε / (1 + Real.sqrt C + M)
  have hD : 0 < 1 + Real.sqrt C + M := by positivity
  have hr : 0 < r := div_pos he hD
  obtain ⟨f,hf⟩ := (BoundedContinuousFunction.toLp_denseRange F μ ℝ
    (p := 2) (by norm_num)).exists_dist_lt u hr
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((B 0).compact.uniformContinuousOn_of_continuous f.continuous.continuousOn) r hr
  let v := BoundedContinuousFunction.toLp 2 μ ℝ f
  filter_upwards [hs δ hδ] with n hn
  refine (dist_triangle ((B n).smooth u) ((B n).smooth v) u).trans_lt ?_
  refine (add_le_add ((B n).stable u v) (dist_triangle ((B n).smooth v) v u)).trans_lt ?_
  have h := (B n).local_error f hr hd hn
  change dist ((B n).smooth v) v ≤ M*r at h
  change dist u v < r at hf
  rw [dist_comm v u]
  have e : r * (1 + Real.sqrt C + M) = ε := div_mul_cancel₀ _ hD.ne'
  nlinarith only [e,h,hf,mul_le_mul_of_nonneg_left hf.le (Real.sqrt_nonneg C)]

omit [SecondCountableTopology X] [CompleteSpace F] in
lemma continuous_apply [ProperSpace X] (u : Lp F 2 μ) : Continuous (A.apply u) := by
  have hi := (Lp.memLp u).integrable (by norm_num)
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod A.compact).exists_bound_of_continuousOn
    A.continuous.continuousOn
  apply continuousAt_of_dominated (F := fun z y => A.K z y • u y)
    (bound := fun y => M * ‖u y‖)
  · exact Eventually.of_forall fun z => (A.mul_int hi z).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x one_pos] with z hz
    filter_upwards [A.full] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM (z,y) ⟨hz,hy⟩) (norm_nonneg _)
  · exact hi.norm.const_mul M
  · exact Eventually.of_forall fun y =>
      ((A.continuous.comp (continuous_id.prodMk continuous_const)).smul continuous_const).continuousAt

end LocalAverage
end BirkhoffMix.Unique.Averaging
namespace BirkhoffMix.Unique.Integrated
open Filter MeasureTheory WalkWeak Energy Averaging
open scoped Topology RealInnerProductSpace
variable {k : ℕ} {T C : ℝ} {H : ℝ → E k → E k → ℝ} {f : E k → ℝ}
  {U : Scalar k T} {W : Field k T}

abbrev cylinder (k : ℕ) (T : ℝ) := Set.Icc 0 T ×ˢ Body k 1

/-- A smooth interior probe centred at a contracted space-time point.
The spatial derivatives in the two arguments have opposite signs. -/
structure Smoother (k : ℕ) (T C : ℝ) extends LocalAverage (spacetime k T) (cylinder k T) C where
  scale : ℝ
  D : (ℝ × E k) → ℝ → E k → V k
  cont : ∀ z, Continuous (Function.uncurry (D z))
  inside : ∀ z ∈ cylinder k T, ∀ s ∈ Set.Icc 0 T, Interior (fun y => K z (s,y))
  back : ∀ z ∈ cylinder k T, ∃ B ≥ 0, BackTaylor T B (fun s y => K z (s,y)) (D z)
  front : ∃ B ≥ 0, ∀ z ∈ cylinder k T, ∀ g : Rectangle k, ∀ r : ℝ, 0 < r →
    z.2 + r • (direction g).val ∈ Body k 1 → ∀ y ∈ cylinder k T,
    |K (z.1,z.2 + r • (direction g).val) y - K z y +
      r * scale * ⟪D z y.1 y.2,direction g⟫| ≤ B * r^2
  time : ∃ L ≥ 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x ∈ Body k 1,
    ∀ y ∈ cylinder k T, |K (t,x) y - K (s,x) y| ≤ L * (t-s)

namespace Smoother
variable (A : Smoother k T C) [IsFiniteMeasure (spacetime k T)]

def avg (u : Scalar k T) (z : ℝ × E k) := A.toLocalAverage.apply u z

def grad (w : Field k T) (z : ℝ × E k) := A.scale • A.toLocalAverage.apply w z

lemma mult (u : Scalar k T) (z : ℝ × E k) :
    Integrable (fun y => A.K z y * u y) (spacetime k T) :=
  A.toLocalAverage.mul_int ((Lp.memLp u).integrable (by norm_num)) z

lemma slope_int (u : Scalar k T) (z : ℝ × E k) (v : V k) :
    Integrable (fun y => u y * ⟪A.D z y.1 y.2,v⟫) (spacetime k T) := by
  have hc : Continuous (fun y : ℝ × E k => ⟪A.D z y.1 y.2,v⟫) := (A.cont z).inner continuous_const
  obtain ⟨M,hM⟩ := A.compact.exists_bound_of_continuousOn hc.continuousOn
  simp only [mul_comm (u _)]
  exact ((Lp.memLp u).integrable (by norm_num)).bdd_smul M hc.aestronglyMeasurable (A.full.mono hM)

set_option backward.isDefEq.respectTransparency false
lemma slope (hk : 2 ≤ k) (hu : U =ᵐ[spacetime k T] Function.uncurry (solution H f))
    (hw : IsWeakGradient H f T W) {z} (hz : z ∈ cylinder k T) (v : V k) :
    ⟪A.grad W z,v⟫ = -(A.scale * ∫ y, U y * ⟪A.D z y.1 y.2,v⟫ ∂spacetime k T) := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  have he := hw (fun s y => A.K z (s,y)) (A.D z) (A.inside z hz)
    (A.toLocalAverage.slice z) (A.cont z) (A.back z hz) v
  have hi := A.toLocalAverage.mul_int ((Lp.memLp W).integrable (by norm_num)) z
  have hq : (∫ y, U y * ⟪A.D z y.1 y.2,v⟫ ∂spacetime k T) =
      ∫ t in Set.Ioo 0 T, limitPair H f (projected (A.D z) v) t := by
    have e : (fun y => U y * ⟪A.D z y.1 y.2,v⟫) =ᵐ[spacetime k T]
        (fun y => solution H f y.1 y.2 * ⟪A.D z y.1 y.2,v⟫) := by
      filter_upwards [hu] with y hy
      rw [hy]; rfl
    rw [integral_congr_ae e,spacetime,integral_prod _ ((A.slope_int U z v).congr e)]
    rfl
  unfold grad LocalAverage.apply
  rw [real_inner_smul_left, real_inner_comm, ← integral_inner hi, hq, ← mul_neg, ← he]
  simp only [real_inner_smul_right,real_inner_comm v]

include A in
lemma error_bound (u : Scalar k T) {F : ℝ × E k → ℝ} {b : ℝ}
    (hf : ∀ y ∈ cylinder k T, |F y| ≤ b * ‖u y‖) :
    |∫ y, F y ∂spacetime k T| ≤ b * ∫ y, ‖u y‖ ∂spacetime k T := by
  rw [← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((Lp.memLp u).integrable (by norm_num)).norm.const_mul _)
  filter_upwards [A.full] with y hy
  rw [Real.norm_eq_abs]
  exact hf y hy

def core (hk : 2 ≤ k) (hu : U =ᵐ[spacetime k T] Function.uncurry (solution H f))
    (hw : IsWeakGradient H f T W) :
    Core (A.toLocalAverage.smooth U) (A.scale • A.toLocalAverage.smooth W) where
  u t x := A.avg U (t,x)
  w t x := A.grad W (t,x)
  cu := A.toLocalAverage.continuous_apply U
  cw := (continuous_const (y := A.scale)).smul (A.toLocalAverage.continuous_apply W)
  valU := A.toLocalAverage.smooth_ae U
  valW := by
    filter_upwards [Lp.coeFn_smul A.scale (A.toLocalAverage.smooth W),
      A.toLocalAverage.smooth_ae W] with y h e
    rw [h,Pi.smul_apply,e]
    rfl
  time := by
    obtain ⟨L,hL,hl⟩ := A.time
    refine ⟨L * ∫ y, ‖U y‖ ∂spacetime k T, mul_nonneg hL (integral_nonneg fun _ => norm_nonneg _),?_⟩
    intro s t hs hst ht x hx
    unfold avg LocalAverage.apply
    simp only [smul_eq_mul]
    rw [← integral_sub (A.mult U (t,x)) (A.mult U (s,x)),mul_right_comm L]
    apply A.error_bound U
    intro y hy
    rw [← sub_mul,abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hl s t hs hst ht x hx y hy) (abs_nonneg _)
  spatial := by
    obtain ⟨B,hB,hb⟩ := A.front
    refine ⟨B * ∫ y, ‖U y‖ ∂spacetime k T, mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _),?_⟩
    intro t ht x hx g r hr hm
    have hz : (t,x) ∈ cylinder k T := ⟨ht,hx⟩
    rw [A.slope hk hu hw hz, mul_neg, sub_neg_eq_add, ← mul_assoc r, ← integral_const_mul]
    unfold avg LocalAverage.apply
    simp only [smul_eq_mul]
    have h₁ := (A.mult U (t,x + r • (direction g).val)).sub (A.mult U (t,x))
    have h₂ := (A.slope_int U (t,x) (direction g)).const_mul (r*A.scale)
    rw [← integral_sub (A.mult U (t,x + r • (direction g).val)) (A.mult U (t,x)),
      ← integral_add (f := fun y => A.K (t,x + r • (direction g).val) y * U y - A.K (t,x) y * U y) h₁ h₂,mul_right_comm B]
    apply A.error_bound U
    intro y hy
    rw [← sub_mul, mul_comm (U y), ← mul_assoc (r*A.scale), ← add_mul, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb _ hz g r hr hm y hy) (abs_nonneg _)

end Smoother

/-- Geometric input only. There is no dependence on the function or gradient
to be approximated. -/
def HasSmoothers (k : ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ (C : ℝ) (A : ℕ → Smoother k T C),
    Tendsto (fun n => (A n).scale) atTop (𝓝 1) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x ∈ cylinder k T, ∀ y ∈ cylinder k T,
      (A n).K x y ≠ 0 → dist x y < δ

theorem HasSmoothers.density (hk : 2 ≤ k) (hs : HasSmoothers k) : SobolevDensity k := by
  intro T ht H f _ U W hu hw ε he
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  have : IsFiniteMeasure (spacetime k T) := by unfold spacetime; infer_instance
  obtain ⟨C,A,ha,hr⟩ := hs T ht
  let B := fun n => (A n).toLocalAverage
  have hU := LocalAverage.tendsto B hr U
  have hW := ha.smul (LocalAverage.tendsto B hr W)
  rw [one_smul] at hW
  obtain ⟨n,hn,hn'⟩ := ((Metric.tendsto_nhds.mp hU ε he).and
    (Metric.tendsto_nhds.mp hW ε he)).exists
  exact ⟨_,_,⟨(A n).core hk hu hw⟩,hn,hn'⟩

end BirkhoffMix.Unique.Integrated
namespace BirkhoffMix.Unique.Resolution
open MeasureTheory Filter Set WalkWeak TauCeti.Semigroups
open scoped Topology RealInnerProductSpace NNReal

variable {k : ℕ}

private lemma right_deriv {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    {T : ℝ} (ht : 0 < T) (hi : IntervalIntegrable f volume 0 T) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f s) (f T) T :=
  intervalIntegral.integral_hasDerivAt_right hi
    ⟨_, Ioi_mem_nhds ht, hc.aestronglyMeasurable measurableSet_Ioi⟩
    (hc.continuousAt (Ioi_mem_nhds ht))

private lemma scalar_deriv {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (ia : ∀ T > 0, IntervalIntegrable a volume 0 T)
    (ib : ∀ T > 0, IntervalIntegrable b volume 0 T)
    (h : ∀ T > 0, (∫ s in (0:ℝ)..T, a s) =
      T * a 0 + ∫ s in (0:ℝ)..T, (T-s)*b s) :
    ContinuousOn a (Ici 0) ∧ ∀ T > 0, HasDerivAt a (b T) T := by
  have he (T : ℝ) (ht : 0 < T) :
      (∫ s in (0:ℝ)..T, a s) =
      T * a 0 + (T * (∫ s in (0:ℝ)..T, b s) - ∫ s in (0:ℝ)..T, s*b s) := by
    rw [h T ht]
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub ((ib T ht).const_mul T)
      ((ib T ht).continuousOn_mul (g := fun x => x) continuousOn_id),
      intervalIntegral.integral_const_mul]
  have e : EqOn a (fun T => a 0 + ∫ s in (0:ℝ)..T, b s) (Ici 0) := by
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl|ht
    · simp
    have hi : IntervalIntegrable (fun s => s*b s) volume 0 t :=
      (ib t ht).continuousOn_mul (g := fun x => x) continuousOn_id
    have hd := ((hasDerivAt_id' t).mul_const (a 0)).add
      (((hasDerivAt_id' t).mul (right_deriv hb ht (ib t ht))).sub
        (right_deriv (f := fun s => s*b s) (continuousOn_id.mul hb) ht hi))
    have hd' := hd.congr_of_eventuallyEq
      (show (fun t => ∫ s in (0:ℝ)..t, a s) =ᶠ[𝓝 t] _ from
        (eventually_gt_nhds ht).mono fun s hs => he s hs)
    simpa using (right_deriv ha ht (ia t ht)).unique hd'
  constructor
  · intro t ht
    have ht' : 0 ≤ t := ht
    have hI := intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff' (by finiteness)).mp (ib (t+1) (by linarith)))
    rw [uIcc_of_le (by linarith : 0 ≤ t+1)] at hI
    have hc := (continuousOn_const.add hI).congr
      (e.mono (Icc_subset_Ici_self : Icc 0 (t+1) ⊆ Ici 0))
    exact (hc t ⟨ht',by linarith⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith))))
  · intro t ht
    exact ((right_deriv hb ht (ib t ht)).const_add (a 0)).congr_of_eventuallyEq
      (e.eventuallyEq_of_mem (Ici_mem_nhds ht))

abbrev Space (k : ℕ) := HeatL2 k 1
abbrev R (k : ℕ) := neumannResolventL2 k 1

/-- Testing against the affine time weight T-s determines the entire orbit. -/
theorem orbit (hk : 2 ≤ k) (u : ℝ → Space k)
    (hc : ∀ v : Space k, ContinuousOn (fun t => ⟪u t,v⟫) (Ioi 0))
    (hi : ∀ v : Space k, ∀ T > 0, IntervalIntegrable (fun t => ⟪u t,v⟫) volume 0 T)
    (he : ∀ v : Space k, ∀ T > 0,
      (∫ s in (0:ℝ)..T, ⟪u s,R k v⟫) =
        T * ⟪u 0,R k v⟫ + ∫ s in (0:ℝ)..T, (T-s)*⟪u s,(d k : ℝ)⁻¹ • (R k v - v)⟫)
    (t : ℝ) (ht : 0 ≤ t) :
    u t = neumannSemigroupL2 (by omega : 0 < k) one_pos (t / d k : ℝ).toNNReal (u 0) := by
  have hk0 : 0 < k := by omega
  have hd : 0 < (d k : ℝ) := by exact_mod_cast (show 0 < d k by
    unfold d; exact pow_pos (by omega) _)
  let y := fun s : ℝ => u (s*d k)
  have hy : ResolvedOrbit (a := 1) y := by
    intro v
    obtain ⟨h1,h2⟩ := scalar_deriv (hc (R k v)) (hc _) (hi _) (hi _) (he v)
    have eq : (fun s => ⟪R k (y s),v⟫) = fun s => ⟪u (s*d k),R k v⟫ :=
      funext fun _ => neumannResolventL2_symmetric _ _
    change ContinuousOn (fun s => ⟪R k (y s),v⟫) _ ∧ ∀ s > 0,
      HasDerivAt (fun r => ⟪R k (y r),v⟫) _ s
    rw [eq]
    refine ⟨h1.comp (f := fun s => s*(d k : ℝ))
      (continuous_id.mul continuous_const).continuousOn (fun _ hs => mul_nonneg hs hd.le),?_⟩
    intro s hs
    have hh := (h2 _ (mul_pos hs hd)).comp s ((hasDerivAt_id' s).mul_const (d k : ℝ))
    rw [one_mul,real_inner_smul_right, mul_right_comm,inv_mul_cancel₀ hd.ne',one_mul] at hh
    rw [inner_sub_left,neumannResolventL2_symmetric]
    simpa only [Function.comp_def,inner_sub_right,y,R] using hh
  have hz := hy.sub (neumannSemigroupL2_resolvedOrbit hk0 one_pos (u 0))
  have h0 : y 0 - neumannSemigroupL2 hk0 one_pos (0:ℝ).toNNReal (u 0) = 0 := by
    rw [sub_eq_zero,show y 0 = u 0 by simp [y]]
    symm
    simpa only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
      (neumannSemigroupL2 hk0 one_pos).toStronglyContinuousSemigroup.realOperator_zero_apply (u 0)
  have e := hz.eq_zero hk0 one_pos h0 (t / d k) (by positivity)
  simpa only [y,div_mul_cancel₀ _ hd.ne',sub_eq_zero] using e


variable {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ} {f : E k → ℝ}

def profile (H : ℝ → E k → E k → ℝ) (f : E k → ℝ) (t : ℝ) (x : V k) :=
  if 0 < t then solution H f t (translate 1 x) else f (translate 1 x)

lemma profile_bound (hk : 2 ≤ k) (h : KernelLimit k N H) (hf : Continuous f)
    {B : ℝ} (hb : ∀ x ∈ Body k 1, |f x| ≤ B) (t : ℝ) {x : V k} (hx : x ∈ relativeBody k 1) :
    |profile H f t x| ≤ B := by
  unfold profile
  split
  · exact solution_bound hk h hf hb (by assumption) hx
  · exact hb _ hx

lemma profile_cont (hk : 2 ≤ k) (h : KernelLimit k N H) (hf : Continuous f) (t : ℝ) :
    ContinuousOn (profile H f t) (relativeBody k 1) := by
  unfold profile
  by_cases ht : 0 < t
  · simp only [ht,ite_true]
    exact (solution_continuous hk h hf).comp
      (continuous_const.prodMk continuous_translate).continuousOn (fun _ hx => ⟨ht,hx⟩)
  · simp only [ht,ite_false]
    exact (hf.comp continuous_translate).continuousOn

lemma profile_mem (hk : 2 ≤ k) (h : KernelLimit k N H) (hf : Continuous f) (t : ℝ) :
    MemLp (profile H f t) 2 (relativeUniform k 1) := by
  have := relativeUniform_prob (by omega : 0 < k) one_pos
  obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hf.continuousOn
  have hm := (profile_cont hk h hf t).aestronglyMeasurable
    (μ := relativeUniform k 1) (compact_relativeBody k 1).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem ae_relativeBody] at hm
  exact MemLp.of_bound hm B (ae_relativeBody.mono fun _ hx => profile_bound hk h hf hB t hx)

def path (hk : 2 ≤ k) (h : KernelLimit k N H) (hf : Continuous f) (t : ℝ) : Space k :=
  (profile_mem hk h hf t).toLp _

lemma path_pair (hk : 2 ≤ k) (h : KernelLimit k N H) (hf : Continuous f)
    (t : ℝ) (v : Space k) :
    ⟪path hk h hf t,v⟫ = ∫ x, profile H f t x * v x ∂relativeUniform k 1 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(profile_mem hk h hf t).coeFn_toLp] with x hx
  rw [path,hx,Real.inner_apply]

lemma path_reg (hk : 2 ≤ k) (h : KernelLimit k N H) (hf : Continuous f) (v : Space k) :
    ContinuousOn (fun t => ⟪path hk h hf t,v⟫) (Ioi 0) ∧
    ∀ T > 0, IntervalIntegrable (fun t => ⟪path hk h hf t,v⟫) volume 0 T := by
  have := relativeUniform_prob (by omega : 0 < k) one_pos
  obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hf.continuousOn
  let b := fun x => B * ‖v x‖
  have hi : Integrable b (relativeUniform k 1) :=
    ((Lp.memLp v).integrable (by norm_num)).norm.const_mul _
  have hb (t : ℝ) : ∀ᵐ x ∂relativeUniform k 1, ‖profile H f t x * v x‖ ≤ b x := by
    filter_upwards [ae_relativeBody] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (profile_bound hk h hf hB t hx) (norm_nonneg _)
  have hc : ContinuousOn (fun t => ⟪path hk h hf t,v⟫) (Ioi 0) := by
    simp_rw [path_pair]
    intro t ht
    apply continuousWithinAt_of_dominated (bound := b)
    · exact Eventually.of_forall fun s =>
        ((profile_mem hk h hf s).integrable_mul (Lp.memLp v)).aestronglyMeasurable
    · exact Eventually.of_forall hb
    · exact hi
    filter_upwards [ae_relativeBody] with x hx
    apply ContinuousWithinAt.mul _ continuousWithinAt_const
    have hh : ContinuousOn (fun s => solution H f s (translate 1 x)) (Ioi 0) :=
      (solution_continuous hk h hf).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,hx⟩)
    exact (hh.congr (fun s hs => by simp [profile,show 0 < s from hs])) t ht
  refine ⟨hc,fun T ht => ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  apply Integrable.mono' (integrableOn_const (C := ∫ x, b x ∂relativeUniform k 1)
    (measure_Ioc_lt_top (μ := volume)).ne)
    ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards with s
  rw [path_pair]
  exact norm_integral_le_of_norm_le hi (hb s)


def Moment (hk : 2 ≤ k) (h : KernelLimit k N H) (hf : Continuous f) : Prop :=
  ∀ v : Space k, ∀ T > 0,
    (∫ s in (0:ℝ)..T, ⟪path hk h hf s,R k v⟫) =
      T * ⟪path hk h hf 0,R k v⟫ +
        ∫ s in (0:ℝ)..T, (T-s)*⟪path hk h hf s,(d k : ℝ)⁻¹ • (R k v - v)⟫

theorem solution_of_moment (hk : 2 ≤ k) (h : KernelLimit k N H)
    {f : BoundedContinuousFunction (E k) ℝ} (he : Moment hk h f.continuous)
    {t : ℝ} (ht : 0 < t) {x : E k} (hx : x ∈ Body k 1) :
    solution H f t x = solution (walkHeat hk) f t x := by
  have hk0 : 0 < k := by omega
  obtain ⟨P,hP⟩ := exists_neumannSpec hk0 one_pos
  rw [← translate_image] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  let F := f.compContinuous (⟨translate 1,continuous_translate⟩ : C(V k,E k))
  have hF : MemLp F 2 (relativeUniform k 1) :=
    continuous_memLp_relativeUniform hk0 one_pos F.continuous
  have hzero : path hk h f.continuous 0 = hF.toLp F := by
    apply Lp.ext
    filter_upwards [(profile_mem hk h f.continuous 0).coeFn_toLp,hF.coeFn_toLp] with z hz he
    rw [path,hz,he,profile,ite_eq_right (lt_irrefl _)]
    rfl
  have hp := orbit hk (path hk h f.continuous) (fun v => (path_reg hk h f.continuous v).1)
    (fun v => (path_reg hk h f.continuous v).2) he t ht.le
  rw [hzero] at hp
  have hs := heat_time_pos hk ht
  have hh := (hP.weak F).ae_eq_semigroupL2 hk0 one_pos hF _ hs.le
  rw [← hp] at hh
  have eq := relativeUniform_eqOn_of_ae_eq hk0 one_pos (profile_cont hk h f.continuous t)
    ((hP.weak F).spatial _ hs.le)
    ((profile_mem hk h f.continuous t).coeFn_toLp.symm.trans hh.symm)
  rw [solution_eq_heat hk hP ht (show translate 1 x ∈ Body k 1 from hx) f.continuous,
    centered_translate]
  have heq := eq hx
  simp only [profile,ht,ite_true] at heq
  exact heq

theorem identify (hk : 2 ≤ k) (h : KernelLimit k N H)
    (he : ∀ f : BoundedContinuousFunction (E k) ℝ, Moment hk h f.continuous)
    {t : ℝ} (ht : 0 < t) {x : E k} (hx : x ∈ Body k 1) :
    EqOn (H t x) (walkHeat hk t x) (Body k 1) := by
  have hr : Integrated.Regular H := h.continuous
  apply separate hk (hr.slice ht hx) ((walkHeat_regular hk).slice ht hx)
  intro f hf
  let := isCompact_iff_compactSpace.mp (compact_body k 1)
  let g : BoundedContinuousFunction (Body k 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => f x.val,hf.comp continuous_subtype_val⟩
  obtain ⟨G,_,hG⟩ := g.exists_extension_norm_eq_of_isClosedEmbedding
    (closed_body k 1).isClosedEmbedding_subtypeVal
  have eq (J : ℝ → E k → E k → ℝ) : solution J f t x = solution J G t x := by
    apply integral_congr_ae
    filter_upwards [body_ae hk] with y hy
    rw [show G y = f y from congrFun hG ⟨y,hy⟩]
  exact (eq H).trans ((solution_of_moment hk h (he G) ht hx).trans (eq _).symm)

theorem uniform_of_moments (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hm : ∀ N H, ∀ h : KernelLimit k N H,
      ∀ f : BoundedContinuousFunction (E k) ℝ, Moment hk h f.continuous)
    {a b : ℝ} (ha : 0 < a) : UniformKernelLimit k (heatDensity hk) a b :=
  uniform_of_identification (WalkCompact.subseq_compact hc hk) _
    (fun _ _ h _ ht _ hx _ hy => identify hk h (hm _ _ h) ht hx hy) ha

end BirkhoffMix.Unique.Resolution
namespace BirkhoffMix.Unique.Resolution
open MeasureTheory Filter Set WalkWeak Integrated
open scoped Topology RealInnerProductSpace NNReal
variable {k : ℕ} {T : ℝ}

section Lift
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
abbrev Slice (k : ℕ) (F : Type) [NormedAddCommGroup F] := Lp F 2 (relativeUniform k 1)
abbrev Strip (k : ℕ) (T : ℝ) (F : Type) [NormedAddCommGroup F] := Lp F 2 (spacetime k T)

lemma center_mp (k : ℕ) : MeasurePreserving centered (bodyUniform k 1) (relativeUniform k 1) := by
  refine ⟨continuous_centered.measurable,?_⟩
  rw [bodyUniform,Measure.map_map continuous_centered.measurable continuous_translate.measurable,
    show centered ∘ (translate 1 : V k → E k) = id from funext centered_translate,Measure.map_id]

variable (T) {a : ℝ → ℝ}
omit [CompleteSpace F] in
lemma lift_mem (ha : Continuous a) (v : Slice k F) :
    MemLp (fun z : ℝ × E k => a z.1 • v (centered z.2)) 2 (spacetime k T) := by
  have hv := (Lp.memLp v).comp_measurePreserving (center_mp k)
  have hm : StronglyMeasurable (fun z : ℝ × E k => v (centered z.2)) := (Lp.stronglyMeasurable v).comp_measurable
    (continuous_centered.measurable.comp measurable_snd)
  refine (memLp_two_iff_integrable_sq_norm (((ha.comp continuous_fst).stronglyMeasurable.smul hm).aestronglyMeasurable)).mpr ?_
  have ht : IntegrableOn (fun t => ‖a t‖^2) (Ioo 0 T) volume :=
    ((ha.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi := ht.mul_prod ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
  change Integrable (fun z : ℝ × E k => ‖a z.1 • v (centered z.2)‖^2) (spacetime k T)
  simp only [norm_smul,mul_pow]
  exact hi

def lift (ha : Continuous a) (v : Slice k F) : Strip k T F :=
  (lift_mem T ha v).toLp _

omit [CompleteSpace F] in
lemma lift_ae (ha : Continuous a) (v : Slice k F) :
    ∀ᵐ z ∂spacetime k T, lift T ha v z = a z.1 • v (centered z.2) :=
  (lift_mem T ha v).coeFn_toLp

omit [CompleteSpace F] in
lemma lift_pair (hk : 2 ≤ k) (ha : Continuous a) (v w : Slice k F) :
    ⟪lift T ha v,lift T ha w⟫ = (∫ s in Ioo 0 T, (a s)^2) * ⟪v,w⟫ := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  have h : (∫ y, ⟪v (centered y),w (centered y)⟫ ∂bodyUniform k 1) = ⟪v,w⟫ := by
    rw [L2.inner_def]
    exact (integral_map (center_mp k).measurable.aemeasurable
      (((center_mp k).map_eq.symm ▸ (L2.integrable_inner (𝕜 := ℝ) v w).aestronglyMeasurable) :
        AEStronglyMeasurable (fun x => ⟪v x,w x⟫) ((bodyUniform k 1).map centered))).symm.trans
      (by rw [(center_mp k).map_eq])
  rw [L2.inner_def,← h,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [lift_ae T ha v,lift_ae T ha w] with z hv hw
  rw [hv,hw,real_inner_smul_left,real_inner_smul_right]
  ring

omit [CompleteSpace F] in
lemma lift_cont (hk : 2 ≤ k) (ha : Continuous a) :
    Continuous (lift (k := k) (F := F) T ha) := by
  rw [Metric.continuous_iff]
  intro v ε he
  let c := ∫ t in Ioo 0 T, (a t)^2
  have hc : 0 ≤ c := integral_nonneg fun _ => sq_nonneg _
  refine ⟨ε/(Real.sqrt c+1),by positivity,?_⟩
  intro w hw
  have e : dist (lift T ha w) (lift T ha v) ^ 2 = c * dist w v ^ 2 := by
    rw [dist_eq_norm,dist_eq_norm,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,lift_pair T hk ha,c]
    ring
  have h := (lt_div_iff₀ (by positivity : 0 < Real.sqrt c+1)).mp hw
  have h' : Real.sqrt c * dist w v < ε := by linarith [dist_nonneg (x := w) (y := v)]
  have hs := pow_lt_pow_left₀ h' (by positivity) (by norm_num : (2:ℕ) ≠ 0)
  rw [mul_pow,Real.sq_sqrt hc,← e] at hs
  nlinarith
end Lift


variable {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ} {f : E k → ℝ}

lemma strip_pair {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (hk : 2 ≤ k) {U : Strip k T F} {u : ℝ → E k → F}
    (hu : ∀ᵐ z ∂spacetime k T, U z = u z.1 z.2)
    (hc : ∀ t > 0, ContinuousOn (u t) (Body k 1))
    {a : ℝ → ℝ} (ha : Continuous a) (v : Slice k F) :
    ⟪U,lift T ha v⟫ =
      ∫ t in Ioo 0 T, a t * (∫ x, ⟪u t (translate 1 x),v x⟫ ∂relativeUniform k 1) := by
  have := bodyUniform_prob (by omega : 0 < k) one_pos
  let B (z : ℝ × E k) := a z.1 * ⟪u z.1 z.2,v (centered z.2)⟫
  have he : (fun z => ⟪U z,lift T ha v z⟫) =ᵐ[spacetime k T] B := by
    filter_upwards [hu,lift_ae T ha v] with z h1 h2
    rw [h1,h2,real_inner_smul_right]
  have hi := (L2.integrable_inner (𝕜 := ℝ) U (lift T ha v)).congr he
  rw [L2.inner_def,integral_congr_ae he,spacetime,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hm := (hc t ht.1).aestronglyMeasurable
    (μ := bodyUniform k 1) (closed_body k 1).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (body_ae hk)] at hm
  have hm' : StronglyMeasurable (fun x => v (centered x)) := (Lp.stronglyMeasurable v).comp_measurable continuous_centered.measurable
  simp only [B,integral_const_mul]
  rw [bodyUniform,integral_map continuous_translate.measurable.aemeasurable
    (hm.inner (𝕜 := ℝ) hm'.aestronglyMeasurable)]
  simp only [centered_translate]

lemma time_pair (hk : 2 ≤ k) (h : KernelLimit k N H) (hf : Continuous f)
    {U : Scalar k T} (hu : U =ᵐ[spacetime k T] Function.uncurry (solution H f))
    (ht : 0 < T) {a : ℝ → ℝ} (ha : Continuous a) (v : Space k) :
    ⟪U,lift T ha v⟫ = ∫ t in (0:ℝ)..T, a t * ⟪path hk h hf t,v⟫ := by
  have hc (t : ℝ) (hT : 0 < t) : ContinuousOn (solution H f t) (Body k 1) :=
    (solution_continuous hk h hf).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hT,hx⟩)
  rw [strip_pair (u := solution H f) hk hu hc ha v,intervalIntegral.integral_of_le ht.le,
    ← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hT
  simp only [path_pair,profile,hT.1,ite_true,Real.inner_apply]


open Energy
def ramp (T : ℝ) (t : ℝ) := T-t
lemma ramp_cont (T : ℝ) : Continuous (ramp T) := continuous_const.sub continuous_id
abbrev PairSpace (k : ℕ) := HeatGraphSpace k 1

def staticCore (k : ℕ) : Set (PairSpace k) :=
  {v | ∃ (φ : E k → ℝ) (g : E k → V k), Continuous φ ∧ Continuous g ∧
    (∃ C ≥ 0, TaylorBound 1 C (fun _ => φ) (fun _ => g)) ∧
    (∀ᵐ x ∂relativeUniform k 1, v.fst x = φ (translate 1 x)) ∧
    (∀ᵐ x ∂relativeUniform k 1, v.snd x = g (translate 1 x))}

private def corePair (hk : 2 ≤ k) {F : Type} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : E k → F} (hf : Continuous f) : Slice k F :=
  (continuous_memLp_relativeUniform (by omega : 0 < k) one_pos
    (hf.comp (continuous_translate (a := 1)))).toLp _

private lemma corePair_ae (hk : 2 ≤ k) {F : Type} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : E k → F} (hf : Continuous f) :
    ∀ᵐ x ∂relativeUniform k 1, corePair hk hf x = f (translate 1 x) :=
  (continuous_memLp_relativeUniform (by omega : 0 < k) one_pos
    (hf.comp (continuous_translate (a := 1)))).coeFn_toLp

def sameGraph (k : ℕ) : Prop := closure (staticCore k) = (neumannGraph k 1 : Set (PairSpace k))

lemma core_form (hk : 2 ≤ k) (hs : staticCore k ⊆ (neumannGraph k 1 : Set (PairSpace k)))
    {U : Scalar k T} {W : Field k T} (p : Core U W) (v : Space k) :
    ⟪W,lift T (ramp_cont T) (neumannResolventPair k 1 v).snd⟫ =
      ⟪U,lift T (ramp_cont T) (v - R k v)⟫ := by
  have cu (s : ℝ) : Continuous (p.u s) := p.cu.comp (continuous_const.prodMk continuous_id)
  have cw (s : ℝ) : Continuous (p.w s) := p.cw.comp (continuous_const.prodMk continuous_id)
  rw [strip_pair (u := p.w) hk p.valW (fun t _ => (cw t).continuousOn),
      strip_pair (u := p.u) hk p.valU (fun t _ => (cu t).continuousOn)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
  let q : PairSpace k := WithLp.toLp 2 (corePair hk (cu s),corePair hk (cw s))
  have hq : q ∈ staticCore k := by
    obtain ⟨C,hC,hb⟩ := p.spatial
    exact ⟨_,_,cu s,cw s,⟨C,hC,fun _ _ => hb s ⟨h.1.le,h.2.le⟩⟩,
      corePair_ae hk (cu s),corePair_ae hk (cw s)⟩
  have hr := neumannResolventPair_form v (hs hq)
  change ⟪R k v,q.fst⟫ + ⟪(neumannResolventPair k 1 v).snd,q.snd⟫ = ⟪v,q.fst⟫ at hr
  have e : ⟪q.snd,(neumannResolventPair k 1 v).snd⟫ = ⟪q.fst,v - R k v⟫ := by
    rw [inner_sub_right, ← real_inner_comm q.snd (neumannResolventPair k 1 v).snd, ← real_inner_comm q.fst v, ← real_inner_comm q.fst (R k v)]
    linarith
  rw [L2.inner_def,L2.inner_def] at e
  congr 1
  refine Eq.trans ?_ (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards [corePair_ae hk (cw s)] with x hx
    change _ = ⟪corePair hk (cw s) x,_⟫
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [corePair_ae hk (cu s)] with x hx
    change ⟪corePair hk (cu s) x,_⟫ = _
    rw [hx]


lemma physical_ae (hk : 2 ≤ k) {F : Type} {v : V k → F} {g : E k → F}
    (he : ∀ᵐ x ∂relativeUniform k 1, v x = g (translate 1 x)) :
    ∀ᵐ z ∂spacetime k T, v (centered z.2) = g z.2 := by
  suffices e : ∀ᵐ x ∂bodyUniform k 1, v (centered x) = g x from
    Measure.quasiMeasurePreserving_snd.ae e
  filter_upwards [(center_mp k).quasiMeasurePreserving.ae he,body_ae hk] with x h hx
  rw [← translate_image] at hx
  obtain ⟨y,_,rfl⟩ := hx
  simpa only [centered_translate] using h

lemma one_cont : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const

set_option backward.isDefEq.respectTransparency false in
lemma affine_test (hk : 2 ≤ k) (ht : 0 < T) {v : PairSpace k} (hv : v ∈ staticCore k) :
    ∃ p : Test (lift T one_cont v.fst) (lift T one_cont v.snd)
      (lift T (ramp_cont T) v.snd),
    ∀ᵐ x ∂relativeUniform k 1, p.φ 0 (translate 1 x) = T * v.fst x := by
  obtain ⟨φ,g,hφ,hg,⟨C,hC,hb⟩,ev,eg⟩ := hv
  refine ⟨{ φ := fun s x => (T-s)*φ x
            q := fun _ x => -φ x
            g := fun s x => (T-s) • g x
            w := fun _ => g
            initial := continuous_const.mul hφ
            terminal := by simp
            cg := (continuous_const.sub continuous_fst).smul (hg.comp continuous_snd)
            cw := hg.comp continuous_snd
            cq := (hφ.comp continuous_snd).neg
            spatial := ?_
            temporal := ?_
            zero := by simp
            deriv := ?_
            valQ := ?_
            valW := ?_
            valG := ?_ }, ?_⟩
  · refine ⟨T*C,mul_nonneg ht.le hC,?_⟩
    intro t ht' x hx b r hr hy
    dsimp only
    rw [real_inner_smul_left, mul_left_comm r, ← mul_sub, ← mul_sub,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ht'.2),mul_assoc T]
    exact mul_le_mul (sub_le_self T ht'.1) (hb 0 ⟨le_rfl,zero_le_one⟩ x hx b r hr hy)
      (abs_nonneg _) ht.le
  · refine ⟨0,le_rfl,?_⟩
    intro s t _ _ _ x _
    ring_nf
    simp
  · intro x _ t _
    simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).smul_const (g x)
  · filter_upwards [lift_ae T one_cont v.fst,physical_ae (T := T) hk ev] with z a b
    simp [a,b]
  · filter_upwards [lift_ae T one_cont v.snd,physical_ae (T := T) hk eg] with z a b
    simp [a,b]
  · filter_upwards [lift_ae T (ramp_cont T) v.snd,physical_ae (T := T) hk eg] with z a b
    simp [a,b,ramp]
  · filter_upwards [ev] with x hx
    simpa using congrArg (T * ·) hx.symm


set_option backward.isDefEq.respectTransparency false in
theorem moment_of_graph (hk : 2 ≤ k) (hs : sameGraph k) (hd : SobolevDensity k)
    (h : KernelLimit k N H) (hf : Continuous f) : Moment hk h hf := by
  intro v T ht
  obtain ⟨hu,W,hw,eh⟩ := kernelLimit_weak hk h ht hf
  let U := hu.toLp _
  have eu : U =ᵐ[spacetime k T] Function.uncurry (solution H f) := hu.coeFn_toLp
  let q := neumannResolventPair k 1 v
  have eq : q ∈ closure (staticCore k) := by
    rw [show closure (staticCore k) = _ from hs]
    exact neumannResolventPair_mem v
  have form : ⟪W,lift T (ramp_cont T) q.snd⟫ = ⟪U,lift T (ramp_cont T) (v-R k v)⟫ := by
    choose u w hp using fun n : ℕ => hd T ht H f hf U W eu hw (1/(n+1 : ℝ)) (by positivity)
    have tu : Tendsto u atTop (𝓝 U) := Metric.tendsto_nhds.mpr fun ε he =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).mono
        fun n hn => (hp n).2.1.trans hn
    have tw : Tendsto w atTop (𝓝 W) := Metric.tendsto_nhds.mpr fun ε he =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).mono
        fun n hn => (hp n).2.2.trans hn
    have sub : staticCore k ⊆ (neumannGraph k 1 : Set (PairSpace k)) := hs ▸ subset_closure
    exact tendsto_nhds_unique_of_eventuallyEq (tw.inner (𝕜 := ℝ) (tendsto_const_nhds (x := lift T (ramp_cont T) q.snd)))
      (tu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := lift T (ramp_cont T) (v-R k v)))) (.of_forall fun n => core_form hk sub (hp n).1.some v)
  let S : Set (PairSpace k) := {p | ⟪U,lift T one_cont p.fst⟫ +
    (d k : ℝ)⁻¹ * ⟪W,lift T (ramp_cont T) p.snd⟫ = T * ⟪path hk h hf 0,p.fst⟫}
  have cs : IsClosed S := by
    have cf : Continuous (fun p : PairSpace k => p.fst) := by fun_prop
    have cg : Continuous (fun p : PairSpace k => p.snd) := by fun_prop
    exact isClosed_eq ((continuous_const.inner (𝕜 := ℝ) ((lift_cont T hk one_cont).comp cf)).add
      (continuous_const.mul (continuous_const.inner (𝕜 := ℝ) ((lift_cont T hk (ramp_cont T)).comp cg))))
      (continuous_const.mul (continuous_const.inner (𝕜 := ℝ) cf))
  have sub : staticCore k ⊆ S := by
    intro p hp
    obtain ⟨a,ea⟩ := affine_test hk ht hp
    have e := eh a.φ a.q a.g a.initial a.terminal a.cg a.cq a.spatial a.temporal
    rw [← a.pair hk eu, ← a.flux W] at e
    refine e.trans ?_
    rw [bodyUniform,integral_map continuous_translate.measurable.aemeasurable
      (show Continuous (fun x => f x * a.φ 0 x) from hf.mul a.initial).aestronglyMeasurable,path_pair,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ea] with x hx
    simp [hx,profile,mul_left_comm]
  have e : ⟪U,lift T one_cont (R k v)⟫ + (d k : ℝ)⁻¹ * ⟪W,lift T (ramp_cont T) q.snd⟫ =
      T * ⟪path hk h hf 0,R k v⟫ := closure_minimal sub cs eq
  rw [form,time_pair hk h hf eu ht,time_pair hk h hf eu ht] at e
  simp only [one_mul,ramp] at e
  rw [← intervalIntegral.integral_const_mul] at e
  rw [← e,add_assoc,eq_comm,add_eq_left,← neg_eq_iff_add_eq_zero,← intervalIntegral.integral_neg]
  congr 1
  funext s
  rw [real_inner_smul_right,inner_sub_right,inner_sub_right]
  ring


/-- Uniform convergence on every positive time slab from the two spatial
approximation statements. The time test and the heat identification are internal. -/
theorem uniform_of_graph (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hs : sameGraph k) (hd : SobolevDensity k)
    {a b : ℝ} (ha : 0 < a) : UniformKernelLimit k (heatDensity hk) a b :=
  uniform_of_moments hk hc (fun _ _ h f => moment_of_graph hk hs hd h f.continuous) ha

end BirkhoffMix.Unique.Resolution

namespace BirkhoffMix.Unique.Integrated.Mollify
open Filter MeasureTheory WalkWeak Energy Averaging
open scoped Topology RealInnerProductSpace ContDiff
variable {k : ℕ} {T a : ℝ}
abbrev X (k : ℕ) := ℝ × E k
abbrev Y (k : ℕ) := ℝ × V k

abbrev vol (k : ℕ) := (volume : Measure ℝ).prod (volume : Measure (V k))

def inc (z : Y k) : X k := (z.1,z.2.val)
def chart (z : Y k) : X k := (z.1,translate 1 z.2)
def shrink (T a : ℝ) (z : X k) : X k :=
  (1-a) • z + a • (T/2,center k 1)
def region (k : ℕ) (T : ℝ) := Set.Ioo 0 T ×ˢ relativeBody k 1
def factor (k : ℕ) := ((volume (relativeBody k 1))⁻¹).toReal

lemma integral_chart {F : X k → ℝ} (hf : Continuous F) :
    (∫ z, F z ∂spacetime k T) =
      factor k * ∫ z in region k T, F (chart z) ∂vol k := by
  have hm : Measurable (chart (k := k)) :=
    (continuous_fst.prodMk (continuous_translate.comp continuous_snd)).measurable
  have e : spacetime k T = ((volume (relativeBody k 1))⁻¹ •
      ((vol k).restrict (region k T))).map chart := by
    unfold spacetime bodyUniform relativeUniform region vol
    rw [← Measure.prod_restrict,← Measure.prod_smul_right]
    simpa only [Measure.map_id] using! Measure.map_prod_map (volume.restrict (Set.Ioo 0 T))
      ((volume (relativeBody k 1))⁻¹ • volume.restrict (relativeBody k 1))
      measurable_id (continuous_translate (a := 1) (k := k)).measurable
  rw [e,integral_map hm.aemeasurable hf.aestronglyMeasurable,integral_smul_measure]
  rfl

lemma factor_pos (hk : 2 ≤ k) : 0 < factor k :=
  ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (relative_volume_lt_top _ _).ne)
    (ENNReal.inv_ne_top.mpr (relative_volume_pos (by omega : 0 < k) one_pos).ne')

def width (k : ℕ) (T : ℝ) := min (T/2) (1 / (k : ℝ))

lemma inside (ha : 0 < a) (ha' : a ≤ 1) {z y : X k} (hz : z ∈ cylinder k T)
    (h : ‖y - shrink T a z‖ < a * width k T) :
    y.1 ∈ Set.Ioo 0 T ∧ ∀ p : Cell k, 0 < y.2 p := by
  rw [Prod.norm_def,max_lt_iff] at h
  have ht := h.1.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
  change ‖y.1 - ((1-a)*z.1 + a*(T/2))‖ < _ at ht
  rw [Real.norm_eq_abs,abs_lt] at ht
  constructor
  · constructor <;> nlinarith [hz.1.1,hz.1.2]
  intro p
  have hp := (PiLp.norm_apply_le (y.2 - (shrink T a z).2) p).trans_lt
    (h.2.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le))
  change ‖y.2 p - ((1-a)*z.2 p + a*(1/k))‖ < _ at hp
  rw [Real.norm_eq_abs,abs_lt] at hp
  nlinarith [hz.2.1 p]

lemma chart_mem {z : X k} (hz : z ∈ cylinder k T) : ∃ y : Y k, chart y = z := by
  obtain ⟨v,_,hv⟩ := (show z.2 ∈ translate 1 '' relativeBody k 1 by rw [translate_image]; exact hz.2)
  exact ⟨(z.1,v),Prod.ext rfl hv⟩

lemma chart_diff (x y : Y k) :
    chart y - shrink T a (chart x) = inc (y - ((1-a) • x + a • (T/2,(0 : V k)))) := by
  apply Prod.ext
  · rfl
  change center k 1 + y.2.val - ((1-a) • (center k 1 + x.2.val) + a • center k 1) =
    y.2.val - ((1-a) • x.2.val + a • (0 : E k))
  module

lemma inc_iso (k : ℕ) : Isometry (inc (k := k)) := by
  intro x y
  rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
  rfl

structure Bump (k : ℕ) (T a : ℝ) where
  b : X k → ℝ
  smooth : ContDiff ℝ 2 b
  cpt : HasCompactSupport b
  pos : ∀ z, 0 ≤ b z
  small : ∀ z, b z ≠ 0 → ‖z‖ < a * width k T
  mass : factor k * (∫ y, b (inc y) ∂vol k) = 1

lemma bump_exists (hk : 2 ≤ k) (ht : 0 < T) (ha : 0 < a) : Nonempty (Bump k T a) := by
  let R := a * width k T
  have hr : 0 < R := by unfold R width; positivity
  let f : ContDiffBump (0 : X k) := ⟨R/2,R,half_pos hr,half_lt_self hr⟩
  have hc : Continuous (fun z : Y k => f (inc z)) := f.continuous.comp (inc_iso k).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := vol k)
    (f.hasCompactSupport.comp_isClosedEmbedding (inc_iso k).isClosedEmbedding)
  have hp : 0 < ∫ y, f (inc y) ∂vol k :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc hi (fun _ => f.nonneg)
      (f.pos_of_mem_ball (show inc (0 : Y k) ∈ Metric.ball (0 : X k) R by
        change (0 : X k) ∈ _
        simpa using hr)).ne'
  let m := factor k * ∫ y, f (inc y) ∂vol k
  have hm : 0 < m := mul_pos (factor_pos hk) hp
  refine ⟨⟨fun z => m⁻¹ * f z, contDiff_const.mul (f.contDiff (n := 2)),
    HasCompactSupport.mul_left (f := fun _ => m⁻¹) f.hasCompactSupport, fun z => mul_nonneg (by positivity) f.nonneg, ?_, ?_⟩⟩
  · intro z hz
    have h : z ∈ Function.support (⇑f) := right_ne_zero_of_mul hz
    rw [f.support_eq,Metric.mem_ball,dist_zero_right] at h
    exact h
  · rw [integral_const_mul,mul_left_comm]
    exact inv_mul_cancel₀ hm.ne'

namespace Bump
variable (P : Bump k T a)
def K (z y : X k) := P.b (y - shrink T a z)

lemma cont : Continuous (Function.uncurry P.K) := by
  unfold K Function.uncurry shrink
  exact P.smooth.continuous.comp (by fun_prop)

lemma row (ha : 0 < a) (ha' : a ≤ 1) {z : X k} (hz : z ∈ cylinder k T) :
    (∫ y, P.K z y ∂spacetime k T) = 1 := by
  have hc : Continuous (P.K z) := P.cont.comp (continuous_const.prodMk continuous_id)
  rw [integral_chart hc,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · obtain ⟨x,rfl⟩ := chart_mem hz
    simp only [K,chart_diff]
    rw [integral_sub_right_eq_self (fun y => P.b (inc y))]
    exact P.mass
  · intro y hy
    by_contra hn
    have h := inside ha ha' hz (P.small (chart y - shrink T a z) hn)
    exact hy ⟨h.1,(mem_relativeBody _).mpr (fun p => (h.2 p).le)⟩

lemma col (hk : 2 ≤ k) (ha : a ≤ 1/2) {y : X k} (hy : y ∈ cylinder k T) :
    (∫ z, P.K z y ∂spacetime k T) ≤ ((1/2 : ℝ)^Module.finrank ℝ (Y k))⁻¹ := by
  have hc : Continuous (fun z => P.K z y) := P.cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨u,rfl⟩ := chart_mem hy
  let v := u - a • (T/2,(0 : V k))
  have e (z : Y k) : P.K (chart z) (chart u) = P.b (inc (v - (1-a) • z)) := by
    rw [K,chart_diff,add_comm,← sub_sub]
  have hpos : 0 < 1-a := by linarith
  have : (vol k).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (vol k)
  have he : factor k * (∫ z : Y k, P.K (chart z) (chart u) ∂vol k) =
      ((1-a)^Module.finrank ℝ (Y k))⁻¹ := by
    simp_rw [e]
    rw [Measure.integral_comp_smul_of_nonneg (vol k) (fun z => P.b (inc (v-z))) (1-a)
      (hR := hpos.le), integral_sub_left_eq_self (fun z => P.b (inc z)),smul_eq_mul,
      mul_left_comm,P.mass,mul_one]
  have hi : Integrable (fun z : Y k => P.K (chart z) (chart u)) (vol k) := by
    by_contra hn
    rw [integral_undef hn,mul_zero] at he
    exact (by positivity : 0 < ((1-a)^Module.finrank ℝ (Y k))⁻¹).ne he
  rw [integral_chart hc]
  refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
    (Eventually.of_forall fun _ => P.pos _)) (factor_pos hk).le).trans ?_
  rw [he]
  gcongr
  linarith

lemma lipschitz : ∃ L ≥ 0, ∀ x y, |P.b y - P.b x| ≤ L * ‖y-x‖ := by
  obtain ⟨L,hL⟩ := (P.cpt.fderiv ℝ).exists_bound_of_continuous
    (P.smooth.continuous_fderiv (by norm_num))
  refine ⟨L,(norm_nonneg _).trans (hL 0),fun x y => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set (X k))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => P.smooth.differentiable (by norm_num) z) (fun z _ => hL z)
    (Set.mem_univ _) (Set.mem_univ _)

lemma lip_cpt {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Z → F}
    (hd : ContDiff ℝ 1 b) (hc : HasCompactSupport b) :
    ∃ L ≥ 0, ∀ x y, ‖b y - b x‖ ≤ L * ‖y-x‖ := by
  obtain ⟨L,hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hd.continuous_fderiv one_ne_zero)
  refine ⟨L,(norm_nonneg _).trans (hL 0),fun x y => ?_⟩
  exact (convex_univ : Convex ℝ (Set.univ : Set Z)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable one_ne_zero z) (fun z _ => hL z)
    (Set.mem_univ x) (Set.mem_univ y)

lemma diff_two {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {b : Z → ℝ}
    (hs : ContDiff ℝ 2 b) : ContDiff ℝ 1 (fderiv ℝ b) :=
  hs.fderiv_right (by rw [one_add_one_eq_two])

lemma taylor {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {b : Z → ℝ}
    (hs : ContDiff ℝ 2 b) (hc : HasCompactSupport b) :
    ∃ L ≥ 0, ∀ x h, |b (x+h) - b x - fderiv ℝ b x h| ≤ L * ‖h‖^2 := by
  obtain ⟨L,hL,hl⟩ := lip_cpt (diff_two hs) (hc.fderiv ℝ)
  refine ⟨L,hL,fun x h => ?_⟩
  have he (y) (hy : y ∈ Metric.closedBall x ‖h‖) :
      ‖fderiv ℝ b y - fderiv ℝ b x‖ ≤ L * ‖h‖ :=
    (hl x y).trans (mul_le_mul_of_nonneg_left (by rwa [Metric.mem_closedBall,dist_eq_norm] at hy) hL)
  have h1 : ‖b (x+h) - b x - fderiv ℝ b x ((x+h)-x)‖ ≤ L * ‖h‖ * ‖(x+h)-x‖ :=
    (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hs.differentiable (by norm_num) z) he
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left])
  rw [add_sub_cancel_left, Real.norm_eq_abs,mul_assoc,← sq] at h1
  exact h1

def lift (k : ℕ) : V k →L[ℝ] X k :=
  (0 : V k →L[ℝ] ℝ).prod (V k).subtypeL

def grad (x : X k) : V k :=
  (InnerProductSpace.toDual ℝ (V k)).symm ((fderiv ℝ P.b x).comp (lift k))

lemma grad_inner (x : X k) (v : V k) :
    ⟪P.grad x,v⟫ = fderiv ℝ P.b x (lift k v) := by
  change InnerProductSpace.toDual ℝ (V k) (P.grad x) v = _
  rw [grad,LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma grad_cont : Continuous P.grad := by
  have hc := P.smooth.continuous_fderiv (by norm_num)
  exact (InnerProductSpace.toDual ℝ (V k)).symm.continuous.comp (hc.clm_comp continuous_const)

lemma directional : ∃ B ≥ 0, ∀ x (g : Rectangle k) (r : ℝ),
    |P.b (x + r • lift k (direction g)) - P.b x - r * ⟪P.grad x,direction g⟫| ≤ B*r^2 := by
  obtain ⟨L,hL,hl⟩ := taylor P.smooth P.cpt
  let M := ∑ g : Rectangle k, ‖lift k (direction g)‖^2
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨L*M,by positivity,fun x g r => ?_⟩
  have h := hl x (r • lift k (direction g))
  rw [map_smul,smul_eq_mul,← P.grad_inner, norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    mul_comm (r^2),← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun g => ‖lift k (direction g)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ g)) hL) (sq_nonneg _))

def cap (k : ℕ) := ((1/2 : ℝ)^Module.finrank ℝ (Y k))⁻¹

def smoother (hk : 2 ≤ k) (ha : 0 < a) (hs : a ≤ 1/2) :
    Smoother k T (cap k) where
  K := P.K
  continuous := P.cont
  nonneg := fun _ _ => P.pos _
  row := fun _ hz => P.row ha (by linarith) hz
  col := fun _ hy => P.col hk hs hy
  compact := isCompact_Icc.prod (compact_body k 1)
  full := by
    have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Icc.prod (closed_body k 1).measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (body_ae hk).mono fun x hx => ⟨Set.Ioo_subset_Icc_self ht,hx⟩
  scale := 1-a
  D z s y := P.grad ((s,y) - shrink T a z)
  cont z := P.grad_cont.comp (continuous_id.sub continuous_const)
  inside z hz s _ y hy := (inside ha (by linarith) hz (y := (s,y)) (P.small _ hy)).2
  back := by
    intro z _
    obtain ⟨B,hB,h⟩ := P.directional
    refine ⟨B,hB,?_⟩
    intro t _ x _ g r _
    let u := (t,x) - shrink T a z
    have e : (t,x - r • (direction g).val) - shrink T a z = u + (-r) • lift k (direction g) := by
      apply Prod.ext
      · change t - _ = t - _ + (-r)*0
        simp
      change x - r • (direction g).val - _ = x - _ + (-r) • (direction g).val
      module
    simp only [K]
    rw [e]
    have he := h u g (-r)
    rw [neg_sq,neg_mul] at he
    exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp he]))
  front := by
    obtain ⟨B,hB,h⟩ := P.directional
    refine ⟨B*(1-a)^2,by positivity,?_⟩
    intro z _ g r _ _ y _
    have e : y - shrink T a (z.1,z.2 + r • (direction g).val) =
        y - shrink T a z + (-(r*(1-a))) • lift k (direction g) := by
      apply Prod.ext
      · change y.1 - ((1-a)*z.1 + a*(T/2)) = y.1 - ((1-a)*z.1 + a*(T/2)) + _ * 0
        simp
      change y.2 - ((1-a) • (z.2 + r • (direction g).val) + a • center k 1) =
        y.2 - ((1-a) • z.2 + a • center k 1) + (-(r*(1-a))) • (direction g).val
      module
    unfold K
    rw [e]
    have he := h (y-shrink T a z) g (-(r*(1-a)))
    rw [neg_sq,mul_pow,neg_mul,sub_neg_eq_add,mul_comm (r^2),← mul_assoc] at he
    exact he
  time := by
    obtain ⟨L,hL,h⟩ := P.lipschitz
    refine ⟨L*(1-a),mul_nonneg hL (by linarith),?_⟩
    intro s t _ hst _ x _ y _
    apply (h _ _).trans
    rw [sub_sub_sub_cancel_left]
    apply le_of_eq
    rw [mul_assoc]
    congr 1
    rw [Prod.norm_def]
    change max ‖(1-a)*s + a*(T/2) - ((1-a)*t + a*(T/2))‖
      ‖((1-a) • x + a • center k 1) - ((1-a) • x + a • center k 1)‖ = _
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _),add_sub_add_right_eq_sub,
      ← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-a),
      abs_of_nonpos (sub_nonpos.mpr hst),neg_sub]

end Bump

theorem hasSmoothers (hk : 2 ≤ k) : HasSmoothers k := by
  intro T ht
  let a (n : ℕ) := (1/(n+1 : ℝ))/2
  have ha (n) : 0 < a n := by unfold a; positivity
  have hs (n) : a n ≤ 1/2 := by
    unfold a
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by simp)) (by norm_num)
  have hlim : Tendsto a atTop (𝓝 0) := by
    simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)
  let P (n) := (bump_exists hk ht (ha n)).some
  refine ⟨Bump.cap k,fun n => (P n).smoother hk (ha n) (hs n),?_,?_⟩
  · change Tendsto (fun n => 1-a n) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hlim
  intro δ hδ
  let c : X k := (T/2,center k 1)
  have hc : IsCompact (cylinder k T) := isCompact_Icc.prod (compact_body k 1)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (continuous_id.sub
    (continuous_const (y := c))).continuousOn
  have hl : Tendsto (fun n => a n * (M + width k T)) atTop (𝓝 0) := by
    simpa using hlim.mul_const (M + width k T)
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with n hn
  intro x hx y _ he
  have hy := (P n).small (y - shrink T (a n) x) he
  have h : x - shrink T (a n) x = a n • (x-c) := by unfold shrink c; module
  refine (dist_triangle x (shrink T (a n) x) y).trans_lt ?_
  rw [dist_comm _ y,dist_eq_norm,dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_of_pos (ha n)]
  exact lt_trans (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hM x hx) (ha n).le) hy) (by rwa [← mul_add])

theorem sobolevDensity (hk : 2 ≤ k) : SobolevDensity k :=
  (hasSmoothers hk).density hk

theorem full_kernel_limit (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k) :
    ∃ H, KernelLimit k id H := kernel_limit hk hc (sobolevDensity hk)

end BirkhoffMix.Unique.Integrated.Mollify

theorem BirkhoffMix.Unique.Resolution.uniform_of_sameGraph {k : ℕ} (hk : 2 ≤ k)
    (hc : BirkhoffMix.UniformFiniteGaussianAndPHI k) (hs : sameGraph k)
    {a b : ℝ} (ha : 0 < a) : BirkhoffMix.UniformKernelLimit k (heatDensity hk) a b :=
  uniform_of_graph hk hc hs (Integrated.Mollify.sobolevDensity hk) ha

namespace BirkhoffMix.Unique.Resolution.Graph
open MeasureTheory Filter Set Energy WalkWeak ContinuousLinearMap
open scoped RealInnerProductSpace Topology ContDiff Convolution
variable {k : ℕ} {f : V k → ℝ} {g : V k → V k} {a : ℝ}
local notation "D" => relativeBody k 1

/-- Both cores give the same directional derivatives on the relative interior. -/
def Lines (f : V k → ℝ) (g : V k → V k) :=
  ∀ x ∈ interior (relativeBody k 1), ∀ r : Rectangle k,
    HasDerivAt (fun s : ℝ => f (x + s • direction r)) ⟪g x,direction r⟫ 0

lemma lines_smooth (h : SmoothGradient f g) : Lines f g := by
  intro x _ r
  have e := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const (direction r))
  simpa only [Pi.add_apply,zero_add,one_smul,zero_smul,add_zero, Function.comp_def,innerSL_apply_apply] using
    (h.2 _).comp_hasDerivAt 0 e

lemma lines_static {φ : E k → ℝ} {G : E k → V k} (hg : Continuous G)
    {C : ℝ} (_hc : 0 ≤ C) (h : TaylorBound 1 C (fun _ => φ) (fun _ => G)) :
    Lines (φ ∘ translate 1) (G ∘ translate 1) := by
  intro x hx r
  let v := direction r
  let y (s : ℝ) := translate 1 (x + s • v)
  let m (s : ℝ) := ⟪G (y s),v⟫
  have cy : Continuous y := continuous_translate.comp (continuous_const.add (continuous_id.smul continuous_const))
  have cm : Continuous m := (hg.comp cy).inner continuous_const
  have h0 : y 0 = translate 1 x := by simp [y]
  have hev : ∀ᶠ s : ℝ in 𝓝 0, y s ∈ Body k 1 := by
    have h0' : x + (0:ℝ) • v ∈ interior D := by simpa using hx
    exact (show Continuous (fun s : ℝ => x+s • v) by fun_prop).continuousAt
      (mem_interior_iff_mem_nhds.mp h0')
  have hb : Tendsto (fun s : ℝ => C*|s| + |m s - m 0|) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_id.abs).add
      (cm.sub continuous_const).abs).tendsto (0:ℝ) (f := fun s => C*|s| + |m s - m 0|)
  rw [hasDerivAt_iff_tendsto]
  apply squeeze_zero' (Eventually.of_forall fun s => by positivity) _ hb
  filter_upwards [hev] with s hs
  simp only [sub_zero,Real.norm_eq_abs,smul_eq_mul,Function.comp_apply]
  change |s|⁻¹ * |φ (y s) - φ (y 0) - s * ⟪G (translate 1 x),v⟫| ≤ _
  rw [← h0]
  rcases eq_or_ne s 0 with e|e
  · subst s; simp
  rw [inv_mul_le_iff₀ (abs_pos.mpr e),mul_add,← mul_assoc,mul_comm |s| C,mul_assoc,← sq,sq_abs]
  rcases lt_or_gt_of_ne e with hneg|hpos
  · have hy : y s + (-s) • v.val = y 0 := by
      simp [y,translate,add_assoc]
    have he := h 0 (by simp) (y s) hs r (-s) (by linarith)
      (by rw [show direction r = v from rfl,hy,h0]; exact (show x ∈ D from interior_subset hx))
    change |φ (y s + (-s) • v.val) - φ (y s) - -s*m s| ≤ _ at he
    rw [hy,neg_sq] at he
    have hmul := abs_le.mp (le_of_eq (abs_mul s (m s - m 0)))
    change |φ (y s) - φ (y 0) - s * m 0| ≤ _
    rw [abs_le]
    constructor <;> linarith [abs_le.mp he]
  · have hy : y 0 + s • v.val = y s := by simp [y,translate,add_assoc]
    have he := h 0 (by simp) (y 0) (by rw [h0]; exact (show x ∈ D from interior_subset hx)) r s hpos
      (by rw [show direction r = v from rfl,hy]; exact hs)
    rw [show direction r = v from rfl,hy] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))


lemma contract_mem (ha : 0 < a) (ha' : a ≤ 1) {x y : V k} (hx : x ∈ D)
    (hy : ‖y‖ < a * (1 / k)) : (1-a) • x + y ∈ interior D := by
  have h : a⁻¹ • y ∈ Metric.ball (0 : V k) (1 / k) := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha,
      inv_mul_lt_iff₀ ha]
    exact hy
  have hi := (convex_relativeBody k 1).combo_self_interior_mem_interior hx
    (interior_maximal (ball_subset_relativeBody k 1) Metric.isOpen_ball h)
    (sub_nonneg.mpr ha') ha (sub_add_cancel _ _)
  rwa [smul_inv_smul₀ ha.ne'] at hi

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def conv (p : ContDiffBump (0 : V k)) (h : V k → F) :=
  (p.normed volume ⋆[lsmul ℝ ℝ,volume] h : V k → F)

lemma conv_smooth (p : ContDiffBump (0 : V k)) {h : V k → F} (hc : Continuous h) :
    ContDiff ℝ 2 (conv p h) :=
  p.hasCompactSupport_normed.contDiff_convolution_left _ (p.contDiff_normed (n := 2))
    hc.locallyIntegrable

lemma conv_int (p : ContDiffBump (0 : V k)) {h : V k → F} (hc : Continuous h) (x : V k) :
    Integrable (fun y => p.normed volume y • h (x-y)) := by
  exact (p.continuous_normed.smul (hc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    p.hasCompactSupport_normed.smul_right

lemma lines_shift (hd : Lines f g) (x : V k) (v : Rectangle k) (s : ℝ)
    (hs : x + s • direction v ∈ interior D) :
    HasDerivAt (fun t : ℝ => f (x+t • direction v)) ⟪g (x+s • direction v),direction v⟫ s := by
  have h := hd _ hs v
  have d := (hasDerivAt_id' s).sub_const s
  have h' := (show HasDerivAt (fun t : ℝ => f (x+s • direction v + t • direction v))
    ⟪g (x+s • direction v),direction v⟫ (s-s) by rwa [sub_self]).comp (h := fun t => t-s) s d
  simp only [Function.comp_def,mul_one] at h'
  have eq (t : ℝ) : x+s • direction v + (t-s) • direction v = x+t • direction v := by module
  simpa only [eq] using h'

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000 in
/-- The contracted centre keeps every nonzero integrand in the interior,
so the derivative can be passed through the convolution. -/
lemma conv_deriv (hf : Continuous f) (hg : Continuous g) (hd : Lines f g)
    (ha : 0 < a) (ha' : a ≤ 1) (p : ContDiffBump (0 : V k)) (hp : p.rOut < a*(1/k))
    {x : V k} (hx : x ∈ D) (r : Rectangle k) :
    fderiv ℝ (conv p f) ((1-a) • x) (direction r) = ⟪conv p g ((1-a) • x),direction r⟫ := by
  let z := (1-a) • x
  let v := direction r
  let b := p.normed volume
  let I := {s : ℝ | ‖s • v‖ + p.rOut < a*(1/k)}
  have hi : I ∈ 𝓝 (0:ℝ) := (show Continuous (fun s : ℝ => ‖s • v‖ + p.rOut) by fun_prop).continuousAt
    (gt_mem_nhds (by simpa using hp : ‖(0:ℝ) • v‖ + p.rOut < a*(1/k)))
  let F₀ (s : ℝ) (y : V k) := b y * f (z + s • v - y)
  let F₁ (s : ℝ) (y : V k) := b y * ⟪g (z + s • v - y),v⟫
  have hy (y : V k) (h : b y ≠ 0) (s : ℝ) (hs : s ∈ I) :
      z + s • v - y ∈ interior D := by
    have h' : y ∈ Function.support b := h
    unfold b at h'
    rw [p.support_normed_eq,Metric.mem_ball,dist_zero_right] at h'
    rw [add_sub_assoc]
    apply contract_mem ha ha' hx
    exact (norm_sub_le _ _).trans_lt ((add_lt_add_right h' _).trans hs)
  obtain ⟨M,hM⟩ := (compact_relativeBody k 1).exists_bound_of_continuousOn
    (hg.inner (𝕜 := ℝ) (continuous_const (y := v))).continuousOn
  have hdiff : HasDerivAt (fun s => ∫ y, F₀ s y) (∫ y, F₁ 0 y) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F₀) (F' := F₁)
      hi (Eventually.of_forall fun s => (conv_int p hf (z + s • v)).aestronglyMeasurable)
      (conv_int p hf (z+(0:ℝ) • v)) ?_ ?_ (p.integrable_normed.norm.mul_const M) ?_).2
    · exact (p.continuous_normed.mul
        ((hg.comp ((continuous_const (y := z+(0:ℝ) • v)).sub continuous_id)).inner (continuous_const (y := v)))).aestronglyMeasurable
    · filter_upwards with y s hs
      change ‖b y * ⟪g (z + s • v - y),v⟫‖ ≤ ‖b y‖ * M
      by_cases h : b y = 0
      · simp [h]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _ (interior_subset (hy y h s hs))) (norm_nonneg _)
    · filter_upwards with y s hs
      by_cases h : b y = 0
      · simp only [F₀,F₁,h,zero_mul]
        exact hasDerivAt_const _ _
      simp only [F₀,F₁,add_sub_right_comm z _ y]
      apply HasDerivAt.const_mul
      exact lines_shift hd (z-y) r s (by rw [← add_sub_right_comm]; exact hy y h s hs)
  have e := (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have he : HasDerivAt (fun s : ℝ => conv p f (z+s • v)) (fderiv ℝ (conv p f) z v) 0 := by
    simpa only [Pi.add_apply,zero_add,one_smul,zero_smul,add_zero,Function.comp_def] using
      ((conv_smooth p hf).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 e
  change HasDerivAt (fun s => conv p f (z+s • v)) _ _ at hdiff
  refine (he.unique hdiff).trans ?_
  change _ = ⟪∫ y, b y • g (z-y),v⟫
  rw [real_inner_comm,← integral_inner (conv_int p hg z)]
  simp only [F₁,b,zero_smul,add_zero,real_inner_smul_right,real_inner_comm v]

def grad (f : V k → ℝ) (x : V k) :=
  (InnerProductSpace.toDual ℝ (V k)).symm (fderiv ℝ f x)

lemma grad_pair (x v : V k) : ⟪grad f x,v⟫ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

lemma smooth_pair (hf : ContDiff ℝ 2 f) : SmoothGradient f (grad f) := by
  refine ⟨(InnerProductSpace.toDual ℝ (V k)).symm.continuous.comp
    (hf.continuous_fderiv (by norm_num)),fun x => ?_⟩
  have e : innerSL ℝ (grad f x) = fderiv ℝ f x := by ext v; exact grad_pair _ _
  rw [e]
  exact (hf.differentiable (by norm_num) x).hasFDerivAt

lemma dir_ext (hk : 2 ≤ k) {u v : V k} (h : ∀ r : Rectangle k,
    ⟪u,direction r⟫ = ⟪v,direction r⟫) : u = v := by
  have e := frame hk u
  simp_rw [h] at e
  rw [frame hk] at e
  have hn : (d k : ℝ) ≠ 0 := by
    exact_mod_cast (show d k ≠ 0 by unfold d; exact pow_ne_zero _ (by omega))
  have h' := congrArg (fun x : V k => (d k : ℝ) • x) e.symm
  simpa only [smul_inv_smul₀ hn] using h'

lemma center_move (x : E k) (v : V k) (r : ℝ) :
    centered (x + r • v.val) = centered x + r • v := by
  apply Subtype.ext
  change «Π» k (x + r • v.val - center k 1) = «Π» k (x - center k 1) + r • v.val
  rw [add_sub_right_comm,map_add,map_smul,show «Π» k v.val = v.val from Submodule.starProjection_eq_self_iff.mpr v.property]

lemma compact_taylor (hf : ContDiff ℝ 2 f) :
    ∃ L ≥ 0, ∀ x ∈ D, ∀ h : V k, x+h ∈ D →
      |f (x+h) - f x - fderiv ℝ f x h| ≤ L * ‖h‖^2 := by
  have hd := Integrated.Mollify.Bump.diff_two hf
  obtain ⟨L,hL⟩ := (compact_relativeBody k 1).exists_bound_of_continuousOn
    (hd.continuous_fderiv one_ne_zero).continuousOn
  let M := max L 0
  have hm : 0 ≤ M := le_max_right _ _
  refine ⟨M,hm,fun x hx h hh => ?_⟩
  have he (y) (hy : y ∈ D ∩ Metric.closedBall x ‖h‖) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖h‖ :=
    ((convex_relativeBody k 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable one_ne_zero z)
      (fun z hz => (hL z hz).trans (le_max_left L 0)) hx hy.1).trans
        (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy.2) hm)
  have h1 := ((convex_relativeBody k 1).inter (convex_closedBall x ‖h‖)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by norm_num) z) he
    ⟨hx,Metric.mem_closedBall_self (norm_nonneg _)⟩
    (show x+h ∈ _ from ⟨hh,by simp [Metric.mem_closedBall,dist_eq_norm]⟩)
  rw [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at h1
  exact h1

lemma smooth_static (hf : ContDiff ℝ 2 f) :
    ∃ C ≥ 0, TaylorBound 1 C (fun _ => f ∘ centered) (fun _ => grad f ∘ centered) := by
  obtain ⟨L,hL,hl⟩ := compact_taylor hf
  let M := ∑ r : Rectangle k, ‖direction r‖^2
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨L*M,by positivity,?_⟩
  intro t _ x hx r s _ hy
  have h := hl _ (centered_mem hx) (s • direction r) (by rw [← center_move]; exact centered_mem hy)
  simp only [Function.comp_apply,center_move,grad_pair]
  rw [map_smul,smul_eq_mul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm (s^2),← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun r => ‖direction r‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ r)) hL) (sq_nonneg _))

def shrink (n : ℕ) : ℝ := 1/(n+1:ℝ)
lemma shrink_pos (n : ℕ) : 0 < shrink n := by unfold shrink; positivity
lemma shrink_le (n : ℕ) : shrink n ≤ 1 :=
  (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)

def bump (hk : 2 ≤ k) (n : ℕ) : ContDiffBump (0 : V k) :=
  let b := shrink n * (1/(k:ℝ))
  have h : 0 < b := mul_pos (shrink_pos n) (by positivity)
  ⟨b/2/2,b/2,half_pos (half_pos h),half_lt_self (half_pos h)⟩

lemma bump_size (hk : 2 ≤ k) (n : ℕ) : (bump hk n).rOut < shrink n * (1/(k:ℝ)) :=
  half_lt_self (mul_pos (shrink_pos n) (by positivity))

def approx (hk : 2 ≤ k) (h : V k → F) (n : ℕ) (x : V k) :=
  conv (bump hk n) h ((1-shrink n) • x)

lemma approx_smooth (hk : 2 ≤ k) {h : V k → F} (hc : Continuous h) (n : ℕ) :
    ContDiff ℝ 2 (approx hk h n) :=
  (conv_smooth _ hc).comp ((contDiff_const (c := (1-shrink n : ℝ))).smul contDiff_id)

lemma approx_grad (hk : 2 ≤ k) (hf : Continuous f) (hg : Continuous g) (hd : Lines f g)
    (n : ℕ) {x : V k} (hx : x ∈ D) :
    grad (approx hk f n) x = (1-shrink n) • approx hk g n x := by
  let r := 1-shrink n
  let p := bump hk n
  have e := ((conv_smooth p hf).differentiable (by norm_num) (r • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  apply dir_ext hk
  intro i
  rw [grad_pair,real_inner_smul_left]
  change fderiv ℝ (conv p f ∘ (fun z => r • z)) x _ = r * ⟪conv p g (r • x),_⟫
  rw [e.fderiv]
  change fderiv ℝ (conv p f) (r • x) (r • direction i) = _
  rw [map_smul,smul_eq_mul,conv_deriv hf hg hd (shrink_pos n) (shrink_le n) p (bump_size hk n) hx]

lemma approx_close [CompleteSpace F] (hk : 2 ≤ k) {h : V k → F} (hc : Continuous h)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ D, dist (approx hk h n x) (h x) ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_relativeBody k 1).uniformContinuousOn_of_continuous hc.continuousOn) (ε/2) (half_pos he)
  obtain ⟨M,hM⟩ := (compact_relativeBody k 1).exists_bound_of_continuousOn continuous_id.continuousOn
  have ht : Tendsto shrink atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl (c : ℝ) : ∀ᶠ n in atTop, shrink n * c < δ :=
    (show Tendsto (fun n => shrink n * c) atTop (𝓝 0) by simpa using ht.mul_const c).eventually
      (gt_mem_nhds hδ)
  filter_upwards [hl M,hl (1/k)] with n hn hn'
  intro x hx
  let z := (1-shrink n) • x
  have hball (y : V k) (hy : y ∈ Metric.ball z (bump hk n).rOut) : y ∈ D := by
    rw [Metric.mem_ball,dist_eq_norm] at hy
    have e := contract_mem (shrink_pos n) (shrink_le n) hx (hy.trans (bump_size hk n))
    change z + (y-z) ∈ interior D at e
    rw [show z+(y-z) = y by module] at e
    exact interior_subset e
  have hz := hball z (Metric.mem_ball_self (bump hk n).rOut_pos)
  have h₁ : dist (approx hk h n x) (h z) ≤ ε/2 := by
    apply ContDiffBump.dist_normed_convolution_le (φ := bump hk n) (μ := volume) hc.aestronglyMeasurable
    intro y hy
    exact (hd _ (hball _ hy) _ hz (lt_trans hy ((bump_size hk n).trans hn'))).le
  have h₂ : dist z x < δ := by
    rw [dist_eq_norm,show z-x = -shrink n • x by unfold z; module,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (shrink_pos n)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM x hx) (shrink_pos n).le) hn
  exact (dist_triangle _ (h z) _).trans ((add_le_add h₁ (hd z hz x hx h₂).le).trans
    (by linarith))

lemma approx_lp [CompleteSpace F] (hk : 2 ≤ k) {h : V k → F} (hc : Continuous h)
    {u : Lp F 2 (relativeUniform k 1)} {w : ℕ → Lp F 2 (relativeUniform k 1)}
    (hu : ∀ᵐ x ∂relativeUniform k 1, u x = h x)
    (hw : ∀ n, ∀ᵐ x ∂relativeUniform k 1, w n x = approx hk h n x) :
    Tendsto w atTop (𝓝 u) := by
  have := relativeUniform_prob (by omega : 0 < k) one_pos
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [approx_close hk hc (half_pos he)] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  have hb : ∀ᵐ x ∂relativeUniform k 1, ‖(w n - u) x‖ ≤ ε/2 := by
    filter_upwards [Lp.coeFn_sub (w n) u,hw n,hu,ae_relativeBody] with x hx hw' hu' hm
    rw [hx,Pi.sub_apply,hw',hu',← dist_eq_norm]
    exact hn _ hm
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (half_pos he).le hb

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
lemma common (hk : 2 ≤ k) (hf : Continuous f) (hg : Continuous g) (hd : Lines f g)
    {p : PairSpace k} (hp : ∀ᵐ x ∂relativeUniform k 1, p.fst x = f x)
    (hp' : ∀ᵐ x ∂relativeUniform k 1, p.snd x = g x) :
    p ∈ closure (staticCore k ∩ (smoothHeatGraph k 1 : Set (PairSpace k))) := by
  have hk0 : 0 < k := by omega
  let u (n : ℕ) := continuous_memLp_relativeUniform hk0 one_pos (approx_smooth hk hf n).continuous
  let w (n : ℕ) := continuous_memLp_relativeUniform hk0 one_pos (approx_smooth hk hg n).continuous
  let dG (n : ℕ) := grad (approx hk f n)
  have hdG (n) : SmoothGradient (approx hk f n) (dG n) := smooth_pair (approx_smooth hk hf n)
  let v (n : ℕ) := continuous_memLp_relativeUniform hk0 one_pos (hdG n).1
  let P (n) := heatGraphPair (u n) (v n)
  have e (n) : (v n).toLp _ = (1-shrink n) • (w n).toLp _ := by
    apply Lp.ext
    filter_upwards [(v n).coeFn_toLp,Lp.coeFn_smul (1-shrink n) ((w n).toLp _),
      (w n).coeFn_toLp,ae_relativeBody] with x h1 h2 h3 hx
    rw [h1,h2,Pi.smul_apply,h3]
    exact approx_grad hk hf hg hd n hx
  have h₁ := approx_lp hk hf (w := fun n => (u n).toLp _) hp (fun n => (u n).coeFn_toLp)
  have h₂ := approx_lp hk hg (w := fun n => (w n).toLp _) hp' (fun n => (w n).coeFn_toLp)
  have h₃ : Tendsto (fun n => (v n).toLp _) atTop (𝓝 p.snd) := by
    simp_rw [e]
    have hs : Tendsto shrink atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero,one_smul] using ((tendsto_const_nhds (x := (1:ℝ))).sub hs).smul h₂
  have hP : Tendsto P atTop (𝓝 p) :=
    ((WithLp.prod_continuous_toLp 2 (HeatL2 k 1) (Lp (V k) 2 (relativeUniform k 1))).tendsto
      (p.fst,p.snd)).comp (h₁.prodMk_nhds h₃)
  apply mem_closure_of_tendsto hP
  refine Eventually.of_forall fun n => ⟨?_,_,_,u n,v n,hdG n,rfl⟩
  refine ⟨approx hk f n ∘ centered,dG n ∘ centered,
    (approx_smooth hk hf n).continuous.comp continuous_centered,
    (hdG n).1.comp continuous_centered,smooth_static (approx_smooth hk hf n),?_,?_⟩
  · simp only [Function.comp_apply,centered_translate]
    exact (u n).coeFn_toLp
  · simp only [Function.comp_apply,centered_translate]
    exact (v n).coeFn_toLp

/-- Approximation in the common core identifies the two closed graphs. -/
theorem same_graph (hk : 2 ≤ k) : sameGraph k := by
  change closure (staticCore k) = closure (smoothHeatGraph k 1 : Set (PairSpace k))
  apply le_antisymm <;> apply closure_minimal _ isClosed_closure
  · rintro p ⟨φ,G,hφ,hG,⟨C,hC,hb⟩,he,he'⟩
    exact closure_mono inter_subset_right (common hk (hφ.comp continuous_translate)
      (hG.comp continuous_translate) (lines_static hG hC hb) (p := p) he he')
  · rintro p ⟨f,g,hf,hg,hs,rfl⟩
    exact closure_mono inter_subset_left (common hk (continuous_iff_continuousAt.mpr fun x => (hs.2 x).continuousAt)
      hs.1 (lines_smooth hs) (p := heatGraphPair hf hg) hf.coeFn_toLp hg.coeFn_toLp)

theorem uniform_limit (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    {a b : ℝ} (ha : 0 < a) : UniformKernelLimit k (heatDensity hk) a b :=
  uniform_of_sameGraph hk hc (same_graph hk) ha

end BirkhoffMix.Unique.Resolution.Graph

namespace BirkhoffMix.Unique

/-- Uniform convergence at all positive times on each bounded slab,
including endpoints and starts on arbitrary faces. -/
theorem uniformKernelLimit {k : ℕ} (hk : 2 ≤ k) (a b : ℝ) (ha : 0 < a) :
    UniformKernelLimit k (heatDensity hk) a b :=
  Resolution.Graph.uniform_limit hk (uniformFiniteGaussianAndPHI k hk) ha

end BirkhoffMix.Unique
