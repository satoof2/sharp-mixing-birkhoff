module
public import BirkhoffMix.Salez
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section
noncomputable section
namespace BirkhoffMix.Salez
open MeasureTheory Filter Set
open scoped InnerProductSpace NNReal Topology
variable {k : ℕ} {b : ℝ} {hk : 0 < k} {hb : 0 < b}

private theorem pair_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : V k → E} (hu : MemLp u 2 (relativeUniform k b))
    (hv : MemLp v 2 (relativeUniform k b)) :
    ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x, ⟪u x, v x⟫_ℝ ∂relativeUniform k b := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- The generator identity extends to every test in the closed energy graph. -/
theorem weakForm (hk : 0 < k) (hb : 0 < b) {f : V k → ℝ} (hf : f ∈ tests hk hb) :
    ∃ g, HeatSobolev b f g ∧ MemLp (laplacian hk hb f) 2 (relativeUniform k b) ∧
      ∀ v w, HeatSobolev b v w →
        (∫ x, laplacian hk hb f x * v x ∂relativeUniform k b) =
          -(∫ x, ⟪g x, w x⟫_ℝ ∂relativeUniform k b) := by
  obtain ⟨⟨u,hu⟩,ef,el⟩ := graph hk hb f hf
  obtain ⟨z,hz⟩ : u ∈ (neumannResolventL2 k b).range := hu
  subst u
  let p := neumannResolventPair k b z
  let a := neumannLaplacianL2 hk hb ⟨neumannResolventL2 k b z, ⟨z,rfl⟩⟩
  have ef' : f =ᵐ[relativeUniform k b] p.fst := ef
  have el' : laplacian hk hb f =ᵐ[relativeUniform k b] a := el
  have hl := (Lp.memLp a).ae_eq el'.symm
  refine ⟨p.snd,?_,hl,?_⟩
  · have fi := (Lp.memLp p.fst).ae_eq ef'.symm
    apply (neumannGraph_mem_iff_heatSobolev hk hb fi (Lp.memLp p.snd)).mp
    have eq : fi.toLp f = p.fst := Lp.ext (fi.coeFn_toLp.trans ef')
    rw [heatGraphPair,eq,Lp.toLp_coeFn]
    exact neumannResolventPair_mem z
  intro v w hv
  have h := neumannLaplacianL2_form hk hb z
    ((neumannGraph_mem_iff_heatSobolev hk hb hv.1 hv.2.1).mpr hv)
  change ⟪a,hv.1.toLp v⟫_ℝ = -⟪p.snd,hv.2.1.toLp w⟫_ℝ at h
  have eq : hl.toLp _ = a := Lp.ext (hl.coeFn_toLp.trans el')
  rw [← eq,← Lp.toLp_coeFn p.snd (Lp.memLp p.snd),pair_inner,pair_inner] at h
  simpa only [Real.inner_apply] using h

/-- A weak identity on smooth pairs determines both domain membership
and the value of the generator on the chosen representative. -/
theorem ofWeakForm (hk : 0 < k) (hb : 0 < b) {f l : V k → ℝ} {g : V k → V k}
    {K : ℝ≥0} (lip : LipschitzOnWith K f (relativeBody k b))
    (hf : HeatSobolev b f g) (hl : MemLp l 2 (relativeUniform k b))
    (form : ∀ v w, SmoothGradient v w →
      (∫ x, l x * v x ∂relativeUniform k b) = -(∫ x, ⟪g x,w x⟫_ℝ ∂relativeUniform k b)) :
    f ∈ tests hk hb ∧ laplacian hk hb f =ᵐ[relativeUniform k b] l := by
  let a := hf.1.toLp f
  let d := hl.toLp l
  let p := heatGraphPair hf.1 hf.2.1
  have eq : neumannResolventPair k b (a-d) = p := by
    apply neumannResolventPair_unique _ ((neumannGraph_mem_iff_heatSobolev hk hb _ _).mpr hf)
    have closed : IsClosed {v : HeatGraphSpace k b | ⟪p,v⟫_ℝ = ⟪a-d,v.fst⟫_ℝ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    apply closure_minimal _ closed
    rintro _ ⟨v,w,hv,hw,hs,rfl⟩
    simp only [mem_ofPred_eq,WithLp.prod_inner_apply,inner_sub_left]
    change ⟪a,hv.toLp v⟫_ℝ + ⟪hf.2.1.toLp g,hw.toLp w⟫_ℝ =
      ⟪a,hv.toLp v⟫_ℝ - ⟪hl.toLp l,hv.toLp v⟫_ℝ
    rw [pair_inner hf.2.1,pair_inner hl]
    have h := form v w hs
    simp only [Real.inner_apply] at h ⊢
    linarith
  have resol : neumannResolventL2 k b (a-d) = a := congrArg (fun z => z.fst) eq
  have mem : f ∈ tests hk hb := ⟨⟨K,lip⟩,⟨a,⟨a-d,resol⟩⟩,hf.1.coeFn_toLp.symm⟩
  obtain ⟨u,eu,el⟩ := graph hk hb f mem
  have same : u = ⟨neumannResolventL2 k b (a-d),⟨a-d,rfl⟩⟩ := by
    apply Subtype.ext
    change (u : HeatL2 k b) = neumannResolventL2 k b (a-d)
    rw [resol]
    exact Lp.ext (eu.symm.trans hf.1.coeFn_toLp.symm)
  rw [same] at el
  change laplacian hk hb f =ᵐ[relativeUniform k b]
    (neumannLaplacianL2 hk hb ⟨neumannResolventL2 k b (a-d),⟨a-d,rfl⟩⟩ : HeatL2 k b) at el
  rw [neumannLaplacianL2_apply_resolvent,resol,sub_sub_cancel] at el
  exact ⟨mem,el.trans hl.coeFn_toLp⟩

private theorem inner_integrable {g w : V k → V k}
    (hg : MemLp g 2 (relativeUniform k b)) (hw : MemLp w 2 (relativeUniform k b)) :
    Integrable (fun x => ⟪g x,w x⟫_ℝ) (relativeUniform k b) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hw.toLp w)).congr
  filter_upwards [hg.coeFn_toLp,hw.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem smooth_memLp (hk : 0 < k) (hb : 0 < b)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : V k → E} (h : Continuous f) :
    MemLp f 2 (relativeUniform k b) := by
  have := relativeUniform_prob hk hb
  obtain ⟨C,hC⟩ := (compact_relativeBody k b).exists_bound_of_continuousOn h.continuousOn
  have support : ∀ᵐ x ∂relativeUniform k b, x ∈ relativeBody k b :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
  exact MemLp.of_bound h.aestronglyMeasurable C (support.mono hC)

/-- Testing against the product of the first derivative and a smooth test
transfers the weak Laplacian identity to the composition. -/
theorem composeWeakForm (hk : 0 < k) (hb : 0 < b)
    {f l F A B : V k → ℝ} {g : V k → V k} {K : ℝ≥0}
    (hf : HeatSobolev b f g) (hl : MemLp l 2 (relativeUniform k b))
    (form : ∀ v w, HeatSobolev b v w →
      (∫ x, l x * v x ∂relativeUniform k b) = -(∫ x, ⟪g x,w x⟫_ℝ ∂relativeUniform k b))
    (lip : LipschitzOnWith K F (relativeBody k b))
    (comp : HeatSobolev b F (fun x => A x • g x))
    (prod : ∀ v w, SmoothGradient v w → HeatSobolev b (fun x => A x * v x)
      (fun x => A x • w x + (B x * v x) • g x))
    (rhs : MemLp (fun x => A x * l x + B x * ‖g x‖^2) 2 (relativeUniform k b)) :
    F ∈ tests hk hb ∧ laplacian hk hb F =ᵐ[relativeUniform k b]
      fun x => A x * l x + B x * ‖g x‖^2 := by
  apply ofWeakForm hk hb lip comp rhs
  intro v w hs
  have hv := smooth_memLp hk hb (show Continuous v from
    continuous_iff_continuousAt.mpr fun x => (hs.2 x).continuousAt)
  have hw := smooth_memLp hk hb hs.1
  have hp := prod v w hs
  have h := form _ _ hp
  rw [← add_eq_zero_iff_eq_neg,← integral_add (f := fun x => l x * (A x * v x)) (hl.integrable_mul hp.1)
    (inner_integrable hf.2.1 hp.2.1)] at h
  rw [← add_eq_zero_iff_eq_neg,← integral_add (f := fun x => (A x * l x + B x * ‖g x‖^2) * v x) (rhs.integrable_mul hv)
    (inner_integrable comp.2.1 hw)]
  refine Eq.trans (integral_congr_ae ?_) h
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [inner_add_right]
  erw [real_inner_smul_left (g x) (w x) (A x),real_inner_smul_right (g x) (w x) (A x),
    real_inner_smul_right (g x) (g x) (B x * v x),real_inner_self_eq_norm_sq]
  ring

private theorem body_ae : ∀ᵐ x ∂relativeUniform k b, x ∈ relativeBody k b :=
  Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _

private theorem mul_mem {f l : V k → ℝ}
    (hf : ContinuousOn f (relativeBody k b)) (hl : MemLp l 2 (relativeUniform k b)) :
    MemLp (fun x => f x * l x) 2 (relativeUniform k b) := by
  obtain ⟨C,hC⟩ := (compact_relativeBody k b).exists_bound_of_continuousOn hf
  have hm := hf.aestronglyMeasurable (μ := relativeUniform k b)
    (compact_relativeBody k b).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (body_ae (k := k) (b := b))] at hm
  apply (hl.norm.const_mul C).mono' (hm.mul hl.aestronglyMeasurable)
  filter_upwards [body_ae (k := k) (b := b)] with x hx
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private theorem lip_comp {f : V k → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (relativeBody k b)) {Φ dΦ : ℝ → ℝ}
    (hd : ∀ x ∈ relativeBody k b, HasDerivAt Φ (dΦ (f x)) (f x))
    (hc : ContinuousOn dΦ (f '' relativeBody k b)) :
    ∃ M : ℝ≥0, LipschitzOnWith M (Φ ∘ f) (relativeBody k b) := by
  have cv := ((convex_relativeBody k b).isPreconnected.image f hf.continuousOn).convex
  obtain ⟨C,hC⟩ := ((compact_relativeBody k b).image_of_continuousOn
    hf.continuousOn).exists_bound_of_continuousOn hc
  have h : LipschitzOnWith C.toNNReal Φ (f '' relativeBody k b) := by
    apply cv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := dΦ)
    · rintro _ ⟨x,hx,rfl⟩
      exact (hd x hx).hasDerivWithinAt
    · intro x hx
      exact NNReal.coe_le_coe.mp ((hC x hx).trans (Real.le_coe_toNNReal C))
  exact ⟨_,h.comp hf (mapsTo_image _ _)⟩

private theorem transfer {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : V k → E} {us : ℕ → V k → E} {v : V k → F} {vs : ℕ → V k → F} {C : ℝ}
    (hu : MemLp u 2 (relativeUniform k b))
    (ht : Tendsto (fun n => eLpNorm (us n - u) 2 (relativeUniform k b)) atTop (𝓝 0))
    (hm : AEStronglyMeasurable v (relativeUniform k b))
    (hms : ∀ n, AEStronglyMeasurable (vs n) (relativeUniform k b))
    (h : ∀ x ∈ relativeBody k b, ‖v x‖ ≤ C * ‖u x‖)
    (hd : ∀ n, ∀ x ∈ relativeBody k b, ‖vs n x - v x‖ ≤ C * ‖us n x - u x‖) :
    MemLp v 2 (relativeUniform k b) ∧
    Tendsto (fun n => eLpNorm (vs n - v) 2 (relativeUniform k b)) atTop (𝓝 0) := by
  refine ⟨(hu.norm.const_mul C).mono' hm (body_ae.mono h),?_⟩
  have lim := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => bot_le) (fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hms n).sub hm) (body_ae.mono (hd n)) _)

/-- Multiplication by a smooth test preserves the closed graph. -/
theorem productSmooth {f : V k → ℝ} {g : V k → V k} (hf : HeatSobolev b f g)
    (v : V k → ℝ) (w : V k → V k) (hs : SmoothGradient v w) :
    HeatSobolev b (fun x => f x * v x) (fun x => f x • w x + v x • g x) := by
  obtain ⟨fi,gi,fs,gs,s,t,u⟩ := hf
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hs.2 x).continuousAt
  have cf (n) : Continuous (fs n) :=
    continuous_iff_continuousAt.mpr fun x => ((s n).2 x).continuousAt
  obtain ⟨A,hA⟩ := (compact_relativeBody k b).exists_bound_of_continuousOn cv.continuousOn
  obtain ⟨B,hB⟩ := (compact_relativeBody k b).exists_bound_of_continuousOn hs.1.continuousOn
  have m := transfer (v := fun x => f x * v x) (vs := fun n x => fs n x * v x) (C := A)
    fi t (fi.aestronglyMeasurable.mul cv.aestronglyMeasurable)
    (fun n => ((cf n).mul cv).aestronglyMeasurable)
    (fun x hx => by rw [norm_mul,mul_comm]; gcongr; exact hA x hx)
    (fun n x hx => by rw [← sub_mul,norm_mul,mul_comm]; gcongr; exact hA x hx)
  let p (n : ℕ) (x : V k) := fs n x • w x
  let q (n : ℕ) (x : V k) := v x • gs n x
  let a (x : V k) := f x • w x
  let d (x : V k) := v x • g x
  have mp (n) : AEStronglyMeasurable (p n) (relativeUniform k b) :=
    ((cf n).smul hs.1).aestronglyMeasurable
  have mq (n) : AEStronglyMeasurable (q n) (relativeUniform k b) :=
    (cv.smul (s n).1).aestronglyMeasurable
  have i := transfer (v := a) (vs := p) (C := B) fi t
    (fi.aestronglyMeasurable.smul hs.1.aestronglyMeasurable) mp
    (fun x hx => by unfold a; rw [norm_smul,mul_comm]; gcongr; exact hB x hx)
    (fun n x hx => by unfold p a; rw [← sub_smul,norm_smul,mul_comm]; gcongr; exact hB x hx)
  have j := transfer (v := d) (vs := q) (C := A) gi u
    (cv.aestronglyMeasurable.smul gi.aestronglyMeasurable) mq
    (fun x hx => by unfold d; rw [norm_smul]; gcongr; exact hA x hx)
    (fun n x hx => by unfold q d; rw [← smul_sub,norm_smul]; gcongr; exact hA x hx)
  refine ⟨m.1,i.1.add j.1,fun n x => fs n x * v x,fun n => p n + q n,?_,m.2,?_⟩
  · intro n
    refine ⟨((cf n).smul hs.1).add (cv.smul (s n).1),fun x => ?_⟩
    convert ((s n).2 x).mul (hs.2 x) using 1
    ext y
    simp [p,q]
  · have lim := i.2.add j.2
    rw [zero_add] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => bot_le) ?_
    intro n
    change eLpNorm (p n + q n - (a+d)) 2 _ ≤ _
    rw [add_sub_add_comm]
    exact eLpNorm_add_le (by norm_num)

/-- Reduction to first-order Sobolev calculus. The postcomposition rule
only needs a continuous first derivative on the compact image. -/
theorem chainOfSobolev (hk : 0 < k) (hb : 0 < b)
    (identify : ∀ {f g} {K : ℝ≥0}, LipschitzOnWith K f (relativeBody k b) →
      HeatSobolev b f g → ∀ᵐ x ∂relativeUniform k b, ‖g x‖ = ‖fderiv ℝ f x‖)
    (post : ∀ {f g} {K : ℝ≥0}, LipschitzOnWith K f (relativeBody k b) →
      HeatSobolev b f g → ∀ Φ dΦ : ℝ → ℝ,
      (∀ x ∈ relativeBody k b, HasDerivAt Φ (dΦ (f x)) (f x)) →
      ContinuousOn dΦ (f '' relativeBody k b) →
      HeatSobolev b (Φ ∘ f) (fun x => dΦ (f x) • g x)) :
    Chain hk hb := by
  have := relativeUniform_prob hk hb
  intro f hf Φ dΦ ddΦ h1 h2 hc
  obtain ⟨K,hK⟩ := hf.1
  obtain ⟨g,hg,hl,form⟩ := weakForm hk hb hf
  have hd : ContinuousOn dΦ (f '' relativeBody k b) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h2 x hx).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := lip_comp hK h1 hd
  have normEq := identify hK hg
  have sq : MemLp (fun x => ‖g x‖^2) 2 (relativeUniform k b) := by
    apply MemLp.of_bound ((hg.2.1.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable) ((K : ℝ)^2)
    have out : ∀ᵐ x ∂relativeUniform k b, x ∉ frontier (relativeBody k b) := by
      rw [ae_iff]
      simpa using relativeUniform_frontier k b
    filter_upwards [body_ae (k := k) (b := b),normEq,out] with x hx he ho
    have nh : relativeBody k b ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (by
      by_contra hn
      exact ho ⟨subset_closure hx,hn⟩)
    rw [Real.norm_of_nonneg (sq_nonneg _),he]
    exact pow_le_pow_left₀ (norm_nonneg (fderiv ℝ f x)) (norm_fderiv_le_of_lipschitzOn ℝ nh hK) 2
  have rhs := (mul_mem (hd.comp hK.continuousOn (mapsTo_image _ _)) hl).add
    (mul_mem (hc.comp hK.continuousOn (mapsTo_image _ _)) sq)
  have pr (v w) (hs : SmoothGradient v w) :
      HeatSobolev b (fun x => dΦ (f x) * v x)
        (fun x => dΦ (f x) • w x + (ddΦ (f x) * v x) • g x) := by
    simpa only [Function.comp_apply,smul_smul,mul_comm] using
      productSmooth (post hK hg dΦ ddΦ h2 hc) v w hs
  obtain ⟨mem,eq⟩ := composeWeakForm hk hb hg hl form hM
    (post hK hg Φ dΦ h1 hd) pr rhs
  refine ⟨mem,?_⟩
  filter_upwards [eq,normEq] with x hx ex
  exact hx.trans (by rw [ex])

/-- Extend the derivative by projection and integrate it. This also covers
a singleton image, where the derivative is not determined by the values. -/
private theorem extendDerivative {s : Set ℝ} (hs : IsCompact s) (cv : Convex ℝ s)
    (ne : s.Nonempty) {Φ D : ℝ → ℝ} (hd : ∀ x ∈ s, HasDerivAt Φ (D x) x)
    (hc : ContinuousOn D s) :
    ∃ F G : ℝ → ℝ, Continuous G ∧ (∀ x, HasDerivAt F (G x) x) ∧
      (∃ C : ℝ, ∀ x, ‖G x‖ ≤ C) ∧ EqOn F Φ s ∧ EqOn G D s := by
  let p := Skorokhod.project ne hs.isComplete cv
  have mem (x) : p x ∈ s := Skorokhod.project_mem _ _ _ x
  have cp : Continuous p := (Skorokhod.project_lipschitz _ _ _).continuous
  let G := D ∘ p
  have cg : Continuous G := hc.comp_continuous cp mem
  have same : EqOn G D s := fun x hx => congrArg D (Skorokhod.project_eq_self ne hs.isComplete cv hx)
  obtain ⟨a,ha⟩ := ne
  let F (x : ℝ) := (∫ t in a..x, G t) + Φ a
  have df (x) : HasDerivAt F (G x) x :=
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).add_const _
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨F,G,cg,df,⟨C,fun x => hC _ (mem x)⟩,?_,same⟩
  have zero (x) (hx : x ∈ s) : HasDerivWithinAt (F - Φ) 0 s x := by
    have h := (df x).sub (hd x hx)
    rw [same hx,sub_self] at h
    exact h.hasDerivWithinAt
  intro x hx
  have e := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0) zero
    (C := 0) (fun _ _ => by simp) ha hx
  have fa : F a = Φ a := by simp [F]
  simp only [Pi.sub_apply,fa,sub_self,sub_zero,zero_mul] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

private theorem weightedLimit (hk : 0 < k) (hb : 0 < b)
    {g : V k → V k} {gs : ℕ → V k → V k}
    (gi : MemLp g 2 (relativeUniform k b))
    (gt : Tendsto (fun n => eLpNorm (gs n - g) 2 (relativeUniform k b)) atTop (𝓝 0))
    {a : V k → ℝ} {u : ℕ → V k → ℝ} {C : ℝ}
    (am : AEStronglyMeasurable a (relativeUniform k b))
    (um : ∀ n, Continuous (u n)) (gm : ∀ n, Continuous (gs n))
    (ab : ∀ x, ‖a x‖ ≤ C) (ub : ∀ n x, ‖u n x‖ ≤ C)
    (lim : ∀ᵐ x ∂relativeUniform k b, Tendsto (fun n => u n x) atTop (𝓝 (a x))) :
    MemLp (a • g) 2 (relativeUniform k b) ∧
    Tendsto (fun n => eLpNorm (u n • gs n - a • g) 2 (relativeUniform k b)) atTop (𝓝 0) := by
  have := relativeUniform_prob hk hb
  have bound (x) : ‖(a • g) x‖ ≤ C * ‖g x‖ := by
    change ‖a x • g x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (ab x) (norm_nonneg _)
  have m := (gi.norm.const_mul C).mono' (am.smul gi.aestronglyMeasurable)
    (Eventually.of_forall bound)
  let z (n : ℕ) := u n • g
  have mz (n) : AEStronglyMeasurable (z n) (relativeUniform k b) :=
    (um n).aestronglyMeasurable.smul gi.aestronglyMeasurable
  have ui : UnifIntegrable z 2 (relativeUniform k b) := by
    have h : UnifIntegrable (fun _ : ℕ => fun x => C * ‖g x‖) 2 (relativeUniform k b) :=
      unifIntegrable_const (by norm_num) (by norm_num) (gi.norm.const_mul C)
    unfold UnifIntegrable at *
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) ?_
    intro ε
    apply iSup_mono
    intro n
    apply iSup_mono
    intro s
    apply iSup_mono
    intro _
    apply eLpNorm_mono (mz n).restrict
    intro x
    change ‖u n x • g x‖ ≤ ‖C * ‖g x‖‖
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (ub n x) (norm_nonneg _)).trans (le_abs_self _)
  have t := tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) mz m ui
    (lim.mono fun x hx => hx.smul (tendsto_const_nhds (x := g x)))
  have e : Tendsto (fun n => eLpNorm (u n • gs n - z n) 2 (relativeUniform k b)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul gt (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
    intro n
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((((um n).smul (gm n)).aestronglyMeasurable).sub (mz n))
    apply Eventually.of_forall
    intro x
    change ‖u n x • gs n x - u n x • g x‖ ≤ C * ‖gs n x - g x‖
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_right (ub n x) (norm_nonneg _)
  have h := e.add t
  rw [zero_add] at h
  refine ⟨m,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_⟩
  intro n
  exact (congrArg (fun v => eLpNorm v 2 (relativeUniform k b))
    (sub_add_sub_cancel (u n • gs n) (z n) (a • g))).symm.le.trans (eLpNorm_add_le (by norm_num))

/-- Sobolev chain rule on the image of a Lipschitz representative. -/
theorem postcompose (hk : 0 < k) (hb : 0 < b)
    {f : V k → ℝ} {g : V k → V k} {K : ℝ≥0}
    (lip : LipschitzOnWith K f (relativeBody k b)) (hf : HeatSobolev b f g)
    (Φ D : ℝ → ℝ) (hd : ∀ x ∈ relativeBody k b, HasDerivAt Φ (D (f x)) (f x))
    (hc : ContinuousOn D (f '' relativeBody k b)) :
    HeatSobolev b (Φ ∘ f) (fun x => D (f x) • g x) := by
  have := relativeUniform_prob hk hb
  have cv := ((convex_relativeBody k b).isPreconnected.image f lip.continuousOn).convex
  have co := (compact_relativeBody k b).image_of_continuousOn lip.continuousOn
  have ne : (f '' relativeBody k b).Nonempty :=
    ⟨f 0,0,interior_subset (zero_mem_interior_relativeBody hk hb),rfl⟩
  obtain ⟨F,G,cg,df,⟨C,bound⟩,eqF,eqG⟩ := extendDerivative (Φ := Φ) co cv ne
    (by rintro _ ⟨x,hx,rfl⟩; exact hd x hx) hc
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have ef : F ∘ f =ᵐ[relativeUniform k b] Φ ∘ f :=
    body_ae.mono fun x hx => eqF (mem_image_of_mem _ hx)
  have eg : (G ∘ f) • g =ᵐ[relativeUniform k b] (fun x => D (f x) • g x) :=
    body_ae.mono fun x hx => congrArg (fun r : ℝ => r • g x) (eqG (mem_image_of_mem _ hx))
  obtain ⟨fi,gi,fs,gs,s,t,u⟩ := hf
  obtain ⟨σ,mono,ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) t).exists_seq_tendsto_ae
  have cfs (n) : Continuous (fs n) :=
    continuous_iff_continuousAt.mpr fun x => ((s n).2 x).continuousAt
  obtain ⟨mi,mt⟩ := weightedLimit hk hb gi (u.comp mono.tendsto_atTop)
    (a := G ∘ f) (u := fun n => G ∘ fs (σ n))
    (cg.comp_aestronglyMeasurable fi.aestronglyMeasurable)
    (fun n => cg.comp (cfs _)) (fun n => (s _).1) (fun x => bound _) (fun n x => bound _)
    (ae.mono fun x hx => (cg.tendsto _).comp hx)
  have fm : AEStronglyMeasurable (F ∘ f) (relativeUniform k b) :=
    cf.comp_aestronglyMeasurable fi.aestronglyMeasurable
  obtain ⟨B,hB⟩ := co.exists_bound_of_continuousOn cf.continuousOn
  have fm' : MemLp (F ∘ f) 2 (relativeUniform k b) :=
    MemLp.of_bound fm B (body_ae.mono fun x hx => hB _ (mem_image_of_mem _ hx))
  refine ⟨fm'.ae_eq ef,mi.ae_eq eg,fun n => F ∘ fs (σ n),
    fun n x => G (fs (σ n) x) • gs (σ n) x,?_,?_,?_⟩
  · intro n
    refine ⟨(cg.comp (cfs _)).smul (s _).1,fun x => ?_⟩
    convert (df _).comp_hasFDerivAt x ((s (σ n)).2 x) using 1
    ext y
    simp
  · have h := ENNReal.Tendsto.const_mul (t.comp mono.tendsto_atTop)
      (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
    intro n
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((cf.comp (cfs (σ n))).aestronglyMeasurable.sub (fm.congr ef))
    filter_upwards [ef] with x hx
    rw [Pi.sub_apply,← hx]
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (df y).hasDerivWithinAt) (fun y _ => bound y)
      (mem_univ (f x)) (mem_univ (fs (σ n) x))
  · refine mt.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
    filter_upwards [eg] with x hx
    exact congrArg (fun z => G (fs (σ n) x) • gs (σ n) x - z) hx

theorem chainOfGradient (hk : 0 < k) (hb : 0 < b)
    (identify : ∀ {f g} {K : ℝ≥0}, LipschitzOnWith K f (relativeBody k b) →
      HeatSobolev b f g → ∀ᵐ x ∂relativeUniform k b, ‖g x‖ = ‖fderiv ℝ f x‖) :
    Chain hk hb :=
  chainOfSobolev hk hb identify (postcompose hk hb)

private theorem restrictFormula {φ f h : V k → ℝ} (v : V k)
    (hs : tsupport φ ⊆ interior (relativeBody k b))
    (e : (∫ x, h x * φ x) = -(∫ x, fderiv ℝ φ x v * f x)) :
    (∫ x, h x * φ x ∂relativeUniform k b) =
      -(∫ x, fderiv ℝ φ x v * f x ∂relativeUniform k b) := by
  have out (x) (hx : x ∉ relativeBody k b) : x ∉ tsupport φ :=
    fun hx' => hx (interior_subset (hs hx'))
  rw [relativeUniform,integral_smul_measure,integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (out x hx),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun he => out x hx (tsupport_fderiv_subset ℝ he))
      simp [hz]),e,smul_neg]

open scoped ContDiff

private theorem weakIBP (hk : 0 < k) (hb : 0 < b) {f : V k → ℝ} {g : V k → V k}
    (hf : HeatSobolev b f g) (v : V k) {φ : V k → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcomp : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior (relativeBody k b)) :
    (∫ x, ⟪g x,v⟫_ℝ * φ x ∂relativeUniform k b) =
      -(∫ x, fderiv ℝ φ x v * f x ∂relativeUniform k b) := by
  let d (x : V k) := fderiv ℝ φ x v
  let w (x : V k) := φ x • v
  have cd : Continuous d := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have di := smooth_memLp hk hb cd
  have wi := smooth_memLp hk hb (show Continuous w from hφ.continuous.smul continuous_const)
  have rep {a : V k → ℝ} {j : V k → V k} (ai : MemLp a 2 (relativeUniform k b))
      (ji : MemLp j 2 (relativeUniform k b)) :
      (⟪ji.toLp j,wi.toLp w⟫_ℝ = -⟪di.toLp d,ai.toLp a⟫_ℝ) ↔
      (∫ x, ⟪j x,v⟫_ℝ * φ x ∂relativeUniform k b) =
        -(∫ x, fderiv ℝ φ x v * a x ∂relativeUniform k b) := by
    rw [pair_inner,pair_inner]
    have e (x) : ⟪j x,w x⟫_ℝ = φ x * ⟪j x,v⟫_ℝ := real_inner_smul_right (j x) v (φ x)
    simp only [e,d,Real.inner_apply,mul_comm]
  have closed : IsClosed {z : HeatGraphSpace k b |
      ⟪z.snd,wi.toLp w⟫_ℝ = -⟪di.toLp d,z.fst⟫_ℝ} :=
    isClosed_eq ((WithLp.continuous_snd 2 (HeatL2 k b) (Lp (V k) 2 (relativeUniform k b))).inner (𝕜 := ℝ) (continuous_const (y := wi.toLp w)))
      ((continuous_const (y := di.toLp d)).inner (𝕜 := ℝ) (WithLp.continuous_fst 2 (HeatL2 k b) (Lp (V k) 2 (relativeUniform k b)))).neg
  apply (rep hf.1 hf.2.1).mp
  have mem := (neumannGraph_mem_iff_heatSobolev hk hb hf.1 hf.2.1).mpr hf
  suffices h : (smoothHeatGraph k b : Set _) ⊆ {z : HeatGraphSpace k b |
      ⟪z.snd,wi.toLp w⟫_ℝ = -⟪di.toLp d,z.fst⟫_ℝ} from closure_minimal h closed mem
  rintro _ ⟨a,j,ai,ji,hj,rfl⟩
  apply (rep ai ji).mpr
  apply restrictFormula v hs
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun x => (hj.2 x).continuousAt
  have cj : Continuous (fun x => fderiv ℝ a x v) := by
    simp_rw [fun x => (hj.2 x).fderiv]
    exact hj.1.inner continuous_const
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := φ) (g := a) (v := v)
    ((cd.mul ca).integrable_of_hasCompactSupport (hcomp.fderiv_apply ℝ v).mul_right)
    ((hφ.continuous.mul cj).integrable_of_hasCompactSupport hcomp.mul_right)
    ((hφ.continuous.mul ca).integrable_of_hasCompactSupport hcomp.mul_right)
    (fun _ _ => hφ.differentiable (by simp) _) (fun x _ => (hj.2 x).differentiableAt)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) e
  rw [(hj.2 x).fderiv,mul_comm]
  rfl

private theorem interior_full :
    ∀ᵐ x ∂relativeUniform k b, x ∈ interior (relativeBody k b) := by
  have out : ∀ᵐ x ∂relativeUniform k b, x ∉ frontier (relativeBody k b) := by
    rw [ae_iff]
    simpa using relativeUniform_frontier k b
  filter_upwards [body_ae (k := k) (b := b),out] with x hx ho
  by_contra hn
  exact ho ⟨subset_closure hx,hn⟩

private theorem direction (hk : 0 < k) (hb : 0 < b) {f F : V k → ℝ} {g : V k → V k}
    {K : ℝ≥0} (lip : LipschitzWith K F) (eq : EqOn f F (relativeBody k b))
    (hf : HeatSobolev b f g) (v : V k) :
    ∀ᵐ x ∂relativeUniform k b, ⟪g x,v⟫_ℝ = lineDeriv ℝ F x v := by
  have := relativeUniform_prob hk hb
  let a (x : V k) := ⟪g x,v⟫_ℝ
  let d (x : V k) := lineDeriv ℝ F x v
  have ai : MemLp a 2 (relativeUniform k b) := hf.2.1.inner_const (𝕜 := ℝ) v
  have di : MemLp d 2 (relativeUniform k b) := (lip.memLp_lineDeriv v).mono_exponent le_top
  have aux : ∀ᵐ x ∂relativeUniform k b, x ∈ interior (relativeBody k b) → (a - d) x = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_interior
      (((ai.sub di).integrable (by norm_num)).integrableOn.locallyIntegrableOn)
    intro φ hφ hc hs
    have left := weakIBP hk hb hf v hφ hc hs
    obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
    have right : (∫ x, d x * φ x ∂relativeUniform k b) =
        -(∫ x, fderiv ℝ φ x v * F x ∂relativeUniform k b) := by
      apply restrictFormula v hs
      unfold d
      rw [lip.integral_lineDeriv_mul_eq hL hc]
      simp_rw [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
        map_neg,neg_mul,integral_neg]
    have same : (∫ x, a x * φ x ∂relativeUniform k b) = ∫ x, d x * φ x ∂relativeUniform k b := by
      rw [right,show (∫ x, a x * φ x ∂relativeUniform k b) = _ from left]
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [body_ae (k := k) (b := b)] with x hx
      rw [eq hx]
    have pi := smooth_memLp hk hb hφ.continuous
    simp only [smul_eq_mul,Pi.sub_apply,mul_comm (φ _),sub_mul]
    rw [integral_sub (show Integrable (fun x => a x * φ x) _ from ai.integrable_mul pi)
      (show Integrable (fun x => d x * φ x) _ from di.integrable_mul pi),same,sub_self]
  filter_upwards [aux,interior_full (k := k) (b := b)] with x hx hi
  exact sub_eq_zero.mp (hx hi)

/-- The closed-graph gradient agrees with the derivative on a full-measure
subset of the interior. No regularity of the representative outside is used. -/
theorem gradient_eq (hk : 0 < k) (hb : 0 < b) {f : V k → ℝ} {g : V k → V k}
    {K : ℝ≥0} (lip : LipschitzOnWith K f (relativeBody k b)) (hf : HeatSobolev b f g) :
    ∀ᵐ x ∂relativeUniform k b, innerSL ℝ (g x) = fderiv ℝ f x := by
  obtain ⟨F,hF,eq⟩ := lip.extend_real
  let e := stdOrthonormalBasis ℝ (V k)
  have dirs := ae_all_iff.mpr fun i => direction hk hb hF eq hf (e i)
  have diff : ∀ᵐ x ∂relativeUniform k b, DifferentiableAt ℝ F x :=
    Measure.ae_smul_measure (ae_restrict_of_ae hF.ae_differentiableAt) _
  filter_upwards [dirs,diff,interior_full (k := k) (b := b)] with x hx hd hi
  have localEq : f =ᶠ[𝓝 x] F := Eventually.mono (mem_interior_iff_mem_nhds.mp hi) eq
  rw [localEq.fderiv_eq]
  apply ContinuousLinearMap.coe_injective
  apply e.toBasis.ext
  intro i
  exact (hx i).trans (hd.lineDeriv_eq_fderiv)

/-- Weak Neumann chain rule on the Lipschitz generator domain. -/
theorem chain (hk : 0 < k) (hb : 0 < b) : Chain hk hb := by
  apply chainOfGradient hk hb
  intro f g K lip hf
  filter_upwards [gradient_eq hk hb lip hf] with x hx
  rw [← hx,innerSL_apply_norm]

end BirkhoffMix.Salez
