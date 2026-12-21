module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import BirkhoffMix.HeatAPI
public import BirkhoffMix.Noise
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Filter MeasureTheory ProbabilityTheory Set
open scoped ContinuousMap NNReal ENNReal Topology Classical
variable {k : ℕ} {a : ℝ}
namespace Reflection

/-- A normal written with nonnegative weights on zero cells. -/
def Feasible (z d u : E k) : Prop :=
  «Π» k u = d ∧ (∀ p, 0 ≤ u p) ∧ ∀ p, z p ≠ 0 → u p = 0

def supp (u : E k) := Finset.univ.filter fun p => u p ≠ 0

def plane (s : Finset (Cell k)) : Submodule ℝ (E k) where
  carrier := {u | ∀ p, p ∉ s → u p = 0}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv p hp; simp [hu p hp,hv p hp]
  smul_mem' := by intro c u hu p hp; simp [hu p hp]

def system (s : Finset (Cell k)) := («Π» k).toLinearMap.comp (plane s).subtype

/-- Injectivity on the coordinate plane expresses independence of the chosen normals. -/
def Independent (s : Finset (Cell k)) := LinearMap.ker (system s) = ⊥

lemma mem_plane (u : E k) : u ∈ plane (supp u) := by
  intro p hp
  simpa [supp] using hp

private lemma reduce {z d u w : E k} (hu : Feasible z d u)
    (hw : w ∈ plane (supp u)) (hp : «Π» k w = 0) (pos : ∃ p, 0 < w p) :
    ∃ v, Feasible z d v ∧ (supp v).card < (supp u).card := by
  let s := Finset.univ.filter fun p => 0 < w p
  obtain ⟨p,hp'⟩ := pos
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image s (fun i => u i / w i)
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩⟩
  have hq' := (Finset.mem_filter.mp hq).2
  let c := u q / w q
  have hc : 0 ≤ c := div_nonneg (hu.2.1 _) hq'.le
  have zero (i : Cell k) (h : u i = 0) : w i = 0 := hw i (by simp [supp,h])
  let v := u - c • w
  have ev (i : Cell k) : v i = u i - c * w i := rfl
  refine ⟨v, ⟨by simp [v,hp,hu.1], ?_, ?_⟩, Finset.card_lt_card ?_⟩
  · intro i
    rw [ev,sub_nonneg]
    by_cases hi : 0 < w i
    · exact (le_div_iff₀ hi).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt hi)).trans (hu.2.1 i)
  · intro i hi
    simp [ev,hu.2.2 i hi,zero i (hu.2.2 i hi)]
  · constructor
    · intro i hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at *
      intro h
      exact hi (by simp [ev,h,zero i h])
    · intro h
      have hqu : u q ≠ 0 := fun e => hq'.ne' (zero q e)
      have hm := h (show q ∈ supp u by simp [supp,hqu])
      simp [supp,ev,c,div_mul_cancel₀ _ hq'.ne'] at hm

lemma sparse {z d : E k} (h : ∃ u, Feasible z d u) :
    ∃ u, Feasible z d u ∧ Independent (supp u) := by
  have he : ∃ n : ℕ, ∃ u, Feasible z d u ∧ (supp u).card = n := by
    obtain ⟨u,hu⟩ := h
    exact ⟨_,u,hu,rfl⟩
  obtain ⟨u,hu,ec⟩ := Nat.find_spec he
  refine ⟨u,hu,eq_bot_iff.mpr ?_⟩
  intro w hw
  change «Π» k w.val = 0 at hw
  change w = 0
  by_contra hn
  have bad : ∃ v, Feasible z d v ∧ (supp v).card < (supp u).card := by
    by_cases e : ∃ p, 0 < w.val p
    · exact reduce hu w.property hw e
    apply reduce hu ((plane (supp u)).neg_mem w.property) (by simp [hw])
    by_contra! h'
    apply hn
    apply Subtype.ext
    ext p
    push Not at e
    have t := h' p
    simp only [PiLp.neg_apply,neg_nonpos] at t
    exact le_antisymm (e p) t
  obtain ⟨v,hv,lt⟩ := bad
  exact lt.not_ge (ec.le.trans (Nat.find_min' he ⟨v,hv,rfl⟩))

def inverse (s : Finset (Cell k)) : E k →L[ℝ] E k :=
  if h : Independent s then
    ((plane s).subtype.comp ((system s).exists_leftInverse_of_injective h).choose).toContinuousLinearMap
  else 0

lemma inverse_spec {s : Finset (Cell k)} (h : Independent s) {u : E k} (hu : u ∈ plane s) :
    inverse s («Π» k u) = u := by
  rw [inverse,dite_eq_left h]
  exact congrArg (fun f : plane s →ₗ[ℝ] plane s => (f ⟨u,hu⟩).val)
    ((system s).exists_leftInverse_of_injective h).choose_spec

lemma feasible_closed (s : Finset (Cell k)) :
    IsClosed {x : E k × E k | Feasible x.1 x.2 (inverse s x.2)} := by
  have h (p : Cell k) : Continuous (fun x : E k × E k => inverse s x.2 p) :=
    (PiLp.continuous_apply 2 _ p).comp ((inverse s).continuous.comp continuous_snd)
  simp only [Feasible, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq (by fun_prop) continuous_snd).inter
    ((isClosed_iInter fun p => isClosed_le continuous_const (h p)).inter
      (isClosed_iInter fun p => ?_))
  simp only [ne_eq, imp_iff_or_not, not_not]
  exact (isClosed_eq (h p) continuous_const).union
    (isClosed_eq ((PiLp.continuous_apply 2 _ p).comp continuous_fst) continuous_const)

def eligible (s : Finset (Cell k)) (x : E k × E k) :=
  (∀ p ∈ s, x.1 p = 0) ∧ Feasible x.1 x.2 (inverse s x.2)

lemma eligible_closed (s : Finset (Cell k)) : IsClosed {x | eligible s x} := by
  unfold eligible
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ (feasible_closed s)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq ((PiLp.continuous_apply 2 _ p).comp continuous_fst) continuous_const

def pick : List (Finset (Cell k)) → E k × E k → E k
  | [], _ => 0
  | s :: l, x => if eligible s x then inverse s x.2 else pick l x

lemma measurable_pick (l : List (Finset (Cell k))) : Measurable (pick l) := by
  induction l with
  | nil => exact measurable_const
  | cons s l ih =>
    exact Measurable.ite (eligible_closed s).measurableSet
      ((inverse s).continuous.measurable.comp measurable_snd) ih

lemma pick_spec (l : List (Finset (Cell k))) (x : E k × E k) :
    pick l x = 0 ∨ ∃ s ∈ l, pick l x = inverse s x.2 ∧ Feasible x.1 x.2 (pick l x) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons s l ih =>
    rw [pick]
    split
    · exact Or.inr ⟨s,by simp,rfl,(show eligible s x by assumption).2⟩
    · exact ih.imp_right fun ⟨r,hr,e,h⟩ => ⟨r,List.mem_cons_of_mem _ hr,e,h⟩

lemma pick_success (l : List (Finset (Cell k))) (x : E k × E k)
    (h : ∃ s ∈ l, eligible s x) : Feasible x.1 x.2 (pick l x) := by
  induction l with
  | nil => simp at h
  | cons s l ih =>
    rw [pick]
    split
    · exact (show eligible s x by assumption).2
    · apply ih
      obtain ⟨t,ht,he⟩ := h
      rcases List.mem_cons.mp ht with rfl | ht
      · contradiction
      exact ⟨t,ht,he⟩

def families (k : ℕ) := (Finset.univ.filter (Independent (k := k))).toList

def weights : E k × E k → E k := pick (families k)

lemma weights_spec {z d : E k} (h : ∃ u, Feasible z d u) :
    Feasible z d (weights (z,d)) := by
  obtain ⟨u,hu,hs⟩ := sparse h
  apply pick_success
  refine ⟨supp u, by simp [families,hs], ?_, ?_⟩
  · intro p hp
    by_contra he
    exact (Finset.mem_filter.mp hp).2 (hu.2.2 p he)
  change Feasible z d (inverse (supp u) d)
  rwa [← hu.1, inverse_spec hs (mem_plane u), hu.1]

lemma weights_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z d : E k, ‖weights (z,d)‖ ≤ C * ‖d‖ := by
  let C := ∑ s : Finset (Cell k), ‖inverse s‖
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C,hc,fun z d => ?_⟩
  rcases pick_spec (families k) (z,d) with h | ⟨s,_,e,_⟩
  · rw [weights,h,norm_zero]; exact mul_nonneg hc (norm_nonneg _)
  · rw [weights,e]
    exact ((inverse s).le_opNorm d).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun t : Finset (Cell k) => ‖inverse t‖)
        (fun t _ => norm_nonneg _) (Finset.mem_univ s)) (norm_nonneg _))

/-- The limit is zero off the Borel convergence set. -/
def limitZero (f : ℕ → E k) :=
  if h : ∃ c, Tendsto f atTop (𝓝 c) then h.choose else 0

lemma limitZero_of_tendsto {f : ℕ → E k} {d : E k} (h : Tendsto f atTop (𝓝 d)) :
    limitZero f = d := by
  rw [limitZero, dite_eq_left (show ∃ c, Tendsto f atTop (𝓝 c) from ⟨d,h⟩)]
  exact tendsto_nhds_unique (show ∃ c, Tendsto f atTop (𝓝 c) from ⟨d,h⟩).choose_spec h

lemma measurable_limitZero {X : Type*} [MeasurableSpace X] {f : ℕ → X → E k}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun x => limitZero (fun n => f n x)) := by
  let s := {x | ∃ c, Tendsto (fun n => f n x) atTop (𝓝 c)}
  have hs : MeasurableSet s := measurableSet_exists_tendsto hf
  refine measurable_of_tendsto_metrizable (fun n => (hf n).indicator hs) (tendsto_pi_nhds.mpr ?_)
  intro x
  by_cases hx : x ∈ s
  · obtain ⟨c,hc⟩ := hx
    simp only [indicator_of_mem (show x ∈ s from ⟨c,hc⟩),limitZero_of_tendsto hc]
    exact hc
  · have he : limitZero (fun n => f n x) = 0 := by
      unfold limitZero
      split
      · exact (hx (by assumption)).elim
      · rfl
    simp only [indicator_of_notMem hx,he]
    exact tendsto_const_nhds

open scoped RealInnerProductSpace

def cone (z : E k) := {d | ∃ u, Feasible z d u}

lemma closed_cone (z : E k) : IsClosed (cone z) := by
  have e : cone z = ⋃ s : Finset (Cell k), {d | Feasible z d (inverse s d)} := by
    ext d
    rw [mem_iUnion]
    refine ⟨fun h => ?_,fun ⟨s,hs⟩ => ⟨_,hs⟩⟩
    obtain ⟨u,hu,hs⟩ := sparse h
    refine ⟨supp u,?_⟩
    change Feasible z d (inverse (supp u) d)
    rwa [← hu.1, inverse_spec hs (mem_plane u), hu.1]
  rw [e]
  exact isClosed_iUnion_of_finite fun s =>
    (feasible_closed s).preimage (continuous_const.prodMk continuous_id)

lemma convex_cone (z : E k) : Convex ℝ (cone z) := by
  rintro x ⟨u,hu⟩ y ⟨v,hv⟩ r s hr hs _
  refine ⟨r • u + s • v, by simp [hu.1,hv.1], fun p => ?_, fun p hp => ?_⟩
  · exact add_nonneg (mul_nonneg hr (hu.2.1 p)) (mul_nonneg hs (hv.2.1 p))
  · simp [hu.2.2 p hp,hv.2.2 p hp]

def Inward (a : ℝ) (z d : E k) : Prop :=
  d ∈ V k ∧ ∀ y ∈ Body k a, 0 ≤ ⟪y - z,d⟫

lemma tangent {z d w : E k} (hz : z ∈ Body k a) (hd : Inward a z d)
    (hw : w ∈ V k) (h : ∀ p, z p = 0 → 0 ≤ w p) : 0 ≤ ⟪w,d⟫ := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p, 0 ≤ z p + t * w p := by
    rw [eventually_all]
    intro p
    by_cases hp : z p = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hp,zero_add]
      exact mul_nonneg (le_of_lt ht) (h p hp)
    have hi : Continuous (fun t : ℝ => z p + t * w p) := by fun_prop
    exact (hi.continuousWithinAt.eventually
      (le_mem_nhds (by simpa using lt_of_le_of_ne (hz.1 p) (Ne.symm hp))))
  obtain ⟨t,ht,hp⟩ := (he.and self_mem_nhdsWithin).exists
  have hm : z + t • w ∈ Body k a := by
    refine ⟨ht,fun i => ?_,fun j => ?_⟩
    · simp [rowSum,Finset.sum_add_distrib,← Finset.mul_sum,hw.1,
        show ∑ j, z (i,j) = a from hz.2.1 i]
    · simp [colSum,Finset.sum_add_distrib,← Finset.mul_sum,hw.2,
        show ∑ i, z (i,j) = a from hz.2.2 j]
  have H := hd.2 _ hm
  rw [add_sub_cancel_left,real_inner_smul_left] at H
  exact nonneg_of_mul_nonneg_right H hp

lemma inward_cone {z d : E k} (hz : z ∈ Body k a) (hd : Inward a z d) :
    d ∈ cone z := by
  by_contra h
  obtain ⟨f,r,hr,hf⟩ := geometric_hahn_banach_point_closed (convex_cone z) (closed_cone z) h
  have h0 := hf 0 ⟨0,by simp [Feasible]⟩
  rw [map_zero] at h0
  let b := (InnerProductSpace.toDual ℝ (E k)).symm f
  have ev (u : E k) : ⟪b,u⟫ = f u := InnerProductSpace.toDual_symm_apply
  have hw (p : Cell k) (hp : z p = 0) : 0 ≤ «Π» k b p := by
    let e : E k := EuclideanSpace.single p 1
    have he : f («Π» k e) = «Π» k b p := by
      rw [← ev, ← proj_symmetric,real_inner_comm]
      simp [e,EuclideanSpace.inner_single_left]
    by_contra! neg
    let c := r / «Π» k b p
    have hc : 0 ≤ c := div_nonneg_of_nonpos h0.le neg.le
    have hm : c • «Π» k e ∈ cone z := by
      refine ⟨c • e, map_smul _ _ _, fun q => ?_, fun q hq => ?_⟩
      · by_cases eq : q = p
        · subst q; simpa [e] using hc
        · simp [e,eq]
      have eq : q ≠ p := by rintro rfl; contradiction
      simp [e,eq]
    have H := hf _ hm
    rw [map_smul,smul_eq_mul,he,div_mul_cancel₀ _ neg.ne] at H
    exact lt_irrefl _ H
  have H := tangent hz hd (proj_mem b) hw
  have e : «Π» k d = d := Submodule.starProjection_eq_self_iff.mpr hd.1
  rw [proj_symmetric,e,ev] at H
  exact (hr.trans h0).not_ge H

/-- Truncation in the parameter gives bounded kernels even when the variations
of different input paths have no common deterministic upper bound. -/
lemma measurable_integral {X : Type*} [MeasurableSpace X] {μ : X → Measure ℝ}
    [∀ x, IsFiniteMeasure (μ x)] (hm : Measurable μ)
    {f : X × ℝ → E k} (hf : Measurable f) :
    Measurable fun x => ∫ t, f (x,t) ∂μ x := by
  let κ (n : ℕ) : Kernel X ℝ :=
    ⟨fun x => if μ x univ ≤ n then μ x else 0,
      Measurable.ite (measurableSet_le (Measure.measurable_measure.mp hm _ MeasurableSet.univ)
        measurable_const) hm measurable_const⟩
  have hκ (n : ℕ) : IsFiniteKernel (κ n) := by
    refine ⟨n,by finiteness,fun x => ?_⟩
    change (if μ x univ ≤ n then μ x else (0 : Measure ℝ)) univ ≤ _
    split <;> simp_all
  refine measurable_of_tendsto_metrizable (f := fun n x => ∫ t, f (x,t) ∂κ n x)
    (fun n => (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ n)).measurable)
    (tendsto_pi_nhds.mpr fun x => ?_)
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt (measure_ne_top (μ x) univ)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have e : κ n x = μ x := ite_eq_left (hN.le.trans (by exact_mod_cast hn))
  rw [e]

def clip (v : StieltjesFunction ℝ) (t : ℝ) := v.measure.restrict (Ioc 0 t)

instance clip_finite (v : StieltjesFunction ℝ) (t : ℝ) : IsFiniteMeasure (clip v t) :=
  isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

lemma clip_Iic (v : StieltjesFunction ℝ) (t r : ℝ) :
    clip v t (Iic r) = ENNReal.ofReal (v (min t r) - v 0) := by
  rw [clip,Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
    StieltjesFunction.measure_Ioc]

lemma measurable_clip {X : Type*} [MeasurableSpace X] {v : X → StieltjesFunction ℝ}
    (hv : ∀ r, Measurable fun x => v x r) (t : ℝ) : Measurable fun x => clip (v x) t := by
  refine Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_
  · rintro _ ⟨r,rfl⟩
    simp_rw [clip_Iic]
    exact ((hv _).sub (hv _)).ennreal_ofReal
  · simp only [clip,Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]
    exact ((hv _).sub (hv _)).ennreal_ofReal

lemma clip_eq {v w : StieltjesFunction ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : EqOn v w (Icc 0 t)) : clip v t = clip w t := by
  apply Measure.ext_of_Iic
  intro r
  by_cases hr : 0 ≤ r
  · rw [clip_Iic,clip_Iic,h (show min t r ∈ Icc 0 t from ⟨le_min ht hr,min_le_left _ _⟩),
      h (left_mem_Icc.mpr ht)]
  simp [clip,Measure.restrict_apply measurableSet_Iic,inter_comm (Iic r),Ioc_inter_Iic,
    Ioc_eq_empty_of_le (show t ⊓ r ≤ 0 from (min_le_right t r).trans (le_of_not_ge hr))]

def leftTime (n : ℕ) (t : ℝ) := max 0 (t - 1 / (n + 1 : ℝ))

def quotient (D : ℝ → E k) (v : StieltjesFunction ℝ) (t : ℝ) (n : ℕ) :=
  (v t - v (leftTime n t))⁻¹ • (D t - D (leftTime n t))

lemma quotient_zero (D : ℝ → E k) (v : StieltjesFunction ℝ) (t : ℝ) (n : ℕ)
    (h : v t = v (leftTime n t)) : quotient D v t n = 0 := by
  simp [quotient,h]

def speed (D : ℝ → E k) (v : StieltjesFunction ℝ) (t : ℝ) :=
  limitZero (quotient D v t)

def rate (Z D : ℝ → E k) (v : StieltjesFunction ℝ) (t : ℝ) :=
  weights (Z t,speed D v t)

def push (Z D : ℝ → E k) (v : StieltjesFunction ℝ) (t : ℝ) :=
  ∫ s in Ioc 0 t, rate Z D v s ∂v.measure

lemma measurable_rate {X : Type*} [MeasurableSpace X] {Z D : X → ℝ → E k}
    {v : X → StieltjesFunction ℝ}
    (hZ : Measurable (fun p : X × ℝ => Z p.1 p.2))
    (hD : Measurable (fun p : X × ℝ => D p.1 p.2))
    (hv : Measurable (fun p : X × ℝ => v p.1 p.2)) :
    Measurable (fun p : X × ℝ => rate (Z p.1) (D p.1) (v p.1) p.2) := by
  apply (measurable_pick _).comp
  apply hZ.prodMk
  apply measurable_limitZero
  intro n
  have hl : Measurable (fun p : X × ℝ => (p.1,leftTime n p.2)) := by unfold leftTime; fun_prop
  exact (hv.sub (hv.comp hl)).inv.smul (hD.sub (hD.comp hl))

lemma measurable_push {X : Type*} [MeasurableSpace X] {Z D : X → ℝ → E k}
    {v : X → StieltjesFunction ℝ}
    (hZ : Measurable (fun p : X × ℝ => Z p.1 p.2))
    (hD : Measurable (fun p : X × ℝ => D p.1 p.2))
    (hv : Measurable (fun p : X × ℝ => v p.1 p.2)) (t : ℝ) :
    Measurable (fun x => push (Z x) (D x) (v x) t) :=
  measurable_integral (measurable_clip (v := v)
    (fun _r => hv.comp (measurable_id.prodMk measurable_const)) t)
    (measurable_rate hZ hD hv)

lemma push_eq {Z D Z' D' : ℝ → E k} {v v' : StieltjesFunction ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hZ : EqOn Z Z' (Icc 0 t)) (hD : EqOn D D' (Icc 0 t))
    (hv : EqOn v v' (Icc 0 t)) : push Z D v t = push Z' D' v' t := by
  unfold push
  rw [show v.measure.restrict (Ioc 0 t) = v'.measure.restrict (Ioc 0 t) from clip_eq ht hv]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have h : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
  have e : quotient D v s = quotient D' v' s := by
    funext n
    have u : leftTime n s ∈ Icc 0 t :=
      ⟨le_max_left _ _,max_le ht ((sub_le_self _ (by positivity)).trans h.2)⟩
    rw [quotient,quotient,hv h,hv u,hD h,hD u]
  rw [rate,rate,speed,speed,e,hZ h]

/-- Analytic data for the vector Stieltjes derivative in X1. No cellwise
decomposition or measurability of a family of derivatives is required. -/
structure NormalDensity (a : ℝ) (Z D : ℝ → E k) (v : StieltjesFunction ℝ) : Prop where
  continuous : Continuous v
  derivative : ∃ f : ℝ → E k,
    (∀ᵐ s ∂v.measure, Tendsto (quotient D v s) atTop (𝓝 (f s)) ∧
      ‖f s‖ ≤ 1 ∧ Z s ∈ Body k a ∧ Inward a (Z s) (f s)) ∧
    ∀ t ≥ 0, (∫ s in Ioc 0 t, f s ∂v.measure) = D t

/-- The last clause states the support condition in interval form. -/
structure PushSpec (Z D L : ℝ → E k) : Prop where
  zero : L 0 = 0
  continuous : ContinuousOn L (Ici 0)
  project : ∀ t ≥ 0, «Π» k (L t) = D t
  mono : ∀ p, MonotoneOn (fun t => L t p) (Ici 0)
  flat : ∀ p s t, 0 ≤ s → s ≤ t → (∀ u ∈ Ioc s t, Z u p ≠ 0) → L t p = L s p

lemma push_spec {Z D : ℝ → E k} {v : StieltjesFunction ℝ}
    (h : NormalDensity a Z D v) (hm : Measurable (rate Z D v)) :
    PushSpec Z D (push Z D v) := by
  have atom : NullSingletonClass v.measure := by
    constructor
    intro x
    rw [StieltjesFunction.measure_singleton,
      (h.continuous.continuousAt (x := x)).continuousWithinAt.leftLim_eq]
    simp
  obtain ⟨f,hf,hD⟩ := h.derivative
  have hr : ∀ᵐ s ∂v.measure, Feasible (Z s) (f s) (rate Z D v s) := by
    filter_upwards [hf] with s hs
    rw [rate,speed,limitZero_of_tendsto hs.1]
    exact weights_spec (inward_cone hs.2.2.1 hs.2.2.2)
  have hi (s t : ℝ) : IntervalIntegrable (rate Z D v) v.measure s t := by
    obtain ⟨C,hC,hb⟩ := weights_bound k
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable C
    filter_upwards [ae_restrict_of_ae hf] with u hu
    rw [rate,speed,limitZero_of_tendsto hu.1]
    exact (hb _ _).trans (mul_le_of_le_one_right hC hu.2.1)
  have inc (p : Cell k) (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
      push Z D v t p - push Z D v s p = ∫ u in Ioc s t, rate Z D v u p ∂v.measure := by
    have e := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)
    rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le (hs.trans ht)] at e
    unfold push
    rw [← e, PiLp.add_apply, add_sub_cancel_left]
    exact ((EuclideanSpace.proj p : E k →L[ℝ] ℝ).integral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hi s t))).symm
  refine ⟨by simp [push], ?_, ?_, ?_, ?_⟩
  · apply (intervalIntegral.continuous_primitive hi 0).continuousOn.congr
    intro t ht
    exact (intervalIntegral.integral_of_le ht).symm
  · intro t ht
    rw [push, ← («Π» k).integral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hi 0 t)), ← hD t ht]
    exact integral_congr_ae (ae_restrict_of_ae (hr.mono fun _ hx => hx.1))
  · intro p s hs t _ ht
    apply sub_nonneg.mp
    rw [inc p s t hs ht]
    exact integral_nonneg_of_ae (ae_restrict_of_ae (hr.mono fun _ hx => hx.2.1 p))
  · intro p s t hs ht he
    rw [← sub_eq_zero,inc p s t hs ht]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem measurableSet_Ioc] with u hu hm'
    exact hu.2.2 p (he u hm')

abbrev Driver (k : ℕ) := C(ℝ≥0, E k)
abbrev Input (k : ℕ) := V k × Driver k
abbrev Path (k : ℕ) := C(ℝ≥0, V k)

/-- Centering the driving increments allows arbitrary continuous inputs. -/
def correction (b : Input k) (X : Path k) (t : ℝ) : E k :=
  (X t.toNNReal).val - b.1.val - «Π» k (b.2 t.toNNReal - b.2 0)

def physical (a : ℝ) (X : Path k) (t : ℝ) := translate a (X t.toNNReal)

def increments (w : Driver k) (u : ℝ≥0) : Driver k :=
  ⟨fun t => w (u+t) - w u, by fun_prop⟩

/-- Normal solution data, independent of the choice of cell coefficients. -/
structure NormalPath (a : ℝ) (b : Input k) (X : Path k) (v : StieltjesFunction ℝ) : Prop where
  initial : X 0 = b.1
  inside : ∀ t, X t ∈ relativeBody k a
  density : NormalDensity a (physical a X) (correction b X) v

/-- The initial offset of the pushes is immaterial in this increment form. -/
structure Regulates (a : ℝ) (w : Driver k) (X : Path k) (L : ℝ≥0 → E k) : Prop where
  inside : ∀ t, X t ∈ relativeBody k a
  inc : ∀ s t, (X t).val - (X s).val = «Π» k (w t - w s) + «Π» k (L t - L s)
  mono : ∀ p, Monotone fun t => L t p
  flat : ∀ p s t, s ≤ t → (∀ u ∈ Ioc s t, translate a (X u) p ≠ 0) → L t p = L s p

def tailPath (X : Path k) (u : ℝ≥0) : Path k := ⟨fun t => X (u+t), by fun_prop⟩

namespace Regulates
variable {w : Driver k} {X Y : Path k} {L M : ℝ≥0 → E k}

lemma shift (h : Regulates a w X L) (u : ℝ≥0) :
    Regulates a (increments w u) (tailPath X u) (fun t => L (u+t)) where
  inside t := h.inside _
  inc s t := by
    simp only [tailPath,increments,ContinuousMap.coe_mk,sub_sub_sub_cancel_right]
    exact h.inc _ _
  mono p _ _ hst := h.mono p (add_le_add_right hst _)
  flat p s t hst e := by
    apply h.flat p _ _ (add_le_add_right hst _)
    intro r hr
    have hur : u ≤ r := (le_self_add).trans hr.1.le
    have he : u + (r-u) = r := add_tsub_cancel_of_le hur
    have hh : r-u ∈ Ioc s t := by
      constructor
      · exact lt_of_add_lt_add_left (by rw [he]; exact hr.1 : u+s < u+(r-u))
      · exact le_of_add_le_add_left (by rw [he]; exact hr.2 : u+(r-u) ≤ u+t)
    simpa [tailPath,he] using e (r-u) hh

private lemma local_sign (_h : Regulates a w X L) (hy : ∀ t, Y t ∈ relativeBody k a)
    (t : ℝ≥0) :
    ∀ᶠ r in 𝓝 t, ∀ p, (Y t).val p < (X t).val p → translate a (X r) p ≠ 0 := by
  rw [eventually_all]
  intro p
  by_cases hp : (Y t).val p < (X t).val p
  · have ht : 0 < translate a (X t) p :=
      ((mem_relativeBody _).mp (hy t) p).trans_lt (add_lt_add_right hp _)
    have hc : Continuous (fun r => translate a (X r) p) :=
      (PiLp.continuous_apply 2 _ p).comp (continuous_translate.comp X.continuous)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with r hr
    exact fun _ => ne_of_gt hr
  exact Eventually.of_forall fun _ h' => (hp h').elim

/-- Compare to a nearby earlier time using the active cells at the right endpoint.
Taking the first crossing upgrades this local inequality to every time. -/
lemma contraction (h : Regulates a w X L) (g : Regulates a w Y M) (T : ℝ≥0) :
    dist (X T) (Y T) ≤ dist (X 0) (Y 0) := by
  let F (t : ℝ≥0) := (X t).val - (Y t).val
  change dist (X T).val (Y T).val ≤ dist (X 0).val (Y 0).val
  rw [dist_eq_norm,dist_eq_norm]
  change ‖F T‖ ≤ ‖F 0‖
  by_contra! bad
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨t,⟨ht,hd⟩,least⟩ := (isCompact_Icc.inter_right
    (isClosed_le (continuous_const (y := ‖F T‖)) hc.norm)).exists_isLeast
    (show (Icc 0 T ∩ {u | ‖F T‖ ≤ ‖F u‖}).Nonempty from ⟨T,⟨bot_le,le_rfl⟩,by simp⟩)
  change ‖F T‖ ≤ ‖F t‖ at hd
  have ht0 : 0 < t := lt_of_le_of_ne bot_le (by rintro rfl; exact bad.not_ge hd)
  obtain ⟨s,hst,hh⟩ := exists_Ioc_subset_of_mem_nhds
    ((h.local_sign g.inside t).and (g.local_sign h.inside t)) ⟨0,ht0⟩
  have hp (p : Cell k) : F t p * ((L t p - L s p) - (M t p - M s p)) ≤ 0 := by
    change ((X t).val p - (Y t).val p) * _ ≤ _
    rcases lt_trichotomy ((X t).val p) ((Y t).val p) with hl|hl|hl
    · rw [g.flat p s t hst.le (fun r hr => (hh hr).2 p hl),sub_self,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le)
        (sub_nonneg.mpr (h.mono p hst.le))
    · rw [hl,sub_self,zero_mul]
    · rw [h.flat p s t hst.le (fun r hr => (hh hr).1 p hl),sub_self,zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le)
        (neg_nonpos.mpr (sub_nonneg.mpr (g.mono p hst.le)))
  have he : F t - F s = «Π» k ((L t - L s) - (M t - M s)) := by
    unfold F
    rw [sub_sub_sub_comm,h.inc,g.inc,add_sub_add_left_eq_sub,← map_sub]
  have hf : «Π» k (F t) = F t :=
    Submodule.starProjection_eq_self_iff.mpr ((V k).sub_mem (X t).property (Y t).property)
  have hs : ⟪F t,F t - F s⟫ ≤ 0 := by
    rw [he,← proj_symmetric,hf]
    simpa [PiLp.inner_apply,mul_comm] using Finset.sum_nonpos (s := Finset.univ)
      (f := fun p => F t p * ((L t p - L s p) - (M t p - M s p))) (fun p _ => hp p)
  rw [inner_sub_right,real_inner_self_eq_norm_mul_norm,sub_nonpos] at hs
  have hle := le_of_mul_le_mul_left (hs.trans (real_inner_le_norm _ _))
    ((norm_nonneg _).trans_lt (bad.trans_le hd))
  exact hst.not_ge (least ⟨⟨bot_le,hst.le.trans ht.2⟩,hd.trans hle⟩)

end Regulates

/-- X1 interface with a continuous variation clock and left density data. -/
structure NormalMap (k : ℕ) (a : ℝ) where
  X : Input k → Path k
  clock : Input k → StieltjesFunction ℝ
  measurable : Measurable X
  clock_meas : Measurable fun p : Input k × ℝ => clock p.1 p.2
  normal : ∀ b, b.1 ∈ relativeBody k a → NormalPath a b (X b) (clock b)
  causal : ∀ x ∈ relativeBody k a, ∀ w w' : Driver k, ∀ t : ℝ≥0,
    EqOn w w' (Icc 0 t) → X (x,w) t = X (x,w') t ∧ clock (x,w) t = clock (x,w') t

namespace NormalMap
variable (S : NormalMap k a)

def Z (b : Input k) := physical a (S.X b)
def D (b : Input k) := correction b (S.X b)
def L (b : Input k) := push (S.Z b) (S.D b) (S.clock b)

lemma meas_Z : Measurable (fun p : Input k × ℝ => S.Z p.1 p.2) := by
  unfold Z physical
  exact continuous_translate.measurable.comp
    (continuous_eval.measurable.comp ((S.measurable.comp measurable_fst).prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd)))

lemma meas_D : Measurable (fun p : Input k × ℝ => S.D p.1 p.2) := by
  have h := S.measurable
  unfold D correction
  have e : Measurable (fun p : Input k × ℝ => S.X p.1 p.2.toNNReal) :=
    continuous_eval.measurable.comp ((h.comp measurable_fst).prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd))
  exact ((measurable_subtype_coe.comp e).sub
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))).sub
    ((«Π» k).continuous.measurable.comp (by fun_prop))

lemma meas_L (t : ℝ) : Measurable fun b => S.L b t :=
  measurable_push S.meas_Z S.meas_D S.clock_meas t

lemma pushes (b : Input k) (hb : b.1 ∈ relativeBody k a) : PushSpec (S.Z b) (S.D b) (S.L b) :=
  push_spec (S.normal b hb).density
    ((measurable_rate S.meas_Z S.meas_D S.clock_meas).comp
      (measurable_const (a := b) |>.prodMk measurable_id))

lemma causal_L {x : V k} (hx : x ∈ relativeBody k a) {w w' : Driver k} {t : ℝ≥0}
    (hw : EqOn w w' (Icc 0 t)) : S.L (x,w) t = S.L (x,w') t := by
  have he (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      S.X (x,w) r.toNNReal = S.X (x,w') r.toNNReal ∧
      S.clock (x,w) r = S.clock (x,w') r ∧ w r.toNNReal = w' r.toNNReal := by
    have h : r.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hr.2
    obtain ⟨hz,hc⟩ := S.causal x hx w w' _ (hw.mono (Icc_subset_Icc_right h))
    rw [Real.coe_toNNReal _ hr.1] at hc
    exact ⟨hz,hc,hw ⟨bot_le,h⟩⟩
  apply push_eq t.property
  · intro r hr
    simp only [Z,physical,(he r hr).1]
  · intro r hr
    simp only [D,correction,(he r hr).1,(he r hr).2.2,hw (left_mem_Icc.mpr bot_le)]
  · exact fun r hr => (he r hr).2.1

lemma regulates {x : V k} (hx : x ∈ relativeBody k a) (w : Driver k) :
    Regulates a w (S.X (x,w)) (fun t => S.L (x,w) t) := by
  have h := S.pushes (x,w) hx
  refine ⟨(S.normal (x,w) hx).inside, ?_, ?_, ?_⟩
  · intro s t
    rw [map_sub («Π» k) (S.L _ _) (S.L _ _),h.project t t.property,h.project s s.property]
    simp only [D,correction, Real.toNNReal_coe,map_sub]
    abel
  · intro p s t hst
    exact h.mono p s.property t.property (NNReal.coe_le_coe.mpr hst)
  · intro p s t hst he
    apply h.flat p _ _ s.property (NNReal.coe_le_coe.mpr hst)
    intro u hu
    exact he u.toNNReal ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (s.property.trans hu.1.le)]; exact hu.1,
      by simpa using Real.toNNReal_le_toNNReal hu.2⟩

lemma restart (x : V k) (hx : x ∈ relativeBody k a) (w : Driver k) (u t : ℝ≥0) :
    S.X (x,w) (u+t) = S.X (S.X (x,w) u,increments w u) t := by
  have hx' := (S.normal (x,w) hx).inside u
  have h := ((S.regulates hx w).shift u).contraction
    (S.regulates hx' (increments w u)) t
  apply dist_le_zero.mp
  simpa [tailPath,(S.normal (_,increments w u) hx').initial] using h

lemma synchronous {x y : V k} (hx : x ∈ relativeBody k a) (hy : y ∈ relativeBody k a)
    (w : Driver k) (t : ℝ≥0) : dist (S.X (x,w) t) (S.X (y,w) t) ≤ dist x y :=
  by
    have ex : S.X (x,w) 0 = x := (S.normal (x,w) hx).initial
    have ey : S.X (y,w) 0 = y := (S.normal (y,w) hy).initial
    simpa only [ex,ey] using (S.regulates hx w).contraction (S.regulates hy w) t

lemma continuous_start (w : Driver k) (t : ℝ≥0) :
    ContinuousOn (fun x => S.X (x,w) t) (relativeBody k a) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  exact LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => by
    simpa using S.synchronous hx hy w t

lemma unique {x : V k} (hx : x ∈ relativeBody k a) {w : Driver k} {Y : Path k}
    (hy : Y 0 = x ∧ ∃ M, Regulates a w Y M) : S.X (x,w) = Y := by
  ext t : 1
  have ex : S.X (x,w) 0 = x := (S.normal (x,w) hx).initial
  exact dist_le_zero.mp (by simpa [ex,hy.1] using
    (S.regulates hx w).contraction hy.2.choose_spec t)

lemma equation {x : V k} (hx : x ∈ relativeBody k a) {w : Driver k} (hw : w 0 = 0)
    (t : ℝ≥0) : S.Z (x,w) t = translate a x + «Π» k (w t) + «Π» k (S.L (x,w) t) := by
  rw [(S.pushes (x,w) hx).project t t.property]
  simp only [Z,physical,D,correction,Real.toNNReal_coe,hw,sub_zero,translate]
  abel

lemma cell_equation {x : V k} (hx : x ∈ relativeBody k a) {w : Driver k} (hw : w 0 = 0)
    (t : ℝ≥0) (i j : Fin k) :
    S.Z (x,w) t (i,j) = translate a x (i,j) + «Π» k (w t) (i,j) + S.L (x,w) t (i,j)
      - rowSum (S.L (x,w) t) i / k - colSum (S.L (x,w) t) j / k
      + total (S.L (x,w) t) / (k : ℝ)^2 := by
  rw [S.equation hx hw,PiLp.add_apply,PiLp.add_apply,proj_apply (S.L _ _)]
  ring

/-- The new start and the replacement increments can be random and dependent. -/
lemma random_restart {Ω : Type*} [MeasurableSpace Ω] {x : Ω → V k} {w : Ω → Driver k}
    (hx : Measurable x) (hw : Measurable w) (u : ℝ≥0) :
    Measurable (fun ω => S.X (x ω,w ω)) ∧
    (∀ ω, x ω ∈ relativeBody k a → ∀ t, S.X (x ω,w ω) (u+t) =
      S.X (S.X (x ω,w ω) u,increments (w ω) u) t) :=
  ⟨S.measurable.comp (hx.prodMk hw), fun _ω h => S.restart _ h _ u⟩

/-- The pair of physical paths is measurable for any choice of the source
σ-algebra, in particular the completed σ-algebra of a single replacement copy. -/
def paths {Ω : Type*} (x : Ω → V k) (w : Ω → Driver k)
    (hx : ∀ ω, x ω ∈ relativeBody k a) (ω : Ω) : Driver k × Driver k :=
  (⟨fun t => S.Z (x ω,w ω) t, by
    simp only [Z, physical, Real.toNNReal_coe]
    exact continuous_translate.comp (S.X (x ω,w ω)).continuous⟩,
   ⟨fun t => S.L (x ω,w ω) t,
     (S.pushes (x ω,w ω) (hx ω)).continuous.comp_continuous
       NNReal.continuous_coe (fun t => t.property)⟩)

lemma measurable_paths {Ω : Type*} [MeasurableSpace Ω] {x : Ω → V k} {w : Ω → Driver k}
    (hx : ∀ ω, x ω ∈ relativeBody k a) (mx : Measurable x) (mw : Measurable w) :
    Measurable (S.paths x w hx) := by
  have hz : Measurable (fun ω => (S.paths x w hx ω).1) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact S.meas_Z.comp ((mx.prodMk mw).prodMk
      (show Measurable (fun _ : Ω => (t : ℝ)) from measurable_const))
  have hl : Measurable (fun ω => (S.paths x w hx ω).2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (S.meas_L t).comp (mx.prodMk mw)
  exact hz.prodMk hl

/-- Restart at a measurable time. Only the projected push is intrinsic,
since different active cells may have identical projected normals. -/
lemma restart_paths {Ω : Type*} [MeasurableSpace Ω] {x : Ω → V k} {w : Ω → Driver k}
    {u : Ω → ℝ≥0} (hx : ∀ ω, x ω ∈ relativeBody k a)
    (mx : Measurable x) (mw : Measurable w) (mu : Measurable u) :
    let y := fun ω => S.X (x ω,w ω) (u ω)
    let v := fun ω => increments (w ω) (u ω)
    Measurable (S.paths y v (fun ω => (S.normal (x ω,w ω) (hx ω)).inside (u ω))) ∧
    ∀ ω (t : ℝ≥0), S.X (x ω,w ω) (u ω+t) = S.X (y ω,v ω) t ∧
      «Π» k (S.L (x ω,w ω) (u ω+t) - S.L (x ω,w ω) (u ω)) =
        «Π» k (S.L (y ω,v ω) t) := by
  intro y v
  constructor
  · apply S.measurable_paths
    · exact continuous_eval.measurable.comp ((S.measurable.comp (mx.prodMk mw)).prodMk mu)
    · exact ContinuousMap.measurable_iff_eval.mpr fun t =>
        (continuous_eval.measurable.comp (mw.prodMk (mu.add measurable_const))).sub
          (continuous_eval.measurable.comp (mw.prodMk mu))
  intro ω t
  have e := S.restart _ (hx ω) (w ω) (u ω) t
  refine ⟨e, ?_⟩
  have h := (S.regulates (hx ω) (w ω)).inc (u ω) (u ω+t)
  rw [e] at h
  rw [(S.pushes (y ω,v ω) ((S.normal (x ω,w ω) (hx ω)).inside _)).project t t.property]
  simp only [D, correction, Real.toNNReal_coe, y, v, increments, ContinuousMap.coe_mk,
    add_zero, sub_self, sub_zero]
  simpa only [NNReal.coe_add, increments, ContinuousMap.coe_mk] using eq_sub_of_add_eq' h.symm

end NormalMap

abbrev Test (k : ℕ) := BoundedContinuousFunction (V k) ℝ

def action (P : HeatKernel k) (t : ℝ≥0) (f : Test k) (x : V k) := ∫ y, f y ∂P t x

/-- Conditional expectation against arbitrary bounded continuous observations of
a finite past. Taking the empty past at time zero recovers the one-time laws. -/
def MarkovTests (P : HeatKernel k) (μ : Measure (Driver k)) (Y : Driver k → Path k) : Prop :=
  ∀ (s t : ℝ≥0) (n : ℕ) (u : Fin n → ℝ≥0), (∀ i, u i ≤ s) →
    ∀ (g : BoundedContinuousFunction (Fin n → V k) ℝ) (f : Test k),
    (∫ w, g (fun i => Y w (u i)) * f (Y w (s+t)) ∂μ) =
      ∫ w, g (fun i => Y w (u i)) * action P t f (Y w s) ∂μ

/-- X2 after disintegration at the initial position. The stationary witness
need not be the chosen X1 map, and no exceptional starting point is ruled out here. -/
def StationaryNormalLaw (a : ℝ) (P : HeatKernel k) (μ : Measure (Driver k)) : Prop :=
  ∀ᵐ x ∂relativeUniform k a, ∃ Y : Driver k → Path k, Measurable Y ∧
    (∀ᵐ w ∂μ, Y w 0 = x ∧ ∃ M, Regulates a w (Y w) M) ∧ MarkovTests P μ Y

lemma extend_ae (hk : 0 < k) (ha : 0 < a) {f g : V k → ℝ}
    (hf : ContinuousOn f (relativeBody k a)) (hg : ContinuousOn g (relativeBody k a))
    (h : f =ᵐ[relativeUniform k a] g) : EqOn f g (relativeBody k a) := by
  rw [relativeUniform, Measure.ae_ennreal_smul_measure_eq
    (ENNReal.inv_ne_zero.mpr (relative_volume_lt_top k a).ne)] at h
  apply Measure.eqOn_of_ae_eq h hf hg
  rw [(convex_relativeBody k a).closure_interior_eq_closure_of_nonempty_interior
    ⟨0,zero_mem_interior_relativeBody hk ha⟩]
  exact subset_closure

variable {P : HeatKernel k} {μ : Measure (Driver k)} [IsProbabilityMeasure μ]

lemma action_continuous (hP : NeumannSpec k a P) (t : ℝ≥0) (f : Test k) :
    ContinuousOn (action P t f) (relativeBody k a) := by
  have h := (hP.weak f).spatial t t.property
  rw [Real.toNNReal_coe] at h
  exact h

lemma action_bound (hP : NeumannSpec k a P) (t : ℝ≥0) (f : Test k) (x : V k) :
    ‖action P t f x‖ ≤ ‖f‖ := by
  have := hP.markov t
  simpa [action] using norm_integral_le_of_norm_le_const (μ := P t x)
    (f := fun y => f y) (Eventually.of_forall f.norm_coe_le_norm)

namespace NormalMap
variable (S : NormalMap k a)

lemma continuous_test (μ : Measure (Driver k)) [IsProbabilityMeasure μ]
    {n : ℕ} (u : Fin n → ℝ≥0) (g : BoundedContinuousFunction (Fin n → V k) ℝ)
    (s : ℝ≥0) {f : V k → ℝ} (hf : Measurable f) (hc : ContinuousOn f (relativeBody k a))
    {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    ContinuousOn (fun x => ∫ w, g (fun i => S.X (x,w) (u i)) * f (S.X (x,w) s) ∂μ)
      (relativeBody k a) := by
  apply continuousOn_of_dominated (bound := fun _ => ‖g‖ * C)
  · intro x _
    have he (t : ℝ≥0) : Measurable (fun w => S.X (x,w) t) :=
      (continuous_eval_const t).measurable.comp (S.measurable.comp
        (measurable_const.prodMk measurable_id))
    exact ((g.continuous.measurable.comp (Measurable.of_eval fun i => he (u i))).mul
      (hf.comp (he s))).aestronglyMeasurable
  · intro x _
    exact Eventually.of_forall fun w => by
      rw [norm_mul]
      exact mul_le_mul (g.norm_coe_le_norm _) (hb _) (norm_nonneg _) (norm_nonneg _)
  · exact integrable_const _
  · refine Eventually.of_forall fun w => ?_
    exact (g.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => S.continuous_start w (u i))).mul
      (hc.comp (S.continuous_start w s) (fun x hx => (S.normal (x,w) hx).inside s))

lemma markov_all (hk : 0 < k) (ha : 0 < a) (hP : NeumannSpec k a P)
    (hstat : StationaryNormalLaw a P μ) {x : V k} (hx : x ∈ relativeBody k a) :
    MarkovTests P μ (fun w => S.X (x,w)) := by
  intro s t n u hu g f
  have hm : Measurable (action P t f) :=
    (f.continuous.stronglyMeasurable.integral_kernel (κ := P t)).measurable
  refine extend_ae hk ha (S.continuous_test μ u g (s+t) f.continuous.measurable
    f.continuous.continuousOn f.norm_coe_le_norm) (S.continuous_test μ u g s hm
      (action_continuous hP t f) (action_bound hP t f)) ?_ hx
  have hb : ∀ᵐ y ∂relativeUniform k a, y ∈ relativeBody k a :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k a).measurableSet) _
  filter_upwards [hb,hstat] with y hy h
  obtain ⟨Y,_,hn,he⟩ := h
  have e : ∀ᵐ w ∂μ, S.X (y,w) = Y w := hn.mono fun _ h => S.unique hy h
  refine Eq.trans (integral_congr_ae ?_) ((he s t n u hu g f).trans (integral_congr_ae ?_))
  · filter_upwards [e] with w hw
    simp [hw]
  · filter_upwards [e] with w hw
    simp [hw]

lemma marginal (hk : 0 < k) (ha : 0 < a) (hP : NeumannSpec k a P)
    (hstat : StationaryNormalLaw a P μ) {x : V k} (hx : x ∈ relativeBody k a) (t : ℝ≥0) :
    μ.map (fun w => S.X (x,w) t) = P t x := by
  have := hP.markov t
  have hm : Measurable (fun w => S.X (x,w) t) :=
    (continuous_eval_const t).measurable.comp (S.measurable.comp
      (measurable_const.prodMk measurable_id))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  have he := S.markov_all hk ha hP hstat hx 0 t 0 Fin.elim0 (fun i => Fin.elim0 i) 1 f
  have hi (w : Driver k) : S.X (x,w) 0 = x := (S.normal (x,w) hx).initial
  simpa [hi,action] using he

end NormalMap

namespace PushSpec
variable {Z D L : ℝ → E k}

def stieltjes (h : PushSpec Z D L) (p : Cell k) : StieltjesFunction ℝ where
  toFun t := L (max 0 t) p
  mono' := fun _ _ hu => h.mono p (le_max_left _ _) (le_max_left _ _) (max_le_max le_rfl hu)
  right_continuous' t := by
    have hc : Continuous fun u : ℝ => L (max 0 u) :=
      h.continuous.comp_continuous (by fun_prop) (fun u => le_max_left _ _)
    exact ((PiLp.continuous_apply 2 _ p).comp hc).continuousWithinAt

lemma supported (h : PushSpec Z D L) (hZ : Continuous Z) (p : Cell k) :
    (h.stieltjes p).measure.support ⊆ {t | Z t p = 0} := by
  intro t ht
  by_contra he
  change Z t p ≠ 0 at he
  have hc : Continuous fun s => Z s p := (PiLp.continuous_apply 2 _ p).comp hZ
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds he))
  obtain ⟨r,htr,hru⟩ := exists_between hu
  have e : h.stieltjes p r = h.stieltjes p l := by
    change L (max 0 r) p = L (max 0 l) p
    by_cases hr : r ≤ 0
    · rw [max_eq_left hr,max_eq_left ((hl.trans htr).le.trans hr)]
    rw [max_eq_right (le_of_not_ge hr)]
    apply h.flat p _ _ (le_max_left _ _) (max_le (le_of_not_ge hr) (hl.trans htr).le)
    intro s h'
    exact hs ⟨(le_max_right _ _).trans_lt h'.1,h'.2.trans_lt hru⟩
  have hb := (Measure.mem_support_iff_forall t).mp ht (Ioc l r) (Ioc_mem_nhds hl htr)
  simp [StieltjesFunction.measure_Ioc,e] at hb

end PushSpec

end Reflection

open Reflection
variable {P : HeatKernel k} {μ : Measure (Driver k)} [IsProbabilityMeasure μ]

/-- Physical coordinates, extended constantly before zero. The actual driver
on the canonical path space is evaluation, with the variance convention of 07. -/
structure ReflectedRealization (a : ℝ) (P : HeatKernel k) (μ : Measure (Driver k))
    (z : E k) (Z L : Driver k → ℝ → E k) : Prop where
  noise : RawBM μ (fun t w => w t)
  initial : ∀ w, Z w 0 = z
  inside : ∀ w t, Z w t ∈ Body k a
  continuous : ∀ w, Continuous (Z w)
  measurable : ∀ t, Measurable fun w => (Z w t,L w t)
  causal : ∀ (w w' : Driver k) (t : ℝ≥0), EqOn w w' (Icc 0 t) → Z w t = Z w' t ∧ L w t = L w' t
  pushes : ∀ w, PushSpec (Z w) (fun t => «Π» k (L w t)) (L w)
  equation : ∀ᵐ w ∂μ, ∀ t : ℝ≥0, Z w t = z + «Π» k (w t) + «Π» k (L w t)
  law : ∃ x ∈ relativeBody k a, translate a x = z ∧
    (∀ t : ℝ≥0, μ.map (fun w => Z w t) = affineHeatLaw P a t x) ∧
    ∃ Y : Driver k → Path k, Measurable Y ∧ (∀ w, Z w = physical a (Y w)) ∧ MarkovTests P μ Y

omit [IsProbabilityMeasure μ] in
theorem ReflectedRealization.support {z : E k} {Z L : Driver k → ℝ → E k}
    (h : ReflectedRealization a P μ z Z L) (w : Driver k) (p : Cell k) :
    ((h.pushes w).stieltjes p).measure.support ⊆ {t | Z w t p = 0} :=
  (h.pushes w).supported (h.continuous w) p

theorem reflected_at (hk : 2 ≤ k) (ha : 0 < a) (hP : NeumannSpec k a P)
    (S : NormalMap k a) (hA : RawBM μ (fun t w => w t))
    (hstat : StationaryNormalLaw a P μ) {x : V k} (hx : x ∈ relativeBody k a) :
    ReflectedRealization a P μ (translate a x) (fun w => S.Z (x,w)) (fun w => S.L (x,w)) := by
  have hk' : 0 < k := by omega
  have hY : Measurable (fun w => S.X (x,w)) := S.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨hA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, x,hx,rfl,?_,_,hY,fun _ => rfl,
    S.markov_all hk' ha hP hstat hx⟩
  · intro w
    have h : S.X (x,w) 0 = x := (S.normal (x,w) hx).initial
    simp [NormalMap.Z,physical,h]
  · intro w t
    exact (S.normal (x,w) hx).inside t.toNNReal
  · intro w
    exact continuous_translate.comp ((S.X (x,w)).continuous.comp continuous_real_toNNReal)
  · intro t
    exact (S.meas_Z.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).prodMk
      ((S.meas_L t).comp (measurable_const.prodMk measurable_id))
  · intro w w' t hw
    refine ⟨?_,S.causal_L hx hw⟩
    simp only [NormalMap.Z,physical,Real.toNNReal_coe,(S.causal x hx _ _ t hw).1]
  · intro w
    have h := S.pushes (x,w) hx
    exact ⟨h.zero,h.continuous,fun _ _ => rfl,h.mono,h.flat⟩
  · have hzero : ∀ᵐ w ∂μ, ∀ p, w 0 p = 0 :=
      ae_all_iff.mpr fun p => by simpa using (hA.standard p).eval_zero_ae_eq_zero
    filter_upwards [hzero] with w hw
    exact S.equation hx (by ext p; exact hw p)
  · intro t
    have e : (fun w => S.Z (x,w) t) = translate a ∘ (fun w => S.X (x,w) t) := by
      funext w
      simp [NormalMap.Z,physical]
    rw [e,affineHeatLaw,← S.marginal hk' ha hP hstat hx t]
    exact (Measure.map_map continuous_translate.measurable
      ((continuous_eval_const t).measurable.comp hY)).symm

/-- Lemma 9.1, conditional on the X1 map with its variation derivative and
the disintegrated X2 stationary representation. -/
theorem reflection (hk : 2 ≤ k) (ha : 0 < a) (hP : NeumannSpec k a P)
    (S : NormalMap k a) (hA : RawBM μ (fun t w => w t))
    (hstat : StationaryNormalLaw a P μ) :
    ∀ z ∈ Body k a, ∃ Z L, ReflectedRealization a P μ z Z L := by
  intro z hz
  rw [← translate_image] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨_,_,reflected_at hk ha hP S hA hstat hx⟩

end BirkhoffMix

namespace BirkhoffMix.Reflection

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology ContinuousMap Classical
variable {k : ℕ} {P : HeatKernel k} {μ ν : Measure (Driver k)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {Y W : Driver k → Path k}

def sample (Y : Driver k → Path k) (I : Finset ℝ≥0) (w : Driver k) (i : I) := Y w i.val

lemma sample_meas (h : Measurable Y) (I : Finset ℝ≥0) : Measurable (sample Y I) :=
  Measurable.of_eval fun i => (continuous_eval_const i.val).measurable.comp h

omit [IsProbabilityMeasure μ] in
lemma MarkovTests.step (h : MarkovTests P μ Y) (I : Finset ℝ≥0)
    {s t : ℝ≥0} (hs : ∀ i ∈ I, i ≤ s) (ht : s ≤ t)
    (g : BoundedContinuousFunction (I → V k) ℝ) (f : Test k) :
    (∫ w, g (sample Y I w) * f (Y w t) ∂μ) =
    ∫ w, g (sample Y I w) * action P (t-s) f (Y w s) ∂μ := by
  let e := (Fintype.equivFin I).symm
  let b : C((Fin (Fintype.card I) → V k), I → V k) :=
    ⟨fun a i => a (e.symm i), by fun_prop⟩
  have h' := h s (t-s) _ (fun i => (e i).val) (fun i => hs _ (e i).property)
    (g.compContinuous b) f
  have eg (w : Driver k) : (g.compContinuous b) (fun i => Y w (e i).val) = g (sample Y I w) := by
    change g (fun i => Y w (e (e.symm i)).val) = _
    simp only [Equiv.apply_symm_apply]
    rfl
  simpa only [eg,add_tsub_cancel_of_le ht] using h'

/-- The observations at a finite set of times determine the law after adjoining
one later observation, using the previous maximum as conditioning time. -/
lemma MarkovTests.finite_law (h : MarkovTests P μ Y) (h' : MarkovTests P ν W)
    (m : Measurable Y) (m' : Measurable W) {x : V k}
    (hy : ∀ w, Y w 0 = x) (hw : ∀ w, W w 0 = x) (I : Finset ℝ≥0) :
    μ.map (sample Y I) = ν.map (sample W I) := by
  induction I using Finset.induction_on_max with
  | empty =>
    have e (F : Driver k → Path k) : sample F ∅ = fun _ => 0 :=
      funext fun _ => funext fun i => (Finset.notMem_empty _ i.property).elim
    simp [e]
  | insert t I ht ih =>
    obtain ⟨s,hs,hst,b,mb,ey,ew⟩ : ∃ s : ℝ≥0, (∀ i ∈ I, i ≤ s) ∧ s ≤ t ∧
        ∃ b : (I → V k) → V k, Measurable b ∧
        (∀ w, Y w s = b (sample Y I w)) ∧ (∀ w, W w s = b (sample W I w)) := by
      by_cases hi : I.Nonempty
      · exact ⟨I.max' hi,fun _ hmem => I.le_max' _ hmem,(ht _ (I.max'_mem hi)).le,
          fun z => z ⟨_,I.max'_mem hi⟩,measurable_pi_apply _,fun _ => rfl, fun _ => rfl⟩
      · exact ⟨0,fun i hi' => (hi ⟨i,hi'⟩).elim,bot_le,fun _ => x,measurable_const,hy,hw⟩
    let J (F : Driver k → Path k) := fun w => (sample F I w,F w t)
    have mj : Measurable (J Y) := (sample_meas m I).prodMk ((continuous_eval_const t).measurable.comp m)
    have mj' : Measurable (J W) := (sample_meas m' I).prodMk ((continuous_eval_const t).measurable.comp m')
    have e : μ.map (J Y) = ν.map (J W) := by
      apply Measure.ext_of_integral_mul_boundedContinuousFunction
      intro g f
      have mf : Continuous (fun p : (I → V k) × V k => g p.1 * f p.2) := (g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
      rw [integral_map mj.aemeasurable mf.aestronglyMeasurable,
        integral_map mj'.aemeasurable mf.aestronglyMeasurable]
      refine (h.step I hs hst g f).trans (Eq.trans ?_ (h'.step I hs hst g f).symm)
      have ma : Measurable (action P (t-s) f) :=
        (f.continuous.stronglyMeasurable.integral_kernel (κ := P (t-s))).measurable
      have hq := congrArg (fun ρ => ∫ z, g z * action P (t-s) f (b z) ∂ρ) ih
      have mq : StronglyMeasurable (fun z => g z * action P (t-s) f (b z)) := (g.continuous.measurable.mul (ma.comp mb)).stronglyMeasurable
      simp only [integral_map (sample_meas m I).aemeasurable mq.aestronglyMeasurable,
        integral_map (sample_meas m' I).aemeasurable mq.aestronglyMeasurable] at hq
      simpa only [ey,ew] using hq
    let B : ((I → V k) × V k) → (↥(insert t I : Finset ℝ≥0) → V k) :=
      fun z i => if hi : i.val ∈ I then z.1 ⟨i.val,hi⟩ else z.2
    have mb' : Measurable B := by
      apply Measurable.of_eval
      intro i
      by_cases hi : i.val ∈ I
      · simp only [B,dite_eq_left hi]
        exact (measurable_pi_apply (X := fun _ : I => V k) ⟨i.val,hi⟩).comp
          (measurable_fst (β := V k))
      · simpa [B,hi] using (measurable_snd (α := I → V k) (β := V k))
    have eq (F : Driver k → Path k) : sample F (insert t I) = B ∘ J F := by
      funext w i
      simp only [sample,B,Function.comp_apply,J]
      split
      · rfl
      · rw [(Finset.mem_insert.mp i.property).resolve_right (by assumption)]
    rw [eq,eq,← Measure.map_map mb' mj,← Measure.map_map mb' mj',e]

/-- Continuous paths are determined by their finite-dimensional laws. The Borel
σ-algebra is generated by the evaluations, so all times may be used directly. -/
lemma MarkovTests.path_law (h : MarkovTests P μ Y) (h' : MarkovTests P ν W)
    (m : Measurable Y) (m' : Measurable W) {x : V k}
    (hy : ∀ w, Y w 0 = x) (hw : ∀ w, W w 0 = x) :
    μ.map Y = ν.map W := by
  let ev := fun p : Path k => (p : ℝ≥0 → V k)
  have me : Measurable ev := Measurable.of_eval fun t => (continuous_eval_const t).measurable
  have e : (μ.map Y).map ev = (ν.map W).map ev := by
    apply IsProjectiveLimit.unique (P := fun I => μ.map (sample Y I))
    · intro I
      rw [Measure.map_map I.measurable_restrict me,Measure.map_map (I.measurable_restrict.comp me) m]
      rfl
    · intro I
      rw [Measure.map_map I.measurable_restrict me,Measure.map_map (I.measurable_restrict.comp me) m']
      exact (h.finite_law h' m m' hy hw I).symm
  have he : (inferInstance : MeasurableSpace (Path k)) =
      MeasurableSpace.comap ev (inferInstance : MeasurableSpace (ℝ≥0 → V k)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,ev,
      Function.comp_def]
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap ev (inferInstance : MeasurableSpace (ℝ≥0 → V k))] s := he ▸ hs
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply me ht,← Measure.map_apply me ht,e]

end BirkhoffMix.Reflection

namespace BirkhoffMix.Reflection
open Filter MeasureTheory Set
open scoped ContinuousMap NNReal ENNReal Topology Classical
variable {k : ℕ} {a : ℝ}

/-- A fixed-time variation is Borel on continuous paths. The supremum
over partitions is lower semicontinuous even for pointwise convergence. -/
lemma measurable_variation (t : ℝ) :
    Measurable (fun D : C(ℝ, E k) => (eVariationOn D (Icc 0 t)).toReal) := by
  have h : LowerSemicontinuous (fun D : C(ℝ, E k) => eVariationOn D (Icc 0 t)) := by
    intro D v hv
    exact eVariationOn.lowerSemicontinuous_aux (F := fun g : C(ℝ, E k) => ⇑g)
      (fun s _ => (continuous_eval_const s).continuousAt) hv
  exact h.measurable.ennreal_toReal

private lemma clock_joint (v : Input k → StieltjesFunction ℝ)
    (cont : ∀ b, Continuous (v b)) (mv : ∀ t, Measurable fun b => v b t) :
    Measurable (fun p : Input k × ℝ => v p.1 p.2) := by
  have h : Measurable (fun p : ℝ × Input k => v p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t b => v b t) cont mv
  exact h.comp measurable_swap

set_option maxHeartbeats 300000 in
/-- It suffices to supply the variation and density separately for each
valid input. No measurable choice of derivatives or clocks is assumed. -/
theorem normalMap_of_paths (X : Input k → Path k) (hm : Measurable X)
    (hc : ∀ x ∈ relativeBody k a, ∀ w w' : Driver k, ∀ t : ℝ≥0,
      EqOn w w' (Icc 0 t) → X (x,w) t = X (x,w') t)
    (hp : ∀ b : Input k, b.1 ∈ relativeBody k a → ∃ v : StieltjesFunction ℝ,
      NormalPath a b (X b) v ∧
      ∀ t, v t = (eVariationOn (correction b (X b)) (Icc 0 t)).toReal) :
    ∃ S : NormalMap k a, S.X = X := by
  let D : Input k → C(ℝ, E k) := fun b => ⟨correction b (X b), by
    unfold correction
    fun_prop⟩
  have md : Measurable D := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable fun b => correction b (X b) t
    exact ((measurable_subtype_coe.comp ((continuous_eval_const t.toNNReal).measurable.comp hm)).sub
      (measurable_subtype_coe.comp measurable_fst)).sub
      ((«Π» k).continuous.measurable.comp
        (((continuous_eval_const t.toNNReal).measurable.comp measurable_snd).sub
          ((continuous_eval_const 0).measurable.comp measurable_snd)))
  let v (b : Input k) : StieltjesFunction ℝ :=
    if h : b.1 ∈ relativeBody k a then (hp b h).choose else 0
  have spec (b : Input k) (h : b.1 ∈ relativeBody k a) :
      NormalPath a b (X b) (v b) ∧
      ∀ t, v b t = (eVariationOn (D b) (Icc 0 t)).toReal := by
    rw [show v b = (hp b h).choose from dite_eq_left h]
    exact (hp b h).choose_spec
  have cont (b : Input k) : Continuous (v b) := by
    by_cases h : b.1 ∈ relativeBody k a
    · exact (spec b h).1.density.continuous
    · simp only [v,dite_eq_right h]
      exact continuous_const
  have mv (t : ℝ) : Measurable fun b => v b t := by
    have hs : MeasurableSet {b : Input k | b.1 ∈ relativeBody k a} :=
      measurable_fst (compact_relativeBody k a).measurableSet
    have e : (fun b => v b t) = fun b =>
        if b.1 ∈ relativeBody k a then (eVariationOn (D b) (Icc 0 t)).toReal else 0 := by
      funext b
      by_cases h : b.1 ∈ relativeBody k a
      · simp only [ite_eq_left h]; exact (spec b h).2 t
      · simp only [ite_eq_right h,v,dite_eq_right h]; rfl
    rw [e]
    exact Measurable.ite hs ((measurable_variation t).comp md) measurable_const
  refine ⟨⟨X,v,hm,?_,fun b h => (spec b h).1,?_⟩,rfl⟩
  · exact clock_joint v cont mv
  intro x hx w w' t he
  refine ⟨hc x hx w w' t he,?_⟩
  rw [(spec (x,w) hx).2, (spec (x,w') hx).2]
  apply congrArg ENNReal.toReal
  apply eVariationOn.congr
  intro r hr
  have h : r.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hr.2
  change correction (x,w) (X (x,w)) r = correction (x,w') (X (x,w')) r
  have e := hc x hx w w' r.toNNReal (he.mono (Icc_subset_Icc_right h))
  simp only [correction]
  rw [e,he (show r.toNNReal ∈ Icc 0 t from ⟨bot_le,h⟩),he (left_mem_Icc.mpr bot_le)]

end BirkhoffMix.Reflection

namespace BirkhoffMix.Reflection
open Filter MeasureTheory Set
open scoped Topology Classical
variable {k : ℕ} {a T : ℝ} {v : StieltjesFunction ℝ}

/-- A continuous clock sends its own Stieltjes measure to ordinary time. -/
lemma map_clip (hv : Continuous v) (hT : 0 ≤ T) :
    (clip v T).map v = volume.restrict (Ioc (v 0) (v T)) := by
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply hv.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,Real.volume_Ioc]
  by_cases hr : v 0 ≤ r
  · let A := Icc 0 T ∩ (v ⁻¹' Iic r)
    have hc : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage hv)
    have hn : A.Nonempty := ⟨0,left_mem_Icc.mpr hT,hr⟩
    have hx := hc.sSup_mem hn
    have he : v (sSup A) = min (v T) r := by
      refine le_antisymm (le_min (v.mono hx.1.2) hx.2) ?_
      obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hT hv.continuousOn
        (show min (v T) r ∈ Icc (v 0) (v T) from
          ⟨le_min (v.mono hT) hr,min_le_left _ _⟩)
      exact eu ▸ v.mono (le_csSup hc.bddAbove (show u ∈ A from ⟨hu,eu.le.trans (min_le_right _ _)⟩))
    have e : (v ⁻¹' Iic r) ∩ Ioc 0 T = Ioc 0 (sSup A) := by
      ext t
      exact ⟨fun h => ⟨h.2.1,le_csSup hc.bddAbove ⟨⟨h.2.1.le,h.2.2⟩,h.1⟩⟩,
        fun h => ⟨(v.mono h.2).trans hx.2,h.1,h.2.trans hx.1.2⟩⟩
    rw [clip,Measure.restrict_apply (hv.measurable measurableSet_Iic),e,
      StieltjesFunction.measure_Ioc,he]
  · have e : (v ⁻¹' Iic r) ∩ Ioc 0 T = ∅ :=
      eq_empty_of_forall_notMem fun _ h => hr ((v.mono h.2.1.le).trans h.1)
    rw [clip,Measure.restrict_apply (hv.measurable measurableSet_Iic),e,measure_empty,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((min_le_right _ _).trans (le_of_not_ge hr)))]

end BirkhoffMix.Reflection

namespace BirkhoffMix.Reflection
open Filter MeasureTheory Set
open scoped Topology Classical
variable {k : ℕ} {a T : ℝ} {v : StieltjesFunction ℝ}

private def back (v : StieltjesFunction ℝ) (T r : ℝ) :=
  sSup (Icc 0 T ∩ v ⁻¹' Iic (max (v 0) r))

private lemma back_mono (v : StieltjesFunction ℝ) (hT : 0 ≤ T) :
    Monotone (back v T) := by
  intro r s hrs
  exact csSup_le_csSup (bddAbove_Icc.mono inter_subset_left)
    ⟨0,left_mem_Icc.mpr hT,le_max_left _ _⟩
    (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr (max_le_max_left _ hrs))))

private lemma clock_regular (hv : Continuous v) (hT : 0 ≤ T) :
    ∀ᵐ t ∂clip v T, back v T (v t) = t ∧ ∀ s < t, v s < v t := by
  have h : ∀ᵐ r ∂(clip v T).map v, r ∉ range (fun q : ℚ => v q) := by
    rw [map_clip hv hT]
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using (countable_range (fun q : ℚ => v q)).measure_zero volume
  filter_upwards [ae_of_ae_map hv.measurable.aemeasurable h,
    show ∀ᵐ t ∂clip v T, t ∈ Ioc 0 T from ae_restrict_mem measurableSet_Ioc] with t ht hmem
  have inj (s : ℝ) (hs : v s = v t) : s = t := by
    rcases lt_trichotomy s t with e|e|e
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn e
      exact (ht ⟨q,le_antisymm (v.mono hq'.le) (hs ▸ v.mono hq.le)⟩).elim
    · exact e
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn e
      exact (ht ⟨q,le_antisymm ((v.mono hq'.le).trans hs.le) (v.mono hq.le)⟩).elim
  refine ⟨?_,fun s hs => (v.mono hs.le).lt_of_ne (fun e => hs.ne (inj s e))⟩
  rw [back,max_eq_right (v.mono hmem.1.le)]
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨hmem.1.le,hmem.2⟩,le_rfl⟩,fun s hs => ?_⟩
  by_contra! e
  exact e.ne (inj s (le_antisymm hs.2 (v.mono e.le))).symm

end BirkhoffMix.Reflection

namespace BirkhoffMix.Reflection
open MeasureTheory Set
open scoped ContinuousMap NNReal Classical
variable {k : ℕ} {a : ℝ}

/-- Project a raw matrix path and extend it constantly to negative times. -/
def projectedDriver (w : Driver k) : C(ℝ, V k) :=
  ⟨fun t => ⟨«Π» k (w t.toNNReal), proj_mem _⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

lemma measurable_projectedDriver : Measurable (projectedDriver (k := k)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((«Π» k).continuous.comp (continuous_eval_const t.toNNReal)).subtype_mk
    (fun _ => proj_mem _)).measurable

/-- Adapt the global X1 path map on the relative body to raw matrix inputs.
The density witness is required only on projected paths with admissible starts. -/
theorem normalMap_of_projected_paths (hk : 0 < k) (ha : 0 < a)
    (F : relativeBody k a × C(ℝ, V k) → C(ℝ, V k × V k)) (mF : Measurable F)
    (cF : ∀ (x : relativeBody k a) (w w' : C(ℝ, V k)) (t : ℝ), 0 ≤ t →
      EqOn w w' (Icc 0 t) → F (x,w) t = F (x,w') t)
    (hp : ∀ (x : relativeBody k a) (w : Driver k) (Y : Path k),
      (∀ t : ℝ≥0, Y t = (F (x,projectedDriver w) t).1) →
      ∃ v : StieltjesFunction ℝ, NormalPath a (x.val,w) Y v ∧
        ∀ t, v t = (eVariationOn (correction (x.val,w) Y) (Icc 0 t)).toReal) :
    ∃ S : NormalMap k a, ∀ (x : relativeBody k a) (w : Driver k) (t : ℝ≥0),
      S.X (x.val,w) t = (F (x,projectedDriver w) t).1 := by
  have h0 : (0 : V k) ∈ relativeBody k a :=
    interior_subset (zero_mem_interior_relativeBody hk ha)
  let start (x : V k) : relativeBody k a :=
    if h : x ∈ relativeBody k a then ⟨x,h⟩ else ⟨0,h0⟩
  have ms : Measurable start := by
    have e : (fun x => (start x).val) = fun x => if x ∈ relativeBody k a then x else 0 := by
      funext x
      by_cases h : x ∈ relativeBody k a <;> simp [start,h]
    have h : Measurable (fun x => (start x).val) := by
      rw [e]
      exact Measurable.ite (compact_relativeBody k a).measurableSet measurable_id measurable_const
    exact h.subtype_mk (h := fun x => (start x).property)
  let X (b : Input k) : Path k :=
    ⟨fun t => (F (start b.1,projectedDriver b.2) t).1, by fun_prop⟩
  have mx : Measurable X := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_fst.comp ((continuous_eval_const (t : ℝ)).measurable.comp
      (mF.comp ((ms.comp measurable_fst).prodMk (measurable_projectedDriver.comp measurable_snd))))
  have hc : ∀ x ∈ relativeBody k a, ∀ w w' : Driver k, ∀ t : ℝ≥0,
      EqOn w w' (Icc 0 t) → X (x,w) t = X (x,w') t := by
    intro x _ w w' t he
    refine congrArg Prod.fst (cF (start x) (projectedDriver w) (projectedDriver w') t t.property ?_)
    intro r hr
    have h : r.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hr.2
    exact Subtype.ext (congrArg («Π» k) (he ⟨bot_le,h⟩))
  have ex (x : relativeBody k a) : start x.val = x := by
    simp [start,x.property]
  have e (x : relativeBody k a) (w : Driver k) (t : ℝ≥0) :
      X (x.val,w) t = (F (x,projectedDriver w) t).1 := by
    simp only [X,ContinuousMap.coe_mk,ex]
  have h : ∃ S : NormalMap k a, S.X = X := by
    apply normalMap_of_paths X mx hc
    rintro ⟨x,w⟩ hx
    exact hp ⟨x,hx⟩ w _ (e ⟨x,hx⟩ w)
  obtain ⟨S,hS⟩ := h
  exact ⟨S,by rw [hS]; exact e⟩


open Filter
open scoped Topology
variable {T : ℝ} {v : StieltjesFunction ℝ}

/-- Differentiate a primitive from the left, including singular continuous clocks. -/
lemma quotient_ae {T : ℝ} {v : StieltjesFunction ℝ} {D f : ℝ → E k} (hv : Continuous v) (hT : 0 ≤ T)
    (hf : Integrable f (clip v T))
    (hp : ∀ t ∈ Icc 0 T, (∫ s, f s ∂clip v t) = D t) :
    ∀ᵐ t ∂clip v T, Tendsto (quotient D v t) atTop (𝓝 (f t)) := by
  let g := hf.aestronglyMeasurable.mk f ∘ back v T
  have mg : Measurable g :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp (back_mono v hT).measurable
  have eg : f =ᵐ[clip v T] g ∘ v := by
    filter_upwards [clock_regular hv hT,hf.aestronglyMeasurable.ae_eq_mk] with t ht he
    simp only [g,Function.comp_apply,ht.1,he]
  have ig : IntervalIntegrable g volume (v 0) (v T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (v.mono hT),IntegrableOn,
      ← map_clip hv hT,integrable_map_measure mg.aestronglyMeasurable hv.measurable.aemeasurable]
    exact hf.congr eg
  let G := fun x => ∫ r in v 0..x, g r
  have e (t : ℝ) (ht : t ∈ Icc 0 T) : G (v t) = D t := by
    rw [← hp t ht,show G (v t) = _ from
      intervalIntegral.integral_of_le (f := g) (v.mono ht.1),← map_clip hv ht.1,
      integral_map hv.measurable.aemeasurable mg.aestronglyMeasurable]
    exact integral_congr_ae (eg.symm.filter_mono
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)))
  have hd : ∀ᵐ x ∂(clip v T).map v, HasDerivAt G (g x) x := by
    rw [map_clip hv hT]
    filter_upwards [ae_restrict_of_ae ig.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with x hx hmem
    rw [uIcc_of_le (v.mono hT)] at hx
    exact hx ⟨hmem.1.le,hmem.2⟩ _ (left_mem_Icc.mpr (v.mono hT))
  filter_upwards [ae_of_ae_map hv.measurable.aemeasurable hd,eg,clock_regular hv hT,
    show ∀ᵐ t ∂clip v T, t ∈ Ioc 0 T from ae_restrict_mem measurableSet_Ioc]
    with t ht he hr hm
  have lt (n : ℕ) : leftTime n t < t :=
    max_lt hm.1 (sub_lt_self _ (by positivity))
  have hl : Tendsto (fun n => leftTime n t) atTop (𝓝 t) := by
    simpa [leftTime,max_eq_right hm.1.le] using
      (tendsto_const_nhds (x := (0 : ℝ))).max
        ((tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
  have hlim : Tendsto (fun n => v (leftTime n t)) atTop (nhdsWithin (v t) {v t}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hv.tendsto t).comp hl,
      Eventually.of_forall fun n => (hr.2 _ (lt n)).ne⟩
  rw [he,Function.comp_apply]
  apply ((hasDerivAt_iff_tendsto_slope.mp ht).comp hlim).congr'
  filter_upwards with n
  rw [Function.comp_apply,slope_comm,slope_def_module,e t ⟨hm.1.le,hm.2⟩,
    e (leftTime n t) ⟨le_max_left _ _,(lt n).le.trans hm.2⟩]
  rfl

end BirkhoffMix.Reflection

namespace BirkhoffMix.Reflection
open Filter MeasureTheory Set
open scoped Topology Classical
variable {k : ℕ} {a : ℝ}

/-- Local Radon–Nikodym witnesses need neither consistency across horizons
nor joint measurability in the input. Left limits give a canonical version. -/
theorem NormalDensity.of_local {Z D : ℝ → E k} {v : StieltjesFunction ℝ}
    (hv : Continuous v) (hz : ∀ t ≤ 0, v t = v 0)
    (localData : ∀ T ≥ 0, ∃ f : ℝ → E k, Integrable f (clip v T) ∧
      (∀ t ∈ Icc 0 T, (∫ s, f s ∂clip v t) = D t) ∧
      ∀ᵐ t ∂clip v T, ‖f t‖ ≤ 1 ∧ Z t ∈ Body k a ∧ Inward a (Z t) (f t)) :
    NormalDensity a Z D v := by
  let P (s : ℝ) := Tendsto (quotient D v s) atTop (𝓝 (speed D v s)) ∧
    ‖speed D v s‖ ≤ 1 ∧ Z s ∈ Body k a ∧ Inward a (Z s) (speed D v s)
  have part (T : ℝ) (hT : 0 ≤ T) :
      (∀ᵐ s ∂clip v T, P s) ∧ (∫ s, speed D v s ∂clip v T) = D T := by
    obtain ⟨f,hi,hp,hn⟩ := localData T hT
    have h := quotient_ae hv hT hi hp
    have e : speed D v =ᵐ[clip v T] f := h.mono fun _ hs => limitZero_of_tendsto hs
    refine ⟨?_, (integral_congr_ae e).trans (hp T (right_mem_Icc.mpr hT))⟩
    filter_upwards [h,hn,e] with s hs hx es
    unfold P
    rw [es]
    exact ⟨hs,hx⟩
  refine ⟨hv,speed D v,?_,fun t ht => (part t ht).2⟩
  have hpos : ∀ᵐ s ∂v.measure, 0 < s := by
    have hlim : Tendsto v atBot (𝓝 (v 0)) :=
      tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht => (hz t ht).symm)
    rw [ae_iff,show {s : ℝ | ¬ 0 < s} = Iic 0 by ext; simp,
      v.measure_Iic hlim,sub_self,ENNReal.ofReal_zero]
  have hnat (n : ℕ) : ∀ᵐ s ∂v.measure, s ∈ Ioc (0 : ℝ) n → P s :=
    (ae_restrict_iff' measurableSet_Ioc).mp (part n (by positivity)).1
  filter_upwards [hpos,ae_all_iff.mpr hnat] with s hs hall
  obtain ⟨n,hn⟩ := exists_nat_gt s
  exact hall n ⟨hs,hn.le⟩

end BirkhoffMix.Reflection

namespace BirkhoffMix.Reflection
open MeasureTheory Set
open scoped NNReal RealInnerProductSpace
variable {k : ℕ} {a : ℝ}

/-- Transfer the finite-horizon inward densities in the relative space
to the ambient matrix coordinates used for the cell pushes. -/
theorem NormalPath.of_local {b : Input k} {X : Path k} {v : StieltjesFunction ℝ}
    (h0 : X 0 = b.1) (hin : ∀ t, X t ∈ relativeBody k a)
    (hv : Continuous v) (hz : ∀ t ≤ 0, v t = v 0)
    (localData : ∀ T ≥ 0, ∃ f : ℝ → V k, Integrable f (clip v T) ∧
      (∀ t ∈ Icc 0 T, (∫ s, f s ∂clip v t).val = correction b X t) ∧
      ∀ᵐ t ∂clip v T, ‖f t‖ = 1 ∧
        ∀ y ∈ relativeBody k a, 0 ≤ ⟪y - X t.toNNReal, f t⟫) :
    NormalPath a b X v := by
  refine ⟨h0,hin,NormalDensity.of_local hv hz ?_⟩
  intro T hT
  obtain ⟨f,hi,hp,hn⟩ := localData T hT
  let L : V k →L[ℝ] E k := (V k).subtypeL
  refine ⟨fun t => L (f t),L.integrable_comp hi,?_,?_⟩
  · intro t ht
    have hit : Integrable f (clip v t) :=
      hi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
    rw [L.integral_comp_comm hit]
    exact hp t ht
  filter_upwards [hn] with t ht
  refine ⟨ht.1.le,hin _,(f t).property,?_⟩
  intro z hz'
  rw [← translate_image k a] at hz'
  obtain ⟨y,hy,rfl⟩ := hz'
  rw [physical,translate,translate,add_sub_add_left_eq_sub]
  exact ht.2 y hy

end BirkhoffMix.Reflection
