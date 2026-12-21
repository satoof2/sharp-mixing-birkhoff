module

public import BirkhoffMix.Matrix
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory Set Metric
open scoped ENNReal Topology

variable {k : ℕ} {a b : ℝ}

def Body (k : ℕ) (a : ℝ) : Set (E k) :=
  {x | (∀ p, 0 ≤ x p) ∧ (∀ i, rowSum x i = a) ∧ ∀ j, colSum x j = a}

def center (k : ℕ) (a : ℝ) : E k := WithLp.toLp 2 fun _ => a / k

def translate (a : ℝ) (v : V k) : E k := center k a + v.val

def relativeBody (k : ℕ) (a : ℝ) : Set (V k) := translate a ⁻¹' Body k a

@[fun_prop] theorem continuous_translate : Continuous (translate (k := k) a) :=
  continuous_const.add continuous_subtype_val

theorem closed_body (k : ℕ) (a : ℝ) : IsClosed (Body k a) := by
  simp only [Body, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun p => isClosed_le continuous_const ?_)
    (IsClosed.inter (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun j => isClosed_eq ?_ continuous_const))
  · exact PiLp.continuous_apply _ _ _
  · unfold rowSum
    fun_prop
  · unfold colSum
    fun_prop

theorem convex_body (k : ℕ) (a : ℝ) : Convex ℝ (Body k a) := by
  intro x hx y hy s t hs ht h
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · exact add_nonneg (mul_nonneg hs (hx.1 p)) (mul_nonneg ht (hy.1 p))
  · simp only [rowSum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ j, x (i,j) = a from hx.2.1 i, show ∑ j, y (i,j) = a from hy.2.1 i,
      ← add_mul, h, one_mul]
  · simp only [colSum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, x (i,j) = a from hx.2.2 j, show ∑ i, y (i,j) = a from hy.2.2 j,
      ← add_mul, h, one_mul]

theorem body_norm_sq_le {x : E k} (hx : x ∈ Body k a) : ‖x‖^2 ≤ k * a^2 := by
  rw [norm_sq, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _i : Fin k, a^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hr : ∑ j, x (i,j) = a := hx.2.1 i
      calc
        _ ≤ ∑ j, x (i,j) * a := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (f := fun t => x (i,t)) (fun t _ => hx.1 (i,t))
              (Finset.mem_univ j)).trans_eq hr) (hx.1 _)
        _ = _ := by rw [← Finset.sum_mul, hr, sq]
    _ = _ := by simp

theorem compact_body (k : ℕ) (a : ℝ) : IsCompact (Body k a) := by
  refine isCompact_iff_isClosed_bounded.mpr ⟨closed_body k a, ?_⟩
  exact isBounded_iff_forall_norm_le.mpr ⟨_, fun _ hx => Real.le_sqrt_of_sq_le (body_norm_sq_le hx)⟩

theorem body_dist_sq_le {x y : E k} (hx : x ∈ Body k a) (hy : y ∈ Body k a) :
    dist x y ^ 2 ≤ 2 * k * a^2 := by
  rw [dist_eq_norm, norm_sq]
  calc
    _ ≤ ∑ p, (x p ^ 2 + y p ^ 2) := by
      refine Finset.sum_le_sum fun p _ => ?_
      change (x p - y p)^2 ≤ _
      nlinarith [mul_nonneg (hx.1 p) (hy.1 p)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← norm_sq, ← norm_sq]
      linarith [body_norm_sq_le hx, body_norm_sq_le hy]

theorem body_diam_sq_le (k : ℕ) (a : ℝ) : diam (Body k a)^2 ≤ 2 * k * a^2 := by
  have h := diam_le_of_forall_dist_le (s := Body k a) (Real.sqrt_nonneg (2 * k * a^2))
    fun _ hx _ hy => Real.le_sqrt_of_sq_le (body_dist_sq_le hx hy)
  exact (pow_le_pow_left₀ diam_nonneg h 2).trans_eq (Real.sq_sqrt (by positivity))

private theorem center_sum (a : ℝ) (i : Fin k) : ∑ _j : Fin k, a / (k : ℝ) = a := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem mem_relativeBody (v : V k) :
    v ∈ relativeBody k a ↔ ∀ p, 0 ≤ a / k + v.val p := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_, fun j => ?_⟩⟩
  · change ∑ j, (a / (k : ℝ) + v.val (i,j)) = a
    rw [Finset.sum_add_distrib, center_sum a i, v.property.1, add_zero]
  · change ∑ i, (a / (k : ℝ) + v.val (i,j)) = a
    rw [Finset.sum_add_distrib, center_sum a j, v.property.2, add_zero]

theorem translate_image (k : ℕ) (a : ℝ) :
    translate a '' relativeBody k a = Body k a := by
  refine Subset.antisymm (image_preimage_subset _ _) ?_
  intro x hx
  have hv : x - center k a ∈ V k := by
    constructor
    · intro i
      change ∑ j, (x (i,j) - a / (k : ℝ)) = 0
      rw [Finset.sum_sub_distrib, center_sum a i, show ∑ j, x (i,j) = a from hx.2.1 i, sub_self]
    · intro j
      change ∑ i, (x (i,j) - a / (k : ℝ)) = 0
      rw [Finset.sum_sub_distrib, center_sum a j, show ∑ i, x (i,j) = a from hx.2.2 j, sub_self]
  let v : V k := ⟨_, hv⟩
  have he : translate a v = x := by simp [translate, v]
  exact ⟨v, show translate a v ∈ Body k a by rwa [he], he⟩

theorem convex_relativeBody (k : ℕ) (a : ℝ) : Convex ℝ (relativeBody k a) := by
  intro v hv w hw s t hs ht h
  apply (mem_relativeBody _).mpr
  intro p
  change 0 ≤ a / (k : ℝ) + (s * v.val p + t * w.val p)
  linarith [mul_nonneg hs ((mem_relativeBody v).mp hv p),
    mul_nonneg ht ((mem_relativeBody w).mp hw p), congrArg (· * (a / (k : ℝ))) h]

theorem compact_relativeBody (k : ℕ) (a : ℝ) : IsCompact (relativeBody k a) := by
  refine isCompact_iff_isClosed_bounded.mpr ⟨(closed_body k a).preimage continuous_translate, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (k * a^2) + ‖center k a‖, fun v hv => ?_⟩
  have h := Real.le_sqrt_of_sq_le (body_norm_sq_le (show translate a v ∈ Body k a from hv))
  have g := norm_sub_le (translate a v) (center k a)
  rw [translate, add_sub_cancel_left] at g
  exact g.trans (add_le_add h le_rfl)

theorem ball_subset_relativeBody (k : ℕ) (a : ℝ) :
    ball (0 : V k) (a / k) ⊆ relativeBody k a := by
  intro v hv
  rw [mem_ball, dist_zero_right] at hv
  apply (mem_relativeBody _).mpr
  intro p
  have h : ‖v.val p‖ < a / k := (PiLp.norm_apply_le v.val p).trans_lt hv
  rw [Real.norm_eq_abs] at h
  linarith [(abs_lt.mp h).1]

theorem zero_mem_interior_relativeBody (hk : 0 < k) (ha : 0 < a) :
    (0 : V k) ∈ interior (relativeBody k a) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (ball_mem_nhds _ (div_pos ha (Nat.cast_pos.mpr hk))) (ball_subset_relativeBody k a))

theorem relative_volume_pos (hk : 0 < k) (ha : 0 < a) :
    0 < volume (relativeBody k a) :=
  volume.measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp
    (zero_mem_interior_relativeBody hk ha))

theorem relative_volume_lt_top (k : ℕ) (a : ℝ) :
    volume (relativeBody k a) < ∞ := (compact_relativeBody k a).measure_lt_top

/-- Normalized intrinsic volume before translating back to the affine hull. -/
def relativeUniform (k : ℕ) (a : ℝ) : Measure (V k) :=
  (volume (relativeBody k a))⁻¹ • volume.restrict (relativeBody k a)

def bodyUniform (k : ℕ) (a : ℝ) : Measure (E k) :=
  (relativeUniform k a).map (translate a)

theorem relativeUniform_prob (hk : 0 < k) (ha : 0 < a) :
    IsProbabilityMeasure (relativeUniform k a) := by
  constructor
  rw [relativeUniform, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  exact ENNReal.inv_mul_cancel (relative_volume_pos hk ha).ne' (relative_volume_lt_top k a).ne

theorem bodyUniform_prob (hk : 0 < k) (ha : 0 < a) :
    IsProbabilityMeasure (bodyUniform k a) := by
  have := relativeUniform_prob hk ha
  constructor
  rw [bodyUniform, Measure.map_apply continuous_translate.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem bodyUniform_support (hk : 0 < k) (ha : 0 < a) :
    (bodyUniform k a).support = Body k a := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed (closed_body k a)
    change bodyUniform k a (Body k a)ᶜ = 0
    rw [bodyUniform, Measure.map_apply continuous_translate.measurable
      (closed_body k a).measurableSet.compl, preimage_compl, relativeUniform, smul_apply]
    simp [relativeBody, Measure.restrict_apply ((closed_body k a).measurableSet.preimage
      continuous_translate.measurable).compl]
  rw [← translate_image]
  rintro _ ⟨v,hv,rfl⟩
  have hmem : v ∈ (volume.restrict (relativeBody k a)).support := by
    have h := (convex_relativeBody k a).closure_interior_eq_closure_of_nonempty_interior
      ⟨0, zero_mem_interior_relativeBody hk ha⟩
    have hv' : v ∈ closure (interior (relativeBody k a)) := h.symm ▸ subset_closure hv
    apply closure_minimal _ Measure.isClosed_support hv'
    intro w hw
    exact Measure.interior_inter_support ⟨hw, by rw [Measure.support_eq_univ]; trivial⟩
  rw [(nhds_basis_opens _).mem_measureSupport]
  rintro U ⟨hu,ho⟩
  rw [bodyUniform, Measure.map_apply continuous_translate.measurable ho.measurableSet,
    relativeUniform, smul_apply, smul_eq_mul]
  apply pos_iff_ne_zero.mpr
  apply mul_ne_zero (ENNReal.inv_ne_zero.mpr (relative_volume_lt_top k a).ne)
  exact ne_of_gt
    ((Measure.mem_support_iff_forall v).mp hmem _
      (continuous_translate.continuousAt (ho.mem_nhds hu)))

/-- Any linear change of coordinates carrying one centered body onto another
preserves normalized volume. The Haar scalar cancels by comparing total masses. -/
theorem map_relativeUniform (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (e : V k ≃L[ℝ] V k) (he : e ⁻¹' relativeBody k b = relativeBody k a) :
    (relativeUniform k a).map e = relativeUniform k b := by
  have hm := e.continuous.measurable
  have hhaar : ((volume : Measure (V k)).map e).IsAddHaarMeasure :=
    e.toContinuousAddEquiv.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul ((volume : Measure (V k)).map e) volume
  rw [← Measure.coe_nnreal_smul] at h
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞, (relativeUniform k a).map e =
      c • volume.restrict (relativeBody k b) := by
    unfold relativeUniform
    rw [Measure.map_smul _ hm.aemeasurable, ← he,
      ← Measure.restrict_map hm (compact_relativeBody k b).measurableSet, h,
      Measure.restrict_smul, smul_smul]
    exact ⟨_, rfl⟩
  have hp := relativeUniform_prob hk ha
  have ht := congrArg (fun μ : Measure (V k) => μ univ) hc
  simp only [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ,
    smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter] at ht
  have heq : c = (volume (relativeBody k b))⁻¹ := by
    apply (ENNReal.mul_left_inj (relative_volume_pos hk hb).ne'
      (relative_volume_lt_top k b).ne).mp
    rw [← ht, ENNReal.inv_mul_cancel (relative_volume_pos hk hb).ne'
      (relative_volume_lt_top k b).ne]
  rw [hc, heq, relativeUniform]

theorem map_bodyUniform (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (e : V k ≃L[ℝ] V k) (he : e ⁻¹' relativeBody k b = relativeBody k a)
    (f : E k → E k) (hf : Continuous f) (hf' : f ∘ translate a = translate b ∘ e) :
    (bodyUniform k a).map f = bodyUniform k b := by
  unfold bodyUniform
  rw [Measure.map_map hf.measurable continuous_translate.measurable, hf',
    ← Measure.map_map continuous_translate.measurable e.continuous.measurable,
    map_relativeUniform hk ha hb e he]

theorem map_bodyUniform_smul (hk : 0 < k) (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    (bodyUniform k a).map (fun x => r • x) = bodyUniform k (r * a) := by
  let e := (LinearEquiv.smulOfNeZero ℝ (V k) r hr.ne').toContinuousLinearEquiv
  apply map_bodyUniform hk ha (mul_pos hr ha) e _ _ (by fun_prop)
  · funext v
    ext p
    change r * (a / (k : ℝ) + v.val p) = r * a / (k : ℝ) + r * v.val p
    ring
  · ext v
    rw [mem_preimage, mem_relativeBody, mem_relativeBody]
    apply forall_congr'
    intro p
    change 0 ≤ r * a / (k : ℝ) + r * v.val p ↔ _
    rw [mul_div_assoc, ← mul_add, mul_nonneg_iff_of_pos_left hr]

/-- Reindex the rows and columns independently. -/
def permute (σ τ : Equiv.Perm (Fin k)) : E k →ₗ[ℝ] E k where
  toFun x := WithLp.toLp 2 fun p => x (σ p.1, τ p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permute_mem_V (σ τ : Equiv.Perm (Fin k)) (v : V k) :
    permute σ τ v.val ∈ V k := by
  constructor
  · intro i
    exact (Equiv.sum_comp τ (fun j => v.val (σ i,j))).trans (v.property.1 _)
  · intro j
    exact (Equiv.sum_comp σ (fun i => v.val (i,τ j))).trans (v.property.2 _)

def permuteV (σ τ : Equiv.Perm (Fin k)) : V k ≃ₗ[ℝ] V k where
  toFun v := ⟨_, permute_mem_V σ τ v⟩
  invFun v := ⟨_, permute_mem_V σ.symm τ.symm v⟩
  left_inv v := by
    ext ⟨i,j⟩
    change v.val (σ (σ.symm i), τ (τ.symm j)) = v.val (i,j)
    simp
  right_inv v := by
    ext ⟨i,j⟩
    change v.val (σ.symm (σ i), τ.symm (τ j)) = v.val (i,j)
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem map_bodyUniform_permute (hk : 0 < k) (ha : 0 < a) (σ τ : Equiv.Perm (Fin k)) :
    (bodyUniform k a).map (permute σ τ) = bodyUniform k a := by
  refine map_bodyUniform hk ha ha (permuteV σ τ).toContinuousLinearEquiv ?_ _
    (permute σ τ).continuous_of_finiteDimensional rfl
  ext v
  rw [mem_preimage, mem_relativeBody, mem_relativeBody]
  constructor
  · intro h
    rintro ⟨i,j⟩
    have g : 0 ≤ a / k + v.val (σ (σ.symm i), τ (τ.symm j)) := h (σ.symm i, τ.symm j)
    simpa using g
  · exact fun h p => h (σ p.1, τ p.2)

end BirkhoffMix
