module
public import BirkhoffMix.Body
public import BirkhoffMix.Walk
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal Pointwise
variable {k n : ℕ}

lemma embed_mem (x : Table k n) (hn : 1 ≤ n) : embed x ∈ Body k 1 :=
  ⟨embed_nonneg x, embed_row x hn, embed_col x hn⟩

namespace Lattice
abbrev Block (k : ℕ) := Cell k → ℝ

def block (x : E (k+1)) : Block k := fun p => x (p.1.castSucc,p.2.castSucc)

def charts (k : ℕ) := (blockEquiv k).toContinuousLinearEquiv

def shift (k : ℕ) : Block k := fun _ => 1 / ((k+1 : ℕ) : ℝ)

def back (z : Block k) : V (k+1) := (charts k).symm (z - shift k)

def lift (z : Block k) := translate 1 (back z)

def region (k : ℕ) : Set (Block k) := back ⁻¹' relativeBody (k+1) 1

lemma continuous_back : Continuous (back (k := k)) :=
  (charts k).symm.continuous.comp (continuous_id.sub continuous_const)

lemma continuous_lift : Continuous (lift (k := k)) :=
  continuous_translate.comp continuous_back

@[simp] lemma block_lift (z : Block k) : block (lift z) = z := by
  funext p
  change shift k p + (charts k) (back z) p = z p
  simp [back]

lemma back_block (v : V (k+1)) : back (block (translate 1 v)) = v := by
  apply (charts k).injective
  rw [back, ContinuousLinearEquiv.apply_symm_apply]
  funext p
  change shift k p + (charts k) v p - shift k p = _
  ring

lemma lift_block {x : E (k+1)} (hx : x ∈ Body (k+1) 1) : lift (block x) = x := by
  rw [← translate_image] at hx
  obtain ⟨v,_,rfl⟩ := hx
  rw [lift, back_block]

def coord (v : V (k+1)) := charts k v + shift k

lemma continuous_coord : Continuous (coord (k := k)) :=
  (charts k).continuous.add continuous_const

@[simp] lemma back_coord (v : V (k+1)) : back (coord v) = v := by simp [back,coord]
@[simp] lemma coord_back (z : Block k) : coord (back z) = z := by simp [back,coord]

lemma region_preimage : coord ⁻¹' region k = relativeBody (k+1) 1 := by
  ext v
  simp [region]

lemma compact_region (k : ℕ) : IsCompact (region k) := by
  have h : region k = coord '' relativeBody (k+1) 1 := by
    ext z
    exact ⟨fun hz => ⟨back z,hz,coord_back z⟩, by
      rintro ⟨v,hv,rfl⟩; simpa [region]⟩
  rw [h]
  exact (compact_relativeBody _ _).image continuous_coord

lemma convex_region (k : ℕ) : Convex ℝ (region k) := by
  intro z hz w hw a b ha hb e
  change back _ ∈ relativeBody _ _
  have h : back (a • z + b • w) = a • back z + b • back w := by
    unfold back
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, e, one_smul]
  rw [h]
  exact convex_relativeBody _ _ hz hw ha hb e

lemma region_pos (k : ℕ) : 0 < volume (region k) :=
  by
    apply volume.measure_pos_of_mem_nhds (x := coord (0 : V (k+1)))
    apply continuous_back.continuousAt.preimage_mem_nhds
    rw [back_coord]
    exact mem_interior_iff_mem_nhds.mp (zero_mem_interior_relativeBody (by omega) one_pos)

lemma coord_push (k : ℕ) :
    (relativeUniform (k+1) 1).map coord = (volume (region k))⁻¹ • volume.restrict (region k) := by
  have hm := (continuous_coord (k := k)).measurable
  have hhaar : ((volume : Measure (V (k+1))).map (charts k)).IsAddHaarMeasure :=
    (charts k).toContinuousAddEquiv.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul
    ((volume : Measure (V (k+1))).map (charts k)) volume
  rw [← Measure.coe_nnreal_smul] at h
  have ht : Measurable (fun z : Block k => z + shift k) := measurable_id.add measurable_const
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞, (relativeUniform (k+1) 1).map coord =
      c • volume.restrict (region k) := by
    rw [relativeUniform, Measure.map_smul _ hm.aemeasurable, ← region_preimage,
      ← Measure.restrict_map hm (compact_region k).measurableSet,
      show coord = (· + shift k) ∘ charts k from rfl, ← Measure.map_map ht (charts k).continuous.measurable,
      h, Measure.map_smul _ ht.aemeasurable, map_add_right_eq_self,
      Measure.restrict_smul, smul_smul]
    exact ⟨_,rfl⟩
  have hp := relativeUniform_prob (Nat.succ_pos k) one_pos
  have ht' := congrArg (fun μ : Measure (Block k) => μ univ) hc
  simp only [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ,
    smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter] at ht'
  have e := (region_pos k).ne'
  have f := (compact_region k).measure_lt_top (μ := volume) |>.ne
  have : c = (volume (region k))⁻¹ := by
    apply (ENNReal.mul_left_inj e f).mp
    rw [← ht', ENNReal.inv_mul_cancel e f]
  rw [hc,this]

def grid (k n : ℕ) : Set (Block k) :=
  region k ∩ (n : ℝ)⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ (Cell k))) : Set (Block k))

private lemma complete_integral {f : Fin (k+1) → ℝ} (hf : ∑ i, f i = 1)
    (h : ∀ i : Fin k, ∃ z : ℤ, (z : ℝ) = n * f i.castSucc) :
    ∀ i, ∃ z : ℤ, (z : ℝ) = n * f i := by
  intro i
  refine Fin.lastCases ?_ h i
  choose z hz using h
  refine ⟨(n : ℤ) - ∑ i, z i, ?_⟩
  rw [Fin.sum_univ_castSucc] at hf
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum, hz, ← Finset.mul_sum]
  linear_combination -(n : ℝ) * hf

lemma table_of_grid (hn : 0 < n) {z : Block k} (hz : z ∈ grid k n) :
    ∃ x : Table (k+1) n, embed x = lift z := by
  have : NeZero n := ⟨hn.ne'⟩
  have hx : lift z ∈ Body (k+1) 1 := hz.1
  have hc (i j : Fin k) : ∃ a : ℤ, (a : ℝ) = n * lift z (i.castSucc,j.castSucc) := by
    change ∃ a : ℤ, (a : ℝ) = n * block (lift z) (i,j)
    rw [block_lift]
    simpa using BoxIntegral.unitPartition.mem_smul_span_iff.mp hz.2 (i,j)
  have all (i j : Fin (k+1)) : ∃ a : ℤ, (a : ℝ) = n * lift z (i,j) :=
    complete_integral (f := fun l => lift z (l,j)) (hx.2.2 j)
      (fun u => complete_integral (f := fun l => lift z (u.castSucc,l)) (hx.2.1 _) (hc u) j) i
  choose a ha using all
  refine ⟨⟨a, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    have h : 0 ≤ (a i j : ℝ) := (ha i j).symm ▸ mul_nonneg (Nat.cast_nonneg _) (hx.1 _)
    exact_mod_cast h
  · intro i
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sum, ha, ← Finset.mul_sum, Int.cast_natCast]
    rw [show ∑ j, lift z (i,j) = 1 from hx.2.1 i, mul_one]
  · intro j
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sum, ha, ← Finset.mul_sum, Int.cast_natCast]
    rw [show ∑ i, lift z (i,j) = 1 from hx.2.2 j, mul_one]
  · ext ⟨i,j⟩
    change (a i j : ℝ) / n = _
    rw [ha, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]

def tableGrid (hn : 0 < n) (x : Table (k+1) n) : ↥(grid k n) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨block (embed x), ?_, BoxIntegral.unitPartition.mem_smul_span_iff.mpr ?_⟩
  · change lift (block (embed x)) ∈ Body _ _
    rw [lift_block (embed_mem x hn)]
    exact embed_mem x hn
  · rintro ⟨i,j⟩
    refine ⟨x.entry i.castSucc j.castSucc, ?_⟩
    change algebraMap ℤ ℝ _ = (n : ℝ) * ((x.entry i.castSucc j.castSucc : ℝ) / n)
    rw [Algebra.algebraMap_eq_smul_one, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    simp

def gridEquiv (k : ℕ) (hn : 0 < n) : Table (k+1) n ≃ ↥(grid k n) :=
  Equiv.ofBijective (tableGrid hn) (by
    constructor
    · intro x y e
      have h : lift (block (embed x)) = lift (block (embed y)) :=
        congrArg lift (congrArg Subtype.val e)
      rw [lift_block (embed_mem x hn), lift_block (embed_mem y hn)] at h
      exact embed_injective _ hn h
    · rintro ⟨z,hz⟩
      obtain ⟨x,hx⟩ := table_of_grid hn hz
      refine ⟨x,Subtype.ext ?_⟩
      change block (embed x) = z
      rw [hx,block_lift])

lemma grid_apply (hn : 0 < n) (x : Table (k+1) n) :
    (gridEquiv k hn x).val = block (embed x) := rfl

private lemma reindex {α β : Type} [Fintype α] (e : α ≃ β) (f : β → ℝ) (g : α → ℝ)
    (h : ∀ a, f (e a) = g a) : (∑' b, f b) = ∑ a, g a := by
  rw [← e.tsum_eq, tsum_fintype]
  exact Finset.sum_congr rfl fun a _ => h a

lemma grid_sum (hn : 0 < n) (F : E (k+1) → ℝ) :
    (∑' z : ↥(grid k n), F (lift z)) = ∑ x : Table (k+1) n, F (embed x) := by
  apply reindex (gridEquiv k hn)
  intro x
  rw [grid_apply, lift_block (embed_mem x hn)]

lemma cell_card (k : ℕ) : Fintype.card (Cell k) = d (k+1) := by
  simp [Cell,d,sq]

lemma riemann (k : ℕ) (F : E (k+1) → ℝ) (hF : Continuous F) :
    Tendsto (fun n : ℕ => (∑ x : Table (k+1) n, F (embed x)) / (n : ℝ) ^ d (k+1))
      atTop (𝓝 (∫ z in region k, F (lift z))) := by
  have h := tendsto_tsum_div_pow_atTop_integral (region k) (F ∘ lift)
    (hF.comp continuous_lift) (compact_region k).isBounded (compact_region k).measurableSet
    ((convex_region k).addHaar_frontier volume)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (∑' z : ↥(grid k n), F (lift z)) / (n : ℝ) ^ Fintype.card (Cell k) = _
  rw [grid_sum hn, cell_card]

lemma vol_pos (k : ℕ) : 0 < volume.real (region k) :=
  ENNReal.toReal_pos (region_pos k).ne' (compact_region k).measure_lt_top.ne

lemma card_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (Fintype.card (Table (k+1) n) : ℝ) / (n : ℝ) ^ d (k+1))
      atTop (𝓝 (volume.real (region k))) := by
  simpa [integral_const] using riemann k (fun _ => 1) continuous_const

lemma integral_coord (k : ℕ) (F : E (k+1) → ℝ) (hF : Continuous F) :
    (∫ z in region k, F (lift z)) / volume.real (region k) =
      ∫ x, F x ∂bodyUniform (k+1) 1 := by
  have h := integral_map (μ := relativeUniform (k+1) 1) continuous_coord.aemeasurable
    (f := F ∘ lift) (hF.comp continuous_lift).aestronglyMeasurable
  rw [coord_push, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h
  simp only [Function.comp_apply, lift, back_coord] at h
  rw [bodyUniform, integral_map continuous_translate.aemeasurable hF.aestronglyMeasurable,
    ← h, div_eq_inv_mul]
  rfl

end Lattice

def CardGrowth (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (Fintype.card (Table k n) : ℝ) / (n : ℝ)^d k)
    atTop (𝓝 c)

def WeakUniform (k : ℕ) : Prop :=
  ∀ F : E k → ℝ, Continuous F →
    Tendsto (fun n : ℕ => (∑ x : Table k n, F (embed x)) / Fintype.card (Table k n))
      atTop (𝓝 (∫ x, F x ∂bodyUniform k 1))

theorem cardGrowth (hk : 1 ≤ k) : CardGrowth k := by
  cases k with
  | zero => omega
  | succ k => exact ⟨_,Lattice.vol_pos k,Lattice.card_limit k⟩

theorem weakUniform (hk : 1 ≤ k) : WeakUniform k := by
  cases k with
  | zero => omega
  | succ k =>
    intro F hF
    have h := (Lattice.riemann k F hF).div (Lattice.card_limit k) (Lattice.vol_pos k).ne'
    rw [Lattice.integral_coord k F hF] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by positivity : (n : ℝ) ^ d (k+1) ≠ 0) _ _

namespace Lattice

def radius (k : ℕ) := ‖(charts k).symm.toContinuousLinearMap‖ + 1

lemma radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

lemma rounding (hn : 0 < n) (v : V (k+1)) :
    ∃ z : Block k, (∀ p, ∃ a : ℤ, (a : ℝ) = n * z p) ∧
      ‖back z - v‖ ≤ radius k / n := by
  let z : Block k := fun p => (⌊(n : ℝ) * coord v p⌋ : ℝ) / n
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨z, fun p => ⟨⌊(n : ℝ) * coord v p⌋, (mul_div_cancel₀ _ hn'.ne').symm⟩, ?_⟩
  have h : ‖z - coord v‖ ≤ 1 / (n : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro p
    rw [Pi.sub_apply, Real.norm_eq_abs]
    unfold z
    rw [div_sub' hn'.ne', abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((n : ℝ) * coord v p),
      Int.lt_floor_add_one ((n : ℝ) * coord v p)]
  let L := (charts k).symm.toContinuousLinearMap
  have e : back z - v = L (z - coord v) := by
    rw [show z - coord v = (z - shift k) - charts k v by unfold coord; abel, map_sub]
    simp [L,back]
  rw [e]
  calc
    _ ≤ ‖L‖ * ‖z - coord v‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h (norm_nonneg L)
    _ ≤ radius k / n := by
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (show ‖L‖ ≤ ‖L‖ + 1 by simp) hn'.le

lemma shrink_grid (hn : 0 < n) (v : V (k+1)) (hv : v ∈ relativeBody (k+1) 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : radius k / n ≤ t * (1 / ((k+1 : ℕ) : ℝ))) :
    ∃ x : Table (k+1) n, dist (embed x) (translate 1 v) ≤ radius k / n + t * ‖v‖ := by
  let w := (1-t) • v
  obtain ⟨z,hz,he⟩ := rounding hn w
  have hreg : z ∈ region k := by
    apply (mem_relativeBody _).mpr
    intro p
    have h : ‖(back z).val p - w.val p‖ ≤ radius k / n :=
      (PiLp.norm_apply_le (back z - w).val p).trans he
    rw [Real.norm_eq_abs] at h
    change |(back z).val p - (1-t) * v.val p| ≤ _ at h
    linarith [(abs_le.mp h).1, mul_nonneg (sub_nonneg.mpr ht') ((mem_relativeBody v).mp hv p)]
  have : NeZero n := ⟨hn.ne'⟩
  have hg : z ∈ grid k n := ⟨hreg, BoxIntegral.unitPartition.mem_smul_span_iff.mpr (by
    simpa using hz)⟩
  obtain ⟨x,hx⟩ := table_of_grid hn hg
  refine ⟨x, ?_⟩
  rw [hx,lift,translate,translate,dist_add_left,dist_eq_norm]
  change ‖back z - v‖ ≤ _
  rw [← sub_add_sub_cancel (back z) w v]
  apply (norm_add_le _ _).trans
  refine add_le_add he ?_
  rw [show w - v = -(t • v) by unfold w; rw [sub_smul,one_smul]; abel,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]

end Lattice

def CoverRadius (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Body k 1,
    ∃ y : Table k n, dist (embed y) x ≤ C / n

open BirkhoffMix.Lattice in
theorem coverRadius (hk : 1 ≤ k) : CoverRadius k := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (compact_relativeBody (k+1) 1).isBounded
    let A := ((k+1 : ℕ) : ℝ) * radius k
    have hr := radius_pos k
    have hA : 0 < A := by unfold A; positivity
    let D := Real.sqrt (2 * ((k+1 : ℕ) : ℝ) * (1:ℝ)^2)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    refine ⟨radius k + A * |B| + A * D, by positivity, ?_⟩
    intro n hn x hx
    have hn' : 0 < (n : ℝ) := by positivity
    by_cases h : A ≤ n
    · rw [← translate_image] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      obtain ⟨y,hy⟩ := shrink_grid hn v hv (div_nonneg hA.le hn'.le) ((div_le_one hn').mpr h)
        (by unfold A; apply le_of_eq; field_simp)
      refine ⟨y,hy.trans ?_⟩
      rw [div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hB v hv).trans (le_abs_self B)) hA.le)).trans
          (le_add_of_nonneg_right (mul_nonneg hA.le hD))) hn'.le
    · refine ⟨vertex _ _, (Real.le_sqrt_of_sq_le
        (body_dist_sq_le (embed_mem (vertex _ n) hn) hx)).trans ?_⟩
      apply (le_div_iff₀ hn').mpr
      change D * n ≤ _
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_of_not_ge h) hD).trans
        (le_add_of_nonneg_left (by positivity))

/-- Integer entries in ambient Euclidean space, before scaling. -/
def raw (x : Table k n) : E k := WithLp.toLp 2 fun p => (x.entry p.1 p.2 : ℝ)

def gap (x y : Table k n) : ℤ := ∑ i, ∑ j, |x.entry i j - y.entry i j|

namespace Lattice

private lemma deficit {f g : Fin k → ℤ} (h : ∑ i, f i = ∑ i, g i) (e : f ≠ g) :
    ∃ i, f i < g i := by
  by_contra! a
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact h.symm.not_lt (Finset.sum_lt_sum (fun j _ => a j)
    ⟨i,Finset.mem_univ _, lt_of_le_of_ne (a i) (Ne.symm hi)⟩)

/-- Greedy repair of one deficit. The opposite corner can cost at most one unit. -/
lemma repair (x y : Table k n) (e : x ≠ y) :
    ∃ z, (graph k n).Adj x z ∧ gap z y + 2 ≤ gap x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt Table.ext e)
  obtain ⟨l,hl⟩ := deficit ((x.row i).trans (y.row i).symm) hi
  obtain ⟨m,hm⟩ := deficit ((y.row i).trans (x.row i).symm) (Ne.symm hi)
  obtain ⟨j,hj⟩ := deficit ((y.col l).trans (x.col l).symm) (by
    intro he; exact hl.ne (congrFun he i).symm)
  have a : i ≠ j := by intro h; subst j; omega
  have b : l ≠ m := by intro h; subst m; omega
  obtain ⟨z,hz⟩ := rect_legal x a b ((y.nonneg _ _).trans_lt hm) ((y.nonneg _ _).trans_lt hj)
  refine ⟨z,move_rect a b hz, ?_⟩
  have h (u v : Fin k) :
      |z.entry u v - y.entry u v| + (if u = i then if v = l then 2 else 0 else 0) ≤
        |x.entry u v - y.entry u v| + (z.entry u v - x.entry u v) := by
    rw [hz]
    simp only [Pi.add_apply,rect,line]
    by_cases ui : u = i
    · subst u
      by_cases vl : v = l
      · subst v; simp [a,b, abs_eq_max_neg]; omega
      by_cases vm : v = m
      · subst v; simp [a,b.symm, abs_eq_max_neg]; omega
      simp [a,vl,vm]
    by_cases uj : u = j
    · subst u
      by_cases vl : v = l
      · subst v; simp [a.symm,b, abs_eq_max_neg]; omega
      by_cases vm : v = m
      · subst v; simp [a.symm,b.symm, abs_eq_max_neg]; omega
      simp [a.symm,vl,vm]
    simp [ui,uj]
  have r := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) fun v _ => h u v
  simpa [gap,Finset.sum_add_distrib,Finset.sum_sub_distrib, z.row, x.row,
    Finset.sum_ite_irrel] using r

lemma path_gap (x y : Table k n) :
    2 * ((graph k n).dist x y : ℤ) ≤ gap x y := by
  have nonneg (z : Table k n) : 0 ≤ gap z y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  induction t : (gap x y).toNat using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    by_cases e : x = y
    · subst x; simp [gap]
    obtain ⟨z,hz,gz⟩ := repair x y e
    have nz := nonneg z
    have b := ih (gap z y).toNat (by omega) z rfl
    have r : (graph k n).dist x y ≤ 1 + (graph k n).dist z y := by
      simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hz] using
        ((graph_connected k n).dist_triangle (u := x) (v := z) (w := y))
    omega

lemma gap_le (x y : Table k n) : (gap x y : ℝ) ≤ k * dist (raw x) (raw y) := by
  let v := raw x - raw y
  have h : (gap x y : ℝ) = ∑ p, |v p| := by
    rw [Fintype.sum_prod_type]
    simp [gap,v,raw]
  rw [h,dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_sq]
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Cell k => (1 : ℝ))
    (fun p => |v p|)
  simp only [one_mul, sq_abs, one_pow, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at c
  simpa [Cell,sq,v] using c

private lemma line_sq {i j : Fin k} (h : i ≠ j) :
    ∑ u, (line i j u : ℝ)^2 = 2 := by
  have e (u : Fin k) : (line i j u : ℝ)^2 =
      (if u = i then 1 else 0) + (if u = j then 1 else 0) := by
    by_cases a : u = i
    · subst u; simp [line,h]
    by_cases b : u = j <;> simp [line,a,b,h.symm]
  simp_rw [e]
  norm_num [Finset.sum_add_distrib]

lemma edge_length {x y : Table k n} (h : (graph k n).Adj x y) :
    dist (raw x) (raw y) = 2 := by
  obtain ⟨⟨⟨⟨i,j⟩,a⟩,⟨⟨l,m⟩,b⟩⟩,e⟩ := (show Move x y from h)
  change i < j at a
  change l ≠ m at b
  have d : dist (raw x) (raw y)^2 = 4 := by
    rw [dist_comm, dist_eq_norm, norm_sq, Fintype.sum_prod_type]
    simp only [raw, PiLp.sub_apply, e, Pi.add_apply, Int.cast_add,
      add_sub_cancel_left, delta,rect,Int.cast_mul,mul_pow, ← Finset.mul_sum,
      line_sq b, ← Finset.sum_mul, line_sq a.ne]
    norm_num
  nlinarith [dist_nonneg (x := raw x) (y := raw y)]

lemma walk_lower {x y : Table k n} (p : (graph k n).Walk x y) :
    dist (raw x) (raw y) ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons u v w h q ih =>
    refine (dist_triangle _ (raw v) _).trans ?_
    rw [edge_length h, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end Lattice

def PathMetric (k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ x y : Table k n,
    dist (raw x) (raw y) / 2 ≤ ((graph k n).dist x y : ℝ) ∧
    ((graph k n).dist x y : ℝ) ≤ k / 2 * dist (raw x) (raw y)

theorem pathMetric (k : ℕ) : PathMetric k := by
  intro n x y
  obtain ⟨p,hp⟩ := (graph_connected k n).exists_walk_length_eq_dist x y
  have h := Lattice.walk_lower p
  rw [hp] at h
  have b : 2 * ((graph k n).dist x y : ℝ) ≤ gap x y := by exact_mod_cast Lattice.path_gap x y
  constructor <;> linarith [Lattice.gap_le x y]

theorem lattice_spec (hk : 2 ≤ k) :
    CoverRadius k ∧ CardGrowth k ∧ WeakUniform k ∧ PathMetric k :=
  ⟨coverRadius (by omega), cardGrowth (by omega), weakUniform (by omega), pathMetric k⟩

end BirkhoffMix
