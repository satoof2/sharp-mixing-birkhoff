module
public import BirkhoffMix.Contact
import all BirkhoffMix.Uniform

@[expose] public section
noncomputable section
namespace BirkhoffMix.Vanish
open Reflection Increment Contact Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

variable {k : ℕ} {η δ : ℝ}

def maxAtHalfLE (η : ℝ) (Y : ℝ → E k) : Prop := M Y (k/2) ≤ η

lemma half_bound {Y : ℝ → E k} (hk : 0 < k) (h : belowBoth δ Y) :
    M Y (k/2) < δ + δ^2/2 := by
  have hh := (h.scaled hk (s := 1/2) (by norm_num)).1
  rw [← mul_div_assoc,mul_one] at hh
  have he : U δ ((↑(1/2 : ℝ≥0)) : ℝ) = δ + δ^2/2 := by
    norm_num [U,z]
  rw [he,H] at hh
  exact lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg
    (div_nonneg (energyQ_nonneg (Y ((k/2 : ℝ≥0) : ℝ))) (Nat.cast_nonneg _)) (by norm_num))) hh

variable {S : ℕ → Type*} {μ : (k : ℕ) → S k → Measure (Driver k)}
    {P : (k : ℕ) → S k → HeatKernel k}
    {A : (k : ℕ) → S k → NormalMap k k} {y : (k : ℕ) → S k → V k}

/-- The physical table has margins k. Its maximum divided by k vanishes at k/2. -/
theorem vanish
    (h : ∀ (k : ℕ) s, ReflectedRealization k (P k s) (μ k s) (translate k (y k s))
      (fun w => (A k s).Z (y k s,w)) (fun w => (A k s).L (y k s,w)))
    (hη : 0 < η) :
    HighProb μ (fun k s => {w | maxAtHalfLE η ((A k s).Z (y k s,w))}) := by
  let d := min 1 (η/2)
  have hd : 0 < d := lt_min one_pos (half_pos hη)
  have he : d + d^2/2 ≤ η := by
    have h1 : d ≤ 1 := min_le_left _ _
    have h2 : d ≤ η/2 := min_le_right _ _
    nlinarith
  intro ε hε
  filter_upwards [comparison h hd ε hε,eventually_gt_atTop 0] with k hk hk0 s
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hk s)
  exact fun _ hw => (half_bound hk0 hw).le.trans he

def large (k : ℕ) (η : ℝ) : Set (E k) := {z | ∃ p, η < z p}

lemma measurable_large (k : ℕ) (η : ℝ) : MeasurableSet (large k η) := by
  simp only [large,ofPred_exists]
  exact MeasurableSet.iUnion fun p =>
    measurableSet_lt measurable_const (PiLp.continuous_apply _ _ p).measurable

/-- Transfer the failure event from the unit-margin heat law to the driver. -/
lemma failure_le {K D : HeatKernel k} {x : V k} {ν : Measure (Driver k)}
    {Z L : Driver k → ℝ → E k}
    (h : ReflectedRealization k D ν (translate k ((k : ℝ) • x)) Z L)
    (hK : NeumannSpec k 1 K) (hD : NeumannSpec k k D) (hu : NeumannUnique k 1)
    (hk : 2 ≤ k) (hx : x ∈ relativeBody k 1) (η : ℝ) :
    affineHeatLaw K 1 (1/(2*k)) x (large k η) ≤ ν {w | maxAtHalfLE η (Z w)}ᶜ := by
  obtain ⟨b,_,hb,hlaw,_⟩ := h.law
  have he : (k : ℝ) • x = b := by unfold translate at hb; exact Subtype.ext (add_left_cancel hb.symm)
  subst b
  have hl := hK.affine_dimensionless hD hu hk (1/2) hx
  rw [div_div, ← mul_div_assoc, mul_one] at hl
  have hz : Measurable (fun w => Z w ((k/2 : ℝ≥0) : ℝ)) := (h.measurable _).fst
  have hs : Measurable (fun z : E k => (k : ℝ) • z) :=
    (continuous_id.const_smul (k : ℝ)).measurable
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have e : (fun z : E k => (k : ℝ) • z) ⁻¹' large k (η*k) = large k η := by
    ext z
    change (∃ p, η*k < (k : ℝ)*z p) ↔ ∃ p, η < z p
    simp only [mul_comm η, mul_lt_mul_iff_right₀ hk']
  rw [← e, ← Measure.map_apply hs (measurable_large _ _), hl,
    ← hlaw, Measure.map_apply hz (measurable_large _ _)]
  apply measure_mono
  rintro w ⟨p,hp⟩ hw
  exact hp.not_ge ((div_le_iff₀ hk').mp ((cell_le (Z w) (k/2) p).trans hw))


/-- Indexing only dimensions at least two keeps the realization assumptions
away from degenerate margins. The point x is centered in the unit body. -/
abbrev Start (k : ℕ) := {x : V k // 2 ≤ k ∧ x ∈ relativeBody k 1}

/-- Proposition vanish, with the supremum over all unit-margin starting tables. -/
theorem vanish_unit {K D : (k : ℕ) → HeatKernel k}
    {ν : (k : ℕ) → Start k → Measure (Driver k)}
    {N : (k : ℕ) → Start k → NormalMap k k}
    (h : ∀ (k : ℕ) (s : Start k), ReflectedRealization k (D k) (ν k s)
      (translate k ((k : ℝ) • s.val))
      (fun w => (N k s).Z ((k : ℝ) • s.val,w))
      (fun w => (N k s).L ((k : ℝ) • s.val,w)))
    (hK : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k))
    (hD : ∀ k, 2 ≤ k → NeumannSpec k k (D k))
    (hu : ∀ k, 2 ≤ k → NeumannUnique k 1) (hη : 0 < η) :
    Tendsto (fun k : ℕ => ⨆ x ∈ relativeBody k 1,
      affineHeatLaw (K k) 1 (1/(2*k)) x (large k η)) atTop (𝓝 0) := by
  have hp := vanish (P := fun k _ => D k) (A := N)
    (y := fun k s => (k : ℝ) • s.val) h hη
  apply tendsto_order.2
  constructor
  · intro b hb
    exact (hb.not_ge bot_le).elim
  intro b hb
  obtain ⟨e,he,heb⟩ := exists_between hb
  filter_upwards [hp e he,eventually_ge_atTop 2] with k hk hk2
  refine lt_of_le_of_lt (iSup_le fun x => iSup_le fun hx => ?_)
    heb
  · exact (failure_le (h k ⟨x,hk2,hx⟩) (hK k hk2) (hD k hk2) (hu k hk2)
      hk2 hx η).trans (hk ⟨x,hk2,hx⟩)

end BirkhoffMix.Vanish
