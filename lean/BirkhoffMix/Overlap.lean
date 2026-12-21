module
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BirkhoffMix.Overlap
open scoped NNReal

variable {U : ℝ≥0 → ℝ} {ρ a u t : ℝ≥0} {W : Finset ℝ≥0}

def inc (U : ℝ≥0 → ℝ) (v a : ℝ≥0) := U v - U (v-a)

/-- Only the spacing matters, so the grid may also be translated. -/
def Spaced (ρ : ℝ≥0) (W : Finset ℝ≥0) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x < y → x + ρ ≤ y

lemma spaced_of_grid (h : ∀ v ∈ W, ∃ n : ℕ, v = n*ρ) : Spaced ρ W := by
  intro x hx y hy hxy
  obtain ⟨i,rfl⟩ := h x hx
  obtain ⟨j,rfl⟩ := h y hy
  have hij : i < j := by
    by_contra! hji
    exact hxy.not_ge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hji) (show 0 ≤ ρ from zero_le))
  simpa [add_mul] using mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show i+1 ≤ j from hij) : ((i+1 : ℕ) : ℝ≥0) ≤ j) (show 0 ≤ ρ from zero_le)

/-- Disjoint increments of width ρ at a fixed offset d telescope, including
when some of the grid points are omitted. -/
lemma layer (hU : Monotone U) (hs : Spaced ρ W) (d : ℝ≥0) (hut : u ≤ t-d)
    (hl : ∀ v ∈ W, u + (d+ρ) ≤ v) (hr : ∀ v ∈ W, v ≤ t) :
    ∑ v ∈ W, (U (v-d) - U (v-(d+ρ))) ≤ U (t-d) - U u := by
  induction W using Finset.induction_on_max generalizing t with
  | empty => simpa using sub_nonneg.mpr (hU hut)
  | insert v s hv ih =>
    have hn : v ∉ s := fun h => (hv v h).false
    have hv' := Finset.mem_insert_self v s
    have hlow := hl v hv'
    have hu : u ≤ v-(d+ρ) :=
      (le_tsub_iff_right (le_add_self.trans hlow)).mpr hlow
    have hsub : s ⊆ insert v s := Finset.subset_insert _ _
    have hi := ih (t := v-ρ) (fun x hx y hy => hs x (hsub hx) y (hsub hy))
      (by rw [tsub_tsub, add_comm ρ]; exact hu) (fun x hx => hl x (hsub hx))
      (fun x hx => (le_tsub_iff_right (le_add_self.trans (hs x (hsub hx) v hv' (hv x hx)))).mpr
        (hs x (hsub hx) v hv' (hv x hx)))
    rw [Finset.sum_insert hn]
    have htop := hU (tsub_le_tsub_right (hr v hv') d)
    rw [tsub_tsub, add_comm ρ] at hi
    linarith

lemma sum_inc (hU : Monotone U) (hs : Spaced ρ W) (hut : u ≤ t) (m : ℕ)
    (hl : ∀ v ∈ W, u + m*ρ ≤ v) (hr : ∀ v ∈ W, v ≤ t) :
    ∑ v ∈ W, inc U v (m*ρ) ≤ (m : ℝ) * (U t - U u) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
  · rw [Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hU hut))
  induction m with
  | zero => simp [inc]
  | succ m ih =>
    simp only [Nat.cast_succ, add_mul, one_mul] at hl ⊢
    have hl' (v) (hv : v ∈ W) : u + m*ρ ≤ v :=
      (add_le_add_right le_self_add _).trans (hl v hv)
    have hwt := (hl' w hw).trans (hr w hw)
    have htop : u ≤ t-m*ρ := (le_tsub_iff_right (le_add_self.trans hwt)).mpr hwt
    have H := (layer hU hs (m*ρ) htop hl hr).trans
      (sub_le_sub (hU (show t-m*ρ ≤ t from tsub_le_self)) (le_refl (U u)))
    refine le_trans (le_of_eq ?_) (add_le_add (ih hl') H)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold inc
    ring

/-- Weighted overlap on an arbitrary subset of grid points in the interval.
The empty subset and the zero length are allowed. -/
theorem overlap (hU : Monotone U) (hs : Spaced ρ W) (hut : u ≤ t)
    (ha : ∃ m : ℕ, a = m*ρ) (hl : ∀ v ∈ W, u+a ≤ v) (hr : ∀ v ∈ W, v ≤ t) :
    (ρ : ℝ) * ∑ v ∈ W, inc U v a ≤ (a : ℝ) * (U t - U u) := by
  obtain ⟨m,rfl⟩ := ha
  refine (mul_le_mul_of_nonneg_left (sum_inc hU hs hut m hl hr) ρ.coe_nonneg).trans_eq ?_
  push_cast
  ring

/-- A grid described by its multiples, as in the endpoint set of Global. -/
theorem grid_overlap (hU : Monotone U) (hut : u ≤ t) (ha : ∃ m : ℕ, a = m*ρ)
    (hw : ∀ v ∈ W, u+a ≤ v ∧ v ≤ t ∧ ∃ n : ℕ, v = n*ρ) :
    (ρ : ℝ) * ∑ v ∈ W, inc U v a ≤ (a : ℝ) * (U t - U u) :=
  overlap hU (spaced_of_grid fun v hv => (hw v hv).2.2) hut ha
    (fun v hv => (hw v hv).1) (fun v hv => (hw v hv).2.1)

/-- Total grid weight of points with an increment above the threshold. -/
theorem bad_weight (hU : Monotone U) (hs : Spaced ρ W) (hut : u ≤ t)
    (ha : ∃ m : ℕ, a = m*ρ) (hl : ∀ v ∈ W, u+a ≤ v) (hr : ∀ v ∈ W, v ≤ t)
    {T : ℝ} (hT : 0 < T) :
    (ρ : ℝ) * (W.filter fun v => T < inc U v a).card ≤ (a : ℝ) * (U t - U u) / T := by
  let bad := W.filter fun v => T < inc U v a
  have sub : bad ⊆ W := Finset.filter_subset _ _
  have hb : Spaced ρ bad := fun x hx y hy => hs x (sub hx) y (sub hy)
  rw [le_div_iff₀ hT, mul_assoc]
  refine le_trans ?_ (overlap hU hb hut ha (fun v hv => hl v (sub hv)) (fun v hv => hr v (sub hv)))
  apply mul_le_mul_of_nonneg_left _ ρ.coe_nonneg
  have H : ∑ _v ∈ bad, T ≤ ∑ v ∈ bad, inc U v a :=
    Finset.sum_le_sum fun _ hv => (Finset.mem_filter.mp hv).2.le
  simpa [bad] using H

/-- Number of exceptional points when the grid spacing is positive. -/
theorem bad_card (hU : Monotone U) (hs : Spaced ρ W) (hut : u ≤ t)
    (ha : ∃ m : ℕ, a = m*ρ) (hl : ∀ v ∈ W, u+a ≤ v) (hr : ∀ v ∈ W, v ≤ t)
    (hρ : 0 < ρ) {T : ℝ} (hT : 0 < T) :
    ((W.filter fun v => T < inc U v a).card : ℝ) ≤
      (a : ℝ) * (U t - U u) / (T * ρ) := by
  rw [← div_div]
  exact (le_div_iff₀ (show 0 < (ρ : ℝ) from hρ)).mpr
    ((mul_comm _ _).trans_le (bad_weight hU hs hut ha hl hr hT))

end BirkhoffMix.Overlap
