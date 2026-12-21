module
public import BirkhoffMix.ProductWalk
public import BirkhoffMix.GraphPI

/-! Integer interval estimates for Lemma 22.1, with counting measure. -/
@[expose] public section
noncomputable section
namespace BirkhoffMix
open Finset GraphPI

/-- Each internal edge is counted once, by its left endpoint. -/
def intervalEnergy (i : ℤ) (r : ℝ) (f : ℤ → ℝ) : ℝ :=
  ∑ j ∈ Ico (i - (⌊r⌋₊ : ℤ)) (i + (⌊r⌋₊ : ℤ)), (f (j+1) - f j)^2

def IntervalDoubling (i : ℤ) (r : ℝ) : Prop :=
  (heightBall i (2*r)).card ≤ 3 * (heightBall i r).card

def IntervalPI (i : ℤ) (r : ℝ) : Prop :=
  ∀ f : ℤ → ℝ, varSum (heightBall i r) f ≤ 3 * r^2 * intervalEnergy i r f

lemma interval_doubling (i : ℤ) {r : ℝ} (hr : 0 ≤ r) : IntervalDoubling i r := by
  unfold IntervalDoubling
  rw [heightBall_card, heightBall_card]
  have h : ⌊2*r⌋₊ < 2 * ⌊r⌋₊ + 2 := by
    have h' : (⌊2*r⌋₊ : ℝ) < 2 * (⌊r⌋₊ : ℝ) + 2 := by
      linarith [Nat.floor_le (show 0 ≤ 2*r by positivity), Nat.lt_floor_add_one r]
    exact_mod_cast h'
  omega

lemma heightBall_singleton (i : ℤ) {r : ℝ} (hr : r < 1) :
    heightBall i r = {i} := by
  simp [heightBall, Nat.floor_eq_zero.mpr hr]

lemma interval_edge_iff {i j : ℤ} {r : ℝ} :
    j ∈ Ico (i - (⌊r⌋₊ : ℤ)) (i + (⌊r⌋₊ : ℤ)) ↔
      j ∈ heightBall i r ∧ j+1 ∈ heightBall i r := by
  simp only [heightBall, mem_Ico, mem_Icc]
  omega

lemma interval_variance_zero (i : ℤ) {r : ℝ} (hr : r < 1) (f : ℤ → ℝ) :
    varSum (heightBall i r) f = 0 := by
  simp [heightBall_singleton i hr, varSum, avg]

private lemma path_bound {i a b : ℤ} {r : ℝ} (hr : 0 ≤ r)
    (ha : a ∈ heightBall i r) (hb : b ∈ heightBall i r) (hab : a ≤ b)
    (f : ℤ → ℝ) :
    (f a - f b)^2 ≤ 2*r * intervalEnergy i r f := by
  rw [heightBall, mem_Icc] at ha hb
  let m := (b-a).toNat
  let g (t : ℕ) := f (a + t)
  have hm : (m : ℤ) = b-a := Int.toNat_of_nonneg (by omega)
  have hlen : (m : ℝ) ≤ 2*r := by
    have h : m ≤ 2 * ⌊r⌋₊ := by omega
    exact (show (m : ℝ) ≤ 2 * (⌊r⌋₊ : ℝ) by exact_mod_cast h).trans
      (by linarith [Nat.floor_le hr])
  have hcs := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ))
    (fun t => g (t+1) - g t)
  have h₀ : g 0 = f a := by simp [g]
  have h₁ : g m = f b := by simp [g, hm]
  simp only [one_mul, one_pow, sum_range_sub g, h₀, h₁, sum_const,
    card_range, nsmul_eq_mul, mul_one] at hcs
  rw [sub_sq_comm]
  refine hcs.trans (mul_le_mul hlen ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  let s := (range m).image fun (t : ℕ) => a + (t : ℤ)
  have hs : s ⊆ Ico (i - (⌊r⌋₊ : ℤ)) (i + (⌊r⌋₊ : ℤ)) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
    rw [mem_range] at ht
    rw [mem_Ico]
    omega
  unfold intervalEnergy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  unfold s
  rw [sum_image (by intro x _ y _ h; exact_mod_cast add_left_cancel h)]
  simp [g, add_assoc]

theorem interval_pi (i : ℤ) {r : ℝ} (hr : 0 ≤ r) : IntervalPI i r := by
  intro f
  have he : 0 ≤ intervalEnergy i r f := by unfold intervalEnergy; exact sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : r < 1
  · rw [interval_variance_zero i h]
    positivity
  let J := heightBall i r
  have hc : 0 < (J.card : ℝ) := by unfold J; rw [heightBall_card]; positivity
  have hj : (J.card : ℝ) ≤ 3*r := by
    unfold J
    rw [heightBall_card]
    push_cast
    linarith [Nat.floor_le hr]
  have hp (a) (ha : a ∈ J) (b) (hb : b ∈ J) :
      (f a - f b)^2 ≤ 2*r * intervalEnergy i r f := by
    rcases le_total a b with hab | hab
    · exact path_bound hr ha hb hab f
    rw [sub_sq_comm]
    exact path_bound hr hb ha hab f
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (J.card : ℝ) by positivity)
  rw [← pair_sum]
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => hp a ha b hb).trans ?_
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (J.card : ℝ) * (3*r * (2*r * intervalEnergy i r f)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (by positivity)) hc.le
    _ = _ := by unfold J; ring

theorem interval_estimates (i : ℤ) (r : ℝ) (hr : 0 ≤ r) :
    IntervalDoubling i r ∧ IntervalPI i r :=
  ⟨interval_doubling i hr, interval_pi i hr⟩

end BirkhoffMix
