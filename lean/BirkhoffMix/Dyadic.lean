module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BirkhoffMix.Dyadic
open Finset

variable {k J : ℕ} {K₀ K T : ℝ} {z : Fin k → ℝ}

/-- The list is fixed before the column increments are observed. -/
def threshold (K₀ : ℝ) (j : ℕ) : ℝ := 2 ^ j * K₀

/-- Equality at the cutoff counts as good, as in the row estimate. -/
def badFrac (z : Fin k → ℝ) (K : ℝ) : ℝ :=
  ((univ.filter fun l => K < z l).card : ℝ) / k

theorem badFrac_eq_one_sub (hk : 0 < k) (z : Fin k → ℝ) (K : ℝ) :
    badFrac z K = 1 - ((univ.filter fun l => z l ≤ K).card : ℝ) / k := by
  have h := card_filter_add_card_filter_not (s := univ) (fun l => K < z l)
  simp only [not_lt, card_univ, Fintype.card_fin] at h
  rw [badFrac, eq_sub_iff_add_eq, ← add_div]
  have hc : (((univ.filter fun l => K < z l).card : ℝ) +
      ((univ.filter fun l => z l ≤ K).card : ℝ)) = k := by exact_mod_cast h
  rw [hc, div_self (by positivity)]

theorem threshold_succ (K₀ : ℝ) (j : ℕ) :
    threshold K₀ (j + 1) = 2 * threshold K₀ j := by
  unfold threshold
  rw [pow_succ]
  ring

theorem le_threshold (hK : 0 ≤ K₀) (j : ℕ) : K₀ ≤ threshold K₀ j := by
  induction j with
  | zero => simp [threshold]
  | succ j ih => rw [threshold_succ]; linarith

/-- Keep the bound by the next threshold as an induction invariant. -/
theorem sum_below_le (hK : 0 ≤ K₀) {x : ℝ} (hx : 0 ≤ x) (J : ℕ) :
    (∑ j ∈ range J, if threshold K₀ j < x then threshold K₀ j else 0) ≤ 2 * x := by
  suffices (∑ j ∈ range J, if threshold K₀ j < x then threshold K₀ j else 0) ≤
      min (threshold K₀ J) (2 * x) from this.trans (min_le_right _ _)
  induction J with
  | zero => simp [threshold, hK, hx]
  | succ j ih =>
    obtain ⟨ha, hb⟩ := le_min_iff.mp ih
    rw [sum_range_succ, threshold_succ]
    split <;> apply le_min <;> linarith [le_threshold hK j]

theorem weighted_badFrac (z : Fin k → ℝ) (K : ℝ) :
    K * badFrac z K = (∑ l, if K < z l then K else 0) / k := by
  rw [badFrac, ← mul_div_assoc, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem weighted_badFrac_le (hz : ∀ l, 0 ≤ z l) (havg : (∑ l, z l) / k ≤ T) (K : ℝ) :
    K * badFrac z K ≤ T := by
  rw [weighted_badFrac]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg k)) havg
  intro l _
  split
  · exact le_of_lt (by assumption)
  · exact hz l

/-- Summing over the fixed list charges each column at most twice its increment. -/
theorem sum_weighted_badFrac_le (hK : 0 ≤ K₀) (hz : ∀ l, 0 ≤ z l)
    (havg : (∑ l, z l) / k ≤ T) (J : ℕ) :
    (∑ j ∈ range J, threshold K₀ j * badFrac z (threshold K₀ j)) ≤ 2 * T := by
  simp_rw [weighted_badFrac]
  rw [← sum_div, sum_comm]
  have h := sum_le_sum (s := univ) (fun l _ => sum_below_le hK (hz l) J)
  rw [← mul_sum] at h
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg k)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left havg (by norm_num)

/-- Lemma dyad. The weighted estimate itself only requires a nonnegative base. -/
theorem exists_threshold (hJ : 0 < J) (hK : 0 ≤ K₀) (hz : ∀ l, 0 ≤ z l)
    (havg : (∑ l, z l) / k ≤ T) :
    ∃ j < J, threshold K₀ j * badFrac z (threshold K₀ j) ≤ 2 * T / J := by
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hJ.ne')
    (fun j hj => h j (mem_range.mp hj))
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at hlt
  exact (sum_weighted_badFrac_le hK hz havg J).not_gt hlt

/-- With the base used in Chapter 15, the selected cutoff also discards less than
one tenth of the columns. The same index works in both inequalities. -/
theorem exists_threshold_for_row (hJ : 0 < J) (hK : 10 * T < K₀)
    (hz : ∀ l, 0 ≤ z l) (havg : (∑ l, z l) / k ≤ T) :
    ∃ j < J, 10 * T < threshold K₀ j ∧ badFrac z (threshold K₀ j) < 1 / 10 ∧
      threshold K₀ j * badFrac z (threshold K₀ j) ≤ 2 * T / J := by
  have hT : 0 ≤ T := (div_nonneg (sum_nonneg fun l _ => hz l) (Nat.cast_nonneg k)).trans havg
  have h0 : 0 ≤ K₀ := by linarith
  obtain ⟨j, hj, he⟩ := exists_threshold hJ h0 hz havg
  have hbig := hK.trans_le (le_threshold h0 j)
  refine ⟨j, hj, hbig, ?_, he⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ threshold K₀ j by linarith)
  linarith [weighted_badFrac_le hz havg (threshold K₀ j)]

end BirkhoffMix.Dyadic
