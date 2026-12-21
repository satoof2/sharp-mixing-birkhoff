module
public import BirkhoffMix.Delmotte.Contracts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace BirkhoffMix
open scoped Classical

variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ}

def poissonWeight (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-t) * (t ^ n / n.factorial)

theorem poissonWeight_sum (t : ℝ) : HasSum (poissonWeight t) 1 := by
  have he : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  unfold poissonWeight
  simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using
    he.mul_left (Real.exp (-t))

lemma poissonWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ poissonWeight t n := by
  unfold poissonWeight
  positivity

def DelmotteGraph.poisson (G : DelmotteGraph V) (t : ℝ) (x y : V) : ℝ :=
  ∑' n, poissonWeight t n * G.power n x y

namespace InfiniteGraphHyp

variable (h : InfiniteGraphHyp G D P α)

theorem poisson_nonneg (G : DelmotteGraph V) {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    0 ≤ G.poisson t x y :=
  tsum_nonneg fun n ↦ mul_nonneg (poissonWeight_nonneg ht n) (power_nonneg G n x y)

theorem poisson_zero (G : DelmotteGraph V) (x y : V) :
    G.poisson 0 x y = if x = y then 1 else 0 := by
  unfold DelmotteGraph.poisson
  rw [tsum_eq_single 0]
  · simp [poissonWeight, DelmotteGraph.power]
  · intro n hn
    simp [poissonWeight, zero_pow hn]

include h

theorem power_hasSum (n : ℕ) (x : V) : HasSum (G.power n x) 1 := by
  rw [← h.sum_power n x (Finset.Subset.refl (G.ball x n))]
  apply hasSum_sum_of_ne_finset_zero
  intro y hy
  apply G.power_eq_zero_of_lt_distance
  rw [G.mem_ball] at hy
  exact_mod_cast lt_of_not_ge hy

theorem poisson_hasSum {t : ℝ} (ht : 0 ≤ t) (x : V) :
    HasSum (G.poisson t x) 1 := by
  let f : ℕ → V → ℝ := fun n y ↦ poissonWeight t n * G.power n x y
  have hr (n : ℕ) : HasSum (f n) (poissonWeight t n) := by
    simpa only [mul_one] using (h.power_hasSum n x).mul_left (poissonWeight t n)
  have hs : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p ↦ mul_nonneg
      (poissonWeight_nonneg ht p.1) (power_nonneg G p.1 x p.2))).mpr
      ⟨fun n ↦ (hr n).summable, ?_⟩
    exact (poissonWeight_sum t).summable.congr fun n ↦ (hr n).tsum_eq.symm
  have he : (∑' y, ∑' n, f n y) = 1 := by
    rw [hs.tsum_comm]
    simp_rw [fun n ↦ (hr n).tsum_eq]
    exact (poissonWeight_sum t).tsum_eq
  rw [← he]
  exact hs.prod_symm.prod.hasSum

open Filter Topology

omit h in
theorem ball_exhaustion (G : DelmotteGraph V) (x : V) :
    Tendsto (fun n : ℕ ↦ G.ball x n) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  filter_upwards [eventually_ge_atTop (S.sup (G.distance x))] with n hn
  intro y hy
  rw [G.mem_ball]
  exact_mod_cast (Finset.le_sup (f := G.distance x) hy).trans hn

theorem poisson_ball_limit {t : ℝ} (ht : 0 ≤ t) (x : V) :
    Tendsto (fun n : ℕ ↦ ∑ y ∈ G.ball x n, G.poisson t x y) atTop (𝓝 1) :=
  (h.poisson_hasSum ht x).comp (ball_exhaustion G x)

theorem poisson_balance (t : ℝ) (x y : V) :
    G.mass x * G.poisson t x y = G.mass y * G.poisson t y x := by
  unfold DelmotteGraph.poisson
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [mul_left_comm, h.detailed_balance n x y, mul_left_comm]

private theorem series_summable (t : ℝ) (x y : V) :
    Summable fun n : ℕ ↦ t ^ n / (n.factorial : ℝ) * G.power n x y := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ n.factorial), abs_of_nonneg (power_nonneg G n x y)]
  exact mul_le_of_le_one_right (by positivity) (h.power_le_one n x y)

private theorem series_deriv (t : ℝ) (x y : V) :
    HasDerivAt (fun b : ℝ ↦ ∑' n : ℕ, b ^ n / (n.factorial : ℝ) * G.power n x y)
      (∑' n : ℕ, t ^ n / (n.factorial : ℝ) * G.power (n+1) x y) t := by
  let R := |t| + 1
  have ht : t ∈ Set.Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  let f (n : ℕ) (b : ℝ) := b ^ (n+1) / ((n+1).factorial : ℝ) * G.power (n+1) x y
  let df (n : ℕ) (b : ℝ) := b ^ n / (n.factorial : ℝ) * G.power (n+1) x y
  have hd (n : ℕ) (b : ℝ) : HasDerivAt (f n) (df n b) b := by
    unfold f df
    convert (((hasDerivAt_pow (n+1) b).div_const
      (((n+1).factorial : ℝ))).mul_const (G.power (n+1) x y)) using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
  have hb (n : ℕ) (b : ℝ) (hbr : b ∈ Set.Ioo (-R) R) :
      ‖df n b‖ ≤ R ^ n / (n.factorial : ℝ) := by
    unfold df
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ n.factorial), abs_of_nonneg (power_nonneg G _ x y)]
    exact (mul_le_of_le_one_right (by positivity) (h.power_le_one _ x y)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hbr).le n)
        (by positivity))
  have hs : Summable fun n ↦ f n t := (summable_nat_add_iff 1).mpr (h.series_summable t x y)
  have hd' := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := df)
    (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (fun n b _ ↦ hd n b) hb ht hs ht
  have he (b : ℝ) : (∑' n : ℕ, b ^ n / (n.factorial : ℝ) * G.power n x y) =
      G.power 0 x y + ∑' n, f n b := by
    rw [(h.series_summable b x y).tsum_eq_zero_add]
    simp [f]
  simp_rw [he]
  exact hd'.const_add _

theorem poisson_deriv (t : ℝ) (x y : V) :
    HasDerivAt (fun b ↦ G.poisson b x y)
      ((∑ z ∈ G.neighbors x, G.transition x z * G.poisson t z y) - G.poisson t x y) t := by
  have he (b : ℝ) (z : V) : G.poisson b z y =
      Real.exp (-b) * ∑' n : ℕ, b ^ n / (n.factorial : ℝ) * G.power n z y := by
    simp only [DelmotteGraph.poisson, poissonWeight, mul_assoc, tsum_mul_left]
  have hs : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ) * G.power (n+1) x y)
      (∑ z ∈ G.neighbors x, G.transition x z *
        ∑' n : ℕ, t ^ n / (n.factorial : ℝ) * G.power n z y) := by
    simp only [DelmotteGraph.power, Finset.mul_sum]
    apply hasSum_sum
    intro z _
    simpa only [mul_left_comm (G.transition x z)] using
      (h.series_summable t z y).hasSum.mul_left (G.transition x z)
  simp_rw [he]
  have hd := ((hasDerivAt_id' t).neg.exp).mul (h.series_deriv t x y)
  rw [hs.tsum_eq] at hd
  convert hd using 1
  simp only [Pi.neg_apply, Finset.mul_sum, mul_left_comm (Real.exp (-t)) (G.transition _ _)]
  ring

theorem poisson_local (x y : V) (r s e : ℝ) (hs : 0 ≤ s) :
    G.ContinuousLocalSolution x r s e (fun t z ↦ G.poisson t z y) := by
  refine ⟨fun t ht z _ ↦ poisson_nonneg G (hs.trans ht.1) z y, ?_⟩
  intro t _ z _
  have he : (∑ w ∈ G.neighbors z, G.weight z w * (G.poisson t w y - G.poisson t z y)) /
      G.mass z = (∑ w ∈ G.neighbors z, G.transition z w * G.poisson t w y) -
        G.poisson t z y := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div,
      DelmotteGraph.transition, div_mul_eq_mul_div]
    rw [show (∑ w ∈ G.neighbors z, G.weight z w) = G.mass z from rfl,
      mul_div_cancel_left₀ _ (G.mass_pos (h.loops z).1).ne']
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [he]
  exact (h.poisson_deriv t z y).hasDerivWithinAt

omit h in
theorem weight_add (s t : ℝ) (n : ℕ) :
    poissonWeight (s+t) n = ∑ p ∈ Finset.antidiagonal n,
      poissonWeight s p.1 * poissonWeight t p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ poissonWeight s k * poissonWeight t l)]
  unfold poissonWeight
  rw [add_pow, Finset.sum_div, Finset.mul_sum, neg_add, Real.exp_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk'
  rw [← he]
  field_simp

omit h in
private theorem regroup {f : ℕ × ℕ → ℝ} (hs : Summable f) :
    ∑' p, f p = ∑' n, ∑ p ∈ Finset.antidiagonal n, f p := by
  conv_rhs => enter [1, _]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f]
  exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hs).tsum_sigma

theorem poisson_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : V) :
    G.poisson (s+t) x y = ∑' z, G.poisson s x z * G.poisson t z y := by
  let w (p : ℕ × ℕ) := poissonWeight s p.1 * poissonWeight t p.2
  let f (p : ℕ × ℕ) (z : V) := w p * (G.power p.1 x z * G.power p.2 z y)
  have hw (p : ℕ × ℕ) : 0 ≤ w p :=
    mul_nonneg (poissonWeight_nonneg hs _) (poissonWeight_nonneg ht _)
  have hws : Summable w := by
    refine (summable_prod_of_nonneg hw).mpr ⟨fun n ↦
      (poissonWeight_sum t).summable.mul_left (poissonWeight s n), ?_⟩
    exact (poissonWeight_sum s).summable.congr fun n ↦ by
      simp [w, tsum_mul_left, (poissonWeight_sum t).tsum_eq]
  have hr (p : ℕ × ℕ) : HasSum (f p) (w p * G.power (p.1+p.2) x y) := by
    apply HasSum.mul_left
    rw [power_add p.1 p.2 x y (Finset.Subset.refl (G.ball x p.1))]
    apply hasSum_sum_of_ne_finset_zero
    intro z hz
    rw [G.mem_ball] at hz
    rw [G.power_eq_zero_of_lt_distance (by exact_mod_cast lt_of_not_ge hz :
      p.1 < G.distance x z), zero_mul]
  have hc : Summable (fun p : ℕ × ℕ ↦ w p * G.power (p.1+p.2) x y) :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (hw p) (power_nonneg G _ _ _))
      (fun p ↦ mul_le_of_le_one_right (hw p) (h.power_le_one _ _ _)) hws
  have hf : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hw p.1)
      (mul_nonneg (power_nonneg G _ _ _) (power_nonneg G _ _ _)))).mpr
      ⟨fun p ↦ (hr p).summable, hc.congr fun p ↦ (hr p).tsum_eq.symm⟩
  trans ∑' z, ∑' p, f p z
  · rw [hf.tsum_comm]
    simp_rw [fun p ↦ (hr p).tsum_eq]
    rw [regroup hc]
    refine tsum_congr fun n ↦ ?_
    rw [weight_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]
  · refine tsum_congr fun z ↦ ?_
    have hz : Summable (fun p ↦ f p z) := hf.prod_symm.prod_factor z
    rw [hz.tsum_prod]
    have he (i j : ℕ) : f (i,j) z =
        (poissonWeight s i * G.power i x z) * (poissonWeight t j * G.power j z y) :=
      mul_mul_mul_comm _ _ _ _
    simp only [he, DelmotteGraph.poisson, tsum_mul_left, tsum_mul_right]

end InfiniteGraphHyp
end BirkhoffMix
