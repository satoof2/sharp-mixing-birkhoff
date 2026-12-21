module
public import BirkhoffMix.Delmotte.PoissonKernel
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Holding probabilities and Poisson coefficients

The coefficients below act on the substochastic residual kernel `p - β I`.
In particular the Poisson coefficient is not itself a probability distribution.
-/

@[expose] public section
noncomputable section
namespace BirkhoffMix
open scoped BigOperators Classical

def lazyBinomial (β : ℝ) (n k : ℕ) : ℝ := (n.choose k : ℝ) * β ^ (n - k)

def lazyPoisson (β : ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (β * t) * poissonWeight t k

def lazyRatio (β : ℝ) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * β ^ (n - k) * Real.exp ((1 - β) * n) /
    ((n - k).factorial * (n : ℝ) ^ k)

lemma lazyBinomial_nonneg {β : ℝ} (hβ : 0 ≤ β) (n k : ℕ) :
    0 ≤ lazyBinomial β n k := by unfold lazyBinomial; positivity

lemma lazyPoisson_nonneg (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ lazyPoisson β t k :=
  mul_nonneg (Real.exp_pos _).le (poissonWeight_nonneg ht k)

lemma lazyBinomial_eq_zero {n k : ℕ} (hk : n < k) (β : ℝ) :
    lazyBinomial β n k = 0 := by simp [lazyBinomial, Nat.choose_eq_zero_of_lt hk]

lemma lazyPoisson_eq (β t : ℝ) (k : ℕ) :
    lazyPoisson β t k = Real.exp (-(1 - β) * t) * (t ^ k / k.factorial) := by
  unfold lazyPoisson poissonWeight
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma lazyRatio_pos {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < lazyRatio β n k := by unfold lazyRatio; positivity

lemma lazyBinomial_eq_ratio {β : ℝ} {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    lazyBinomial β n k = lazyRatio β n k * lazyPoisson β n k := by
  have hf : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
  have hm' : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  rw [lazyPoisson_eq]
  unfold lazyBinomial lazyRatio
  have he : Real.exp ((1 - β) * n) * Real.exp (-(1 - β) * n) = 1 := by
    rw [← Real.exp_add]
    rw [show (1-β)*(n : ℝ) + -(1-β)*n = 0 by ring, Real.exp_zero]
  field_simp
  calc
    _ = β ^ (n-k) * (n.factorial : ℝ) := by rw [← hf]; ring
    _ = _ := by
      rw [show -((1-β) * (n : ℝ)) = -(1-β) * n by ring]
      linear_combination -(β ^ (n-k) * (n.factorial : ℝ)) * he

lemma lazyRatio_succ {β : ℝ} (hβ : 0 < β) {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    lazyRatio β n (k + 1) = lazyRatio β n k * ((n - k : ℕ) / (β * n)) := by
  have hm : n - k = (n - (k + 1)) + 1 := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold lazyRatio
  rw [hm, Nat.factorial_succ, pow_succ β, pow_succ (n : ℝ), Nat.cast_mul]
  have hm' : ((n - (k + 1)).factorial : ℝ) ≠ 0 := by positivity
  have hs : ((n - (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Elementary global logarithmic Stirling bounds, with rational error constants. -/
private lemma log_factorial_bounds {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * Real.log n - n + Real.log n / 2 + (1 - 12⁻¹ : ℝ) ≤
        Real.log n.factorial ∧
    Real.log n.factorial ≤ (n : ℝ) * Real.log n - n + Real.log n / 2 + 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hl := Stirling.log_stirlingSeq_bounded_by_constant j
  have hu := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add,
    Stirling.stirlingSeq_one] at hu
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hu
  have he := Stirling.log_stirlingSeq_formula (j + 1)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp] at he
  constructor <;> linarith

lemma log_lazyRatio {β : ℝ} (hβ : 0 < β) {n k : ℕ} (hn : 0 < n) :
    Real.log (lazyRatio β n k) = Real.log n.factorial - Real.log (n-k).factorial +
      (n-k : ℕ) * Real.log β + (1-β) * n - k * Real.log n := by
  unfold lazyRatio
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_exp]
  ring

/-- On the increasing side of the mode, Stirling and `log u ≤ u-1` suffice. -/
private lemma log_lazyRatio_le_left {β : ℝ} (hβ : 0 < β) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) (hm : β * n ≤ (n-k : ℕ)) :
    Real.log (lazyRatio β n k) ≤ 1 - Real.log β / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < (n-k : ℕ) := lt_of_lt_of_le (mul_pos hβ hn') hm
  have hmnat : 0 < n-k := by exact_mod_cast hm'
  have hsub : ((n-k : ℕ) : ℝ) = n-k := Nat.cast_sub hk
  have hl := (log_factorial_bounds hmnat).1
  have hu := (log_factorial_bounds hn).2
  have hlog := Real.log_le_log (mul_pos hβ hn') hm
  rw [Real.log_mul hβ.ne' hn'.ne'] at hlog
  have hent := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hβ hn') hm')) hm'.le
  rw [Real.log_div (mul_pos hβ hn').ne' hm'.ne', Real.log_mul hβ.ne' hn'.ne'] at hent
  have hc : ((n-k : ℕ) : ℝ) * (β * n / (n-k : ℕ) - 1) = β*n - (n-k : ℕ) := by
    field_simp
  rw [hc] at hent
  rw [log_lazyRatio hβ hn]
  simp only [hsub] at *
  nlinarith

/-- Uniform upper comparison of the coefficients, including both endpoints. -/
theorem lazyRatio_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    lazyRatio β n k ≤ Real.exp (1 - 2 * Real.log β) := by
  have hlog : Real.log β ≤ 0 := Real.log_nonpos hβ.le hβ1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero =>
    have hl := log_lazyRatio_le_left hβ hn (Nat.zero_le n)
      (by simpa using mul_le_of_le_one_left hn'.le hβ1)
    exact (Real.log_le_iff_le_exp (lazyRatio_pos hβ hn 0)).mp (by linarith)
  | succ k ih =>
    have hk' : k < n := by omega
    by_cases hm : β * n ≤ (n-k : ℕ)
    · have hl := log_lazyRatio_le_left hβ hn hk'.le hm
      have hc : lazyRatio β n k ≤ Real.exp (1 - Real.log β / 2) :=
        (Real.log_le_iff_le_exp (lazyRatio_pos hβ hn k)).mp hl
      rw [lazyRatio_succ hβ hn hk']
      have hfrac : ((n-k : ℕ) : ℝ) / (β*n) ≤ 1 / β := by
        apply (div_le_div_iff₀ (mul_pos hβ hn') hβ).mpr
        have : ((n-k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
        nlinarith
      calc
        _ ≤ Real.exp (1 - Real.log β / 2) * (1 / β) :=
          mul_le_mul hc hfrac (by positivity) (Real.exp_pos _).le
        _ = Real.exp (1 - Real.log β / 2 - Real.log β) := by
          rw [Real.exp_sub (1 - Real.log β / 2) (Real.log β), Real.exp_log hβ]
          ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · rw [lazyRatio_succ hβ hn hk']
      exact (mul_le_of_le_one_right (lazyRatio_pos hβ hn k).le
        ((div_le_one (mul_pos hβ hn')).mpr (le_of_lt (lt_of_not_ge hm)))).trans
        (ih hk'.le)

/-- A lower estimate retaining the squared displacement from the mode. -/
theorem log_lazyRatio_lower {β : ℝ} (hβ : 0 < β) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    -1 - ((n-k : ℕ) - β*n)^2 / (β*n) ≤ Real.log (lazyRatio β n k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := (log_factorial_bounds hn).1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsub : ((n-k : ℕ) : ℝ) = n-k := Nat.cast_sub hk
  by_cases hm : n-k = 0
  · have he : k = n := by omega
    subst k
    rw [log_lazyRatio hβ hn]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Real.log_one,
      Nat.cast_zero, zero_mul, sub_zero, add_zero, zero_sub, neg_sq]
    have hc : (β * n)^2 / (β*n) = β*n := by field_simp
    rw [hc]
    nlinarith
  · have hmnat : 0 < n-k := Nat.pos_of_ne_zero hm
    have hm' : (0 : ℝ) < (n-k : ℕ) := by exact_mod_cast hmnat
    have hu := (log_factorial_bounds hmnat).2
    have hlog := Real.log_le_log hm' (show ((n-k : ℕ) : ℝ) ≤ n by
      exact_mod_cast Nat.sub_le n k)
    have hent := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos (mul_pos hβ hn') hm')) hm'.le
    rw [Real.log_div (mul_pos hβ hn').ne' hm'.ne', Real.log_mul hβ.ne' hn'.ne'] at hent
    have hc : ((n-k : ℕ) : ℝ) * (1 - (β*n / (n-k : ℕ))⁻¹) =
        β*n - (n-k : ℕ) - ((n-k : ℕ) - β*n)^2 / (β*n) := by
      field_simp
      ring
    rw [hc] at hent
    rw [log_lazyRatio hβ hn]
    simp only [hsub] at *
    nlinarith

/-- The reverse comparison is restricted to a central window and finite support. -/
theorem lazyRatio_lower_window {β a : ℝ} (hβ : 0 < β) (_ha : 0 ≤ a)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hwindow : |(k : ℝ) - (1-β)*n| ≤ a * Real.sqrt n) :
    Real.exp (-1 - a^2 / β) ≤ lazyRatio β n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : ((n-k : ℕ) : ℝ) = n-k := Nat.cast_sub hk
  have hs := pow_le_pow_left₀ (abs_nonneg ((k : ℝ) - (1-β)*n)) hwindow 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hn'.le] at hs
  have hq : ((n-k : ℕ) - β*n)^2 / (β*n) ≤ a^2 / β := by
    apply (div_le_div_iff₀ (mul_pos hβ hn') hβ).mpr
    rw [hsub]
    nlinarith [mul_le_mul_of_nonneg_right hs hβ.le]
  exact (Real.le_log_iff_exp_le (lazyRatio_pos hβ hn k)).mp
    (le_trans (by linarith) (log_lazyRatio_lower hβ hn hk))

theorem lazyBinomial_le_poisson {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (n k : ℕ) :
    lazyBinomial β n k ≤ Real.exp (1 - 2 * Real.log β) * lazyPoisson β n k := by
  by_cases hk : k ≤ n
  · by_cases hn : n = 0
    · subst n
      have : k = 0 := by omega
      subst k
      simp only [lazyBinomial, lazyPoisson, poissonWeight, Nat.choose_zero_right,
        Nat.cast_one, Nat.sub_self, pow_zero, Nat.cast_zero, mul_zero,
        Real.exp_zero, neg_zero, Nat.factorial_zero, div_one, mul_one]
      apply Real.one_le_exp_iff.mpr
      have := Real.log_nonpos hβ.le hβ1
      linarith
    · rw [lazyBinomial_eq_ratio (Nat.pos_of_ne_zero hn) hk]
      exact mul_le_mul_of_nonneg_right (lazyRatio_le hβ hβ1 (Nat.pos_of_ne_zero hn) hk)
        (lazyPoisson_nonneg β (t := (n : ℝ)) (by positivity) k)
  · rw [lazyBinomial_eq_zero (lt_of_not_ge hk)]
    exact mul_nonneg (Real.exp_pos _).le (lazyPoisson_nonneg β (by positivity) k)

theorem lazyPoisson_le_binomial_window {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hwindow : |(k : ℝ) - (1-β)*n| ≤ a * Real.sqrt n) :
    lazyPoisson β n k ≤ Real.exp (1 + a^2 / β) * lazyBinomial β n k := by
  have hh := mul_le_mul_of_nonneg_right (lazyRatio_lower_window hβ ha hn hk hwindow)
    (lazyPoisson_nonneg β (t := (n : ℝ)) (by positivity) k)
  rw [← lazyBinomial_eq_ratio hn hk] at hh
  have he : Real.exp (1 + a^2 / β) * Real.exp (-1 - a^2 / β) = 1 := by
    rw [← Real.exp_add]
    rw [show (1 + a^2/β) + (-1-a^2/β) = 0 by ring, Real.exp_zero]
  have hh' := mul_le_mul_of_nonneg_left hh (Real.exp_pos (1 + a^2 / β)).le
  simpa only [← mul_assoc, he, one_mul] using hh'

namespace DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

def residualTransition (β : ℝ) (x y : V) : ℝ :=
  G.transition x y - if x = y then β else 0

lemma residualTransition_nonneg {β : ℝ} (hhold : ∀ x, β ≤ G.transition x x)
    (x y : V) : 0 ≤ G.residualTransition β x y := by
  by_cases hxy : x = y
  · subst y
    simpa [residualTransition] using sub_nonneg.mpr (hhold x)
  · simp only [residualTransition, ite_eq_right hxy, sub_zero]
    exact div_nonneg (G.weight_nonneg x y) (G.mass_nonneg x)

lemma sum_residualTransition (β : ℝ) {x : V} (hloop : 0 < G.weight x x) :
    (∑ y ∈ G.neighbors x, G.residualTransition β x y) = 1 - β := by
  simp only [residualTransition, Finset.sum_sub_distrib]
  rw [G.sum_transition x hloop]
  simp [G.mem_neighbors.mpr hloop]

/-- The transition operator on arbitrary real functions; every row is finite. -/
def transitionOperator : Module.End ℝ (V → ℝ) where
  toFun f x := ∑ z ∈ G.neighbors x, G.transition x z * f z
  map_add' f g := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext x; simp [Finset.mul_sum, mul_left_comm]

/-- Removing a constant holding probability does not enlarge the row support. -/
def residualOperator (β : ℝ) : Module.End ℝ (V → ℝ) :=
  G.transitionOperator - β • 1

def residualPower (β : ℝ) (n : ℕ) (x y : V) : ℝ :=
  ((G.residualOperator β)^n) (fun z ↦ if z = y then 1 else 0) x

lemma transitionOperator_apply (f : V → ℝ) (x : V) :
    G.transitionOperator f x = ∑ z ∈ G.neighbors x, G.transition x z * f z := rfl

lemma residualOperator_apply (β : ℝ) (f : V → ℝ) (x : V) :
    G.residualOperator β f x = G.transitionOperator f x - β * f x := rfl

lemma residualOperator_eq_sum (β : ℝ) (f : V → ℝ) {x : V}
    (hloop : 0 < G.weight x x) :
    G.residualOperator β f x = ∑ y ∈ G.neighbors x, G.residualTransition β x y * f y := by
  simp [residualOperator_apply, transitionOperator_apply, residualTransition,
    sub_mul, Finset.sum_sub_distrib, G.mem_neighbors.mpr hloop, ite_mul]

lemma transitionOperator_mono {f g : V → ℝ} (hfg : ∀ x, f x ≤ g x) (x : V) :
    G.transitionOperator f x ≤ G.transitionOperator g x :=
  Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hfg z)
    (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x))

lemma transitionOperator_pow (n : ℕ) (x y : V) :
    (G.transitionOperator^n) (fun z ↦ if z = y then 1 else 0) x = G.power n x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, transitionOperator_apply, power]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [ih]

lemma residualPower_zero (β : ℝ) (x y : V) :
    G.residualPower β 0 x y = if x = y then 1 else 0 := rfl

lemma residualPower_succ (β : ℝ) (n : ℕ) (x y : V) :
    G.residualPower β (n+1) x y =
      (∑ z ∈ G.neighbors x, G.transition x z * G.residualPower β n z y) -
        β * G.residualPower β n x y := by
  simp only [residualPower, pow_succ', mul_apply_eq_comp, residualOperator_apply,
    transitionOperator_apply]

lemma residualOperator_nonneg {β : ℝ} (hloop : ∀ x, 0 < G.weight x x)
    (hhold : ∀ x, β ≤ G.transition x x) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ G.residualOperator β f x := by
  rw [residualOperator_apply, sub_nonneg, transitionOperator_apply]
  exact (mul_le_mul_of_nonneg_right (hhold x) (hf x)).trans
    (Finset.single_le_sum (fun z _ ↦ mul_nonneg
      (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x)) (hf z))
      (G.mem_neighbors.mpr (hloop x)))

lemma residualPower_nonneg {β : ℝ} (hloop : ∀ x, 0 < G.weight x x)
    (hhold : ∀ x, β ≤ G.transition x x) (n : ℕ) (x y : V) :
    0 ≤ G.residualPower β n x y := by
  induction n generalizing x with
  | zero => simp only [residualPower_zero]; split <;> norm_num
  | succ n ih =>
    change 0 ≤ (G.residualOperator β ^ (n+1)) _ x
    rw [pow_succ', mul_apply_eq_comp]
    exact G.residualOperator_nonneg hloop hhold ih x

lemma residualPower_le_power {β : ℝ} (hβ : 0 ≤ β) (hloop : ∀ x, 0 < G.weight x x)
    (hhold : ∀ x, β ≤ G.transition x x) (n : ℕ) (x y : V) :
    G.residualPower β n x y ≤ G.power n x y := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [residualPower_succ, power]
    exact (sub_le_self _ (mul_nonneg hβ (G.residualPower_nonneg hloop hhold n x y))).trans
      (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z)
        (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x)))

lemma residualPower_succ_eq_sum (β : ℝ) (hloop : ∀ x, 0 < G.weight x x)
    (n : ℕ) (x y : V) :
    G.residualPower β (n+1) x y = ∑ z ∈ G.neighbors x,
      G.residualTransition β x z * G.residualPower β n z y := by
  unfold residualPower
  rw [pow_succ', mul_apply_eq_comp, G.residualOperator_eq_sum β _ (hloop x)]

/-- The lost row mass is retained in the bound needed for Poisson tail estimates. -/
theorem residualPower_le_one_sub_pow {β : ℝ} (hloop : ∀ x, 0 < G.weight x x)
    (hhold : ∀ x, β ≤ G.transition x x) (n : ℕ) (x y : V) :
    G.residualPower β n x y ≤ (1-β)^n := by
  induction n generalizing x with
  | zero => simp only [residualPower_zero, pow_zero]; split <;> norm_num
  | succ n ih =>
    rw [G.residualPower_succ_eq_sum β hloop]
    calc
      _ ≤ ∑ z ∈ G.neighbors x, G.residualTransition β x z * (1-β)^n :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z)
          (G.residualTransition_nonneg hhold x z)
      _ = (1-β)^(n+1) := by
        rw [← Finset.sum_mul, G.sum_residualTransition β (hloop x), pow_succ']

/-- The binomial expansion uses the same residual powers as Poissonization. -/
theorem power_eq_residual_sum (β : ℝ) (n : ℕ) (x y : V) :
    G.power n x y = ∑ k ∈ Finset.range (n+1),
      lazyBinomial β n k * G.residualPower β k x y := by
  have hc : Commute (G.residualOperator β) (β • (1 : Module.End ℝ (V → ℝ))) :=
    (Commute.one_right _).smul_right β
  have he : G.residualOperator β + β • 1 = G.transitionOperator := sub_add_cancel _ _
  have hb := congrArg (fun T : Module.End ℝ (V → ℝ) ↦
    T (fun z ↦ if z = y then 1 else 0) x) (hc.add_pow n)
  rw [he, G.transitionOperator_pow] at hb
  rw [hb]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  simp [smul_pow, mul_apply_eq_comp, residualPower, lazyBinomial, mul_comm]
  rw [show (fun z : V ↦ if z = y then (1 : ℝ) else 0) * (n.choose k : V → ℝ) =
      (n.choose k : ℝ) • (fun z : V ↦ if z = y then (1 : ℝ) else 0) by
        ext z; simp [mul_comm]]
  simp [mul_assoc]

end DelmotteGraph

private lemma poisson_binomial_product (β t : ℝ) {n k : ℕ} (hk : k ≤ n) :
    poissonWeight t n * lazyBinomial β n k =
      Real.exp (-t) * (t ^ k / k.factorial) *
        ((β*t) ^ (n-k) / (n-k).factorial) := by
  have hf : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hp : t^n = t^k * t^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  unfold poissonWeight lazyBinomial
  rw [hp, mul_pow]
  field_simp
  rw [← hf]
  ring

namespace InfiniteGraphHyp
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
include h

private theorem residual_series_summable {β t : ℝ} (hβ : 0 ≤ β)
    (hhold : ∀ x, β ≤ G.transition x x) (ht : 0 ≤ t) (x y : V) :
    Summable fun k : ℕ ↦ t^k / (k.factorial : ℝ) * G.residualPower β k x y := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
    (G.residualPower_nonneg (fun x ↦ (h.loops x).1) hhold k x y))
    (fun k ↦ ?_) (Real.summable_pow_div_factorial t)
  exact mul_le_of_le_one_right (by positivity)
    ((G.residualPower_le_power hβ (fun x ↦ (h.loops x).1) hhold k x y).trans
      (h.power_le_one k x y))

theorem residual_poisson_summable {β t : ℝ} (hβ : 0 ≤ β)
    (hhold : ∀ x, β ≤ G.transition x x) (ht : 0 ≤ t) (x y : V) :
    Summable fun k ↦ lazyPoisson β t k * G.residualPower β k x y := by
  simpa only [lazyPoisson_eq, mul_assoc] using
    (h.residual_series_summable hβ hhold ht x y).mul_left (Real.exp (-(1-β)*t))

/-- Poisson resummation of the binomial identity, with absolute convergence. -/
theorem poisson_eq_residual_sum {β t : ℝ} (hβ : 0 ≤ β)
    (hhold : ∀ x, β ≤ G.transition x x) (ht : 0 ≤ t) (x y : V) :
    G.poisson t x y = ∑' k, lazyPoisson β t k * G.residualPower β k x y := by
  let f : ℕ → ℝ := fun k ↦ t^k / k.factorial * G.residualPower β k x y
  let g : ℕ → ℝ := fun k ↦ (β*t)^k / k.factorial
  have hf : Summable f := h.residual_series_summable hβ hhold ht x y
  have hg : HasSum g (Real.exp (β*t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (β*t)
  have hc := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf.norm hg.summable.norm
  have he : G.poisson t x y = Real.exp (-t) *
      ∑' n, ∑ k ∈ Finset.range (n+1), f k * g (n-k) := by
    rw [DelmotteGraph.poisson, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [G.power_eq_residual_sum β, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    dsimp [f, g]
    rw [← mul_assoc, poisson_binomial_product β t hk']
    ring
  rw [he, ← hc, hg.tsum_eq]
  have hexp : Real.exp (-t) * Real.exp (β*t) = Real.exp (-(1-β)*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, mul_right_comm, hexp, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [lazyPoisson_eq]
  dsimp [f]
  ring

/-- Discrete-to-continuous comparison from a positive holding probability alone. -/
theorem power_le_poisson_of_hold {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hhold : ∀ x, β ≤ G.transition x x) (n : ℕ) (x y : V) :
    G.power n x y ≤ Real.exp (1 - 2 * Real.log β) * G.poisson n x y := by
  rw [G.power_eq_residual_sum β, h.poisson_eq_residual_sum hβ.le hhold (by positivity)]
  let C := Real.exp (1 - 2 * Real.log β)
  have hs := h.residual_poisson_summable hβ.le hhold (t := (n : ℝ)) (by positivity) x y
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), C *
        (lazyPoisson β n k * G.residualPower β k x y) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (lazyBinomial_le_poisson hβ hβ1 n k)
        (G.residualPower_nonneg (fun x ↦ (h.loops x).1) hhold k x y)
    _ ≤ ∑' k, C * (lazyPoisson β n k * G.residualPower β k x y) :=
      (hs.mul_left C).sum_le_tsum _ (fun k _ ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (lazyPoisson_nonneg β (by positivity) k)
          (G.residualPower_nonneg (fun x ↦ (h.loops x).1) hhold k x y)))
    _ = _ := tsum_mul_left

/-- The ticket's choice `β = α/2` leaves positive holding in the residual kernel. -/
theorem power_le_poisson (hα : 0 < α) (n : ℕ) (x y : V) :
    G.power n x y ≤ Real.exp (1 - 2 * Real.log (α/2)) * G.poisson n x y := by
  apply h.power_le_poisson_of_hold (by positivity)
    (by have := h.alpha_le_one x; linarith)
  intro z
  have ha : α ≤ G.transition z z :=
    (le_div_iff₀ (G.mass_pos (h.loops z).1)).mpr (h.loops z).2
  linarith

/-- Only the central part of the residual Poisson expansion is reversed. -/
theorem residual_poisson_window_le_power {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hhold : ∀ x, β ≤ G.transition x x) {n : ℕ} (hn : 0 < n) (x y : V) :
    (∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ ↦
      |(k : ℝ) - (1-β)*n| ≤ a * Real.sqrt n),
        lazyPoisson β n k * G.residualPower β k x y) ≤
      Real.exp (1 + a^2/β) * G.power n x y := by
  rw [G.power_eq_residual_sum β, Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun k : ℕ ↦ |(k : ℝ) - (1-β)*n| ≤ a * Real.sqrt n)
      (Finset.range (n+1)))
    (fun k _ _ ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (lazyBinomial_nonneg hβ.le n k)
        (G.residualPower_nonneg (fun x ↦ (h.loops x).1) hhold k x y))))
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_filter.mp hk
  have hcoeff := lazyPoisson_le_binomial_window hβ ha hn
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk'.1)) hk'.2
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff
    (G.residualPower_nonneg (fun x ↦ (h.loops x).1) hhold k x y)

end InfiniteGraphHyp

/-- The usual lower bound on `n` ensures that the entire central window has finite support. -/
theorem lazy_window_supported {β a : ℝ} (hβ : 0 < β) (_ha : 0 ≤ a) {n k : ℕ}
    (hscale : a^2 / β^2 ≤ n)
    (hwindow : |(k : ℝ) - (1-β)*n| ≤ a * Real.sqrt n) : k ≤ n := by
  have hscale' := (div_le_iff₀ (sq_pos_of_pos hβ)).mp hscale
  have hs := mul_le_mul_of_nonneg_right hscale' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hsmall : a * Real.sqrt n ≤ β * n := by
    nlinarith [mul_nonneg hβ.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hdist := (le_abs_self ((k : ℝ) - (1-β)*n)).trans hwindow
  exact_mod_cast (show (k : ℝ) ≤ n by linarith)

end BirkhoffMix
