module

public import BirkhoffMix.Body
public import BirkhoffMix.Reflect
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

namespace BirkhoffMix.Skorokhod

open Set Metric Filter Bornology
open scoped RealInnerProductSpace Topology ENNReal NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The vector is directed into the convex set at the specified point. -/
def Inward (K : Set H) (z d : H) : Prop :=
  ∀ y ∈ K, 0 ≤ ⟪y - z, d⟫

private theorem inner_sub_energy (a b : H) :
    2 * ⟪a, a - b⟫ = ‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

theorem exists_projection {K : Set H} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) (x : H) : ∃ z ∈ K, Inward K z (z - x) := by
  obtain ⟨z, hz, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hv x
  refine ⟨z, hz, fun y hy => ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hv hz).mp hmin y hy
  rw [real_inner_comm] at h
  rw [← neg_sub x z, inner_neg_right]
  linarith

theorem projection_nonexpansive {K : Set H} {x x' z z' : H} (hz : z ∈ K)
    (hz' : z' ∈ K) (hn : Inward K z (z - x)) (hn' : Inward K z' (z' - x')) :
    ‖z - z'‖ ≤ ‖x - x'‖ := by
  have h₁ := hn z' hz'
  have h₂ := hn' z hz
  rw [← neg_sub z z', inner_neg_left] at h₁
  have he : (z - x) - (z' - x') = (z - z') - (x - x') := by abel
  have h₃ : ⟪z - z', (z - x) - (z' - x')⟫ ≤ 0 := by
    rw [inner_sub_right]
    linarith
  rw [he, inner_sub_right, real_inner_self_eq_norm_sq] at h₃
  have h₄ := real_inner_le_norm (z - z') (x - x')
  by_cases hzero : ‖z - z'‖ = 0
  · rw [hzero]
    exact norm_nonneg _
  · apply le_of_mul_le_mul_left _ ((norm_nonneg _).lt_of_ne' hzero)
    nlinarith only [h₃, h₄]

/-- Nearest-point projection onto a complete nonempty convex set. -/
noncomputable def project {K : Set H} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) (x : H) : H :=
  (exists_projection hne hc hv x).choose

theorem project_mem {K : Set H} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) (x : H) : project hne hc hv x ∈ K :=
  (exists_projection hne hc hv x).choose_spec.1

theorem project_inward {K : Set H} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) (x : H) : Inward K (project hne hc hv x) (project hne hc hv x - x) :=
  (exists_projection hne hc hv x).choose_spec.2

theorem project_lipschitz {K : Set H} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) : LipschitzWith 1 (project hne hc hv) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact projection_nonexpansive (project_mem hne hc hv _) (project_mem hne hc hv _)
    (project_inward hne hc hv _) (project_inward hne hc hv _)

theorem project_eq_self {K : Set H} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) {x : H} (hx : x ∈ K) : project hne hc hv x = x := by
  have hn : Inward K x (x - x) := by intro y _; simp
  have h := projection_nonexpansive (project_mem hne hc hv x) hx
    (project_inward hne hc hv x) hn
  simpa only [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] using h

/-- Reflected positions at discrete times, driven by increments of `w`. -/
noncomputable def gridPosition {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) : ℕ → H
  | 0 => x
  | j + 1 =>
      project ⟨x, x.property⟩ hc hv (gridPosition hc hv x w j + (w (j + 1) - w j))

theorem gridPosition_mem {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) (j : ℕ) : gridPosition hc hv x w j ∈ K := by
  cases j with
  | zero => exact x.property
  | succ j => exact project_mem _ hc hv _

/-- Discrete iteration only needs input values through the last visited grid point. -/
theorem gridPosition_congr {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) {w w' : ℕ → H} (j : ℕ) (h : ∀ i ≤ j, w i = w' i) :
    gridPosition hc hv x w j = gridPosition hc hv x w' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [gridPosition, ih (fun i hi => h i (Nat.le_succ_of_le hi)),
      h j (Nat.le_succ j), h (j + 1) le_rfl]

/-- Subdividing a time step by repeating its old input sample leaves the
coarse iteration unchanged at every refined index. -/
theorem gridPosition_repeat {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) (q : ℕ → ℕ) (hq₀ : q 0 = 0)
    (hq : ∀ j, q (j + 1) = q j ∨ q (j + 1) = q j + 1) (j : ℕ) :
    gridPosition hc hv x (w ∘ q) j = gridPosition hc hv x w (q j) := by
  induction j with
  | zero => rw [hq₀]; rfl
  | succ j ih =>
    rw [gridPosition, ih]
    rcases hq j with h | h
    · simp only [Function.comp_apply, h, sub_self, add_zero]
      exact project_eq_self _ hc hv (gridPosition_mem hc hv x w (q j))
    · simp only [Function.comp_apply, h]
      rfl

/-- At every deterministic grid point the output is jointly continuous in the
initial point and the input samples with their product topology. -/
theorem continuous_gridPosition {K : Set H} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) (j : ℕ) :
    Continuous (fun p : K × (ℕ → H) => gridPosition hc hv p.1 p.2 j) := by
  induction j with
  | zero => exact continuous_subtype_val.comp continuous_fst
  | succ j ih =>
    change Continuous (fun p : K × (ℕ → H) =>
      project hne hc hv (gridPosition hc hv p.1 p.2 j + (p.2 (j + 1) - p.2 j)))
    exact (project_lipschitz hne hc hv).continuous.comp
      (ih.add (((continuous_apply (j + 1)).comp continuous_snd).sub
        ((continuous_apply j).comp continuous_snd)))

theorem gridPosition_restart {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) (i j : ℕ) :
    gridPosition hc hv ⟨gridPosition hc hv x w i, gridPosition_mem hc hv x w i⟩
      (fun l => w (i + l) - w i) j = gridPosition hc hv x w (i + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Nat.add_succ, gridPosition, ih, sub_sub_sub_cancel_right]
    rfl

/-- Cumulative correction at discrete times, with the initial value equal to zero. -/
noncomputable def gridCorrection {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) (j : ℕ) : H :=
  gridPosition hc hv x w j - (x.val + (w j - w 0))

theorem gridCorrection_inward {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) (j : ℕ) :
    Inward K (gridPosition hc hv x w (j + 1))
      (gridCorrection hc hv x w (j + 1) - gridCorrection hc hv x w j) := by
  have he : gridCorrection hc hv x w (j + 1) - gridCorrection hc hv x w j =
      gridPosition hc hv x w (j + 1) - (gridPosition hc hv x w j + (w (j + 1) - w j)) := by
    unfold gridCorrection
    abel
  rw [he]
  exact project_inward _ hc hv _

theorem inball_estimate {K : Set H} {o z d : H} {r : ℝ} (hr : 0 < r)
    (hball : closedBall o r ⊆ K) (hn : Inward K z d) :
    r * ‖d‖ ≤ ⟪o - z, d⟫ := by
  by_cases hd : d = 0
  · simp [hd]
  let c := r / ‖d‖
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hc : 0 ≤ c := (div_pos hr hdn).le
  have hy : o - c • d ∈ closedBall o r := by
    rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact (div_mul_cancel₀ _ hdn.ne').le
  have h := hn _ (hball hy)
  rw [sub_right_comm, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  have he : c * ‖d‖ ^ 2 = r * ‖d‖ := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hdn.ne']
  linarith

theorem gridCorrection_repeat {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) (q : ℕ → ℕ) (hq₀ : q 0 = 0)
    (hq : ∀ j, q (j + 1) = q j ∨ q (j + 1) = q j + 1) (j : ℕ) :
    gridCorrection hc hv x (w ∘ q) j = gridCorrection hc hv x w (q j) := by
  simp only [gridCorrection, gridPosition_repeat hc hv x w q hq₀ hq, Function.comp_apply, hq₀]

/-- The corrections accumulated over the first `n` steps of a grid segment. -/
noncomputable def gridVariation (D : ℕ → H) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ‖D (j + 1) - D j‖

omit [InnerProductSpace ℝ H] in
theorem gridVariation_add (D : ℕ → H) (i n : ℕ) :
    gridVariation D (i + n) =
      gridVariation D i + gridVariation (fun j => D (i + j)) n := by
  induction n with
  | zero => simp [gridVariation]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [gridVariation, Finset.sum_range_succ] at ih ⊢
    rw [ih, Nat.add_succ, add_assoc]
    rfl

omit [InnerProductSpace ℝ H] in
theorem gridVariation_repeat (D : ℕ → H) (q : ℕ → ℕ) (hq₀ : q 0 = 0)
    (hq : ∀ j, q (j + 1) = q j ∨ q (j + 1) = q j + 1) (j : ℕ) :
    gridVariation (D ∘ q) j = gridVariation D (q j) := by
  induction j with
  | zero => simp [gridVariation, hq₀]
  | succ j ih =>
    rw [gridVariation, Finset.sum_range_succ, ← gridVariation, ih]
    rcases hq j with h | h
    · simp only [Function.comp_apply, h, sub_self, norm_zero, add_zero]
    · change gridVariation D (q j) + ‖D (q (j + 1)) - D (q j)‖ =
        gridVariation D (q (j + 1))
      simp only [h, gridVariation, Finset.sum_range_succ]

/-- Sum the normal inequalities with one fixed test point, keeping the
energy at both endpoints and the contribution of input oscillation. -/
theorem grid_energy {w D Z : ℕ → H} {n : ℕ} {y : H} {r osc : ℝ}
    (hz : ∀ j ≤ n, Z j = Z 0 + (w j - w 0) + (D j - D 0))
    (hw : ∀ j < n, ‖w (j + 1) - w 0‖ ≤ osc)
    (hn : ∀ j < n, r * ‖D (j + 1) - D j‖ ≤ ⟪y - Z (j + 1), D (j + 1) - D j⟫) :
    (r - osc) * gridVariation D n ≤
      ⟪y - Z 0, D n - D 0⟫ - ‖D n - D 0‖ ^ 2 / 2 := by
  induction n with
  | zero => simp [gridVariation]
  | succ n ih =>
    have hprev := ih (fun j hj => hz j (Nat.le_succ_of_le hj))
      (fun j hj => hw j (Nat.lt_succ_of_lt hj))
      (fun j hj => hn j (Nat.lt_succ_of_lt hj))
    let d := D (n + 1) - D n
    have he : (D (n + 1) - D 0) - (D n - D 0) = d := by dsimp [d]; abel
    have henergy := inner_sub_energy (D (n + 1) - D 0) (D n - D 0)
    rw [he] at henergy
    have hω : -⟪w (n + 1) - w 0, d⟫ ≤ osc * ‖d‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hw n (Nat.lt_succ_self n)) (norm_nonneg _))
    have hstep := hn n (Nat.lt_succ_self n)
    change r * ‖d‖ ≤ ⟪y - Z (n + 1), d⟫ at hstep
    have hzsub : y - Z (n + 1) =
        y - Z 0 - (w (n + 1) - w 0) - (D (n + 1) - D 0) := by
      rw [hz _ le_rfl]
      abel
    rw [hzsub, inner_sub_left, inner_sub_left] at hstep
    have hins : ⟪y - Z 0, D (n + 1) - D 0⟫ =
        ⟪y - Z 0, D n - D 0⟫ + ⟪y - Z 0, d⟫ := by
      rw [← inner_add_right]
      congr 1
      dsimp [d]
      abel
    rw [gridVariation, Finset.sum_range_succ, ← gridVariation, mul_add, hins]
    change _ + (r - osc) * ‖d‖ ≤ _
    nlinarith only [hprev, henergy, hω, hstep, sq_nonneg ‖d‖]

theorem grid_variation_bound {w D Z : ℕ → H} {n : ℕ} {o : H} {r osc M : ℝ}
    (hz : ∀ j ≤ n, Z j = Z 0 + (w j - w 0) + (D j - D 0))
    (hw : ∀ j < n, ‖w (j + 1) - w 0‖ ≤ osc)
    (hn : ∀ j < n, r * ‖D (j + 1) - D j‖ ≤ ⟪o - Z (j + 1), D (j + 1) - D j⟫)
    (hM : ‖o - Z 0‖ ≤ M) :
    (r - osc) * gridVariation D n ≤ M ^ 2 / 2 := by
  have he := grid_energy hz hw hn
  have hi := (real_inner_le_norm (o - Z 0) (D n - D 0)).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  nlinarith only [he, hi, sq_nonneg (M - ‖D n - D 0‖)]

theorem grid_correction_bound {K : Set H} {w D Z : ℕ → H} {n : ℕ} {osc : ℝ}
    (hz : ∀ j ≤ n, Z j = Z 0 + (w j - w 0) + (D j - D 0))
    (hw : ∀ j < n, ‖w (j + 1) - w 0‖ ≤ osc)
    (h0 : Z 0 ∈ K) (hn : ∀ j < n, Inward K (Z (j + 1)) (D (j + 1) - D j)) :
    ‖D n - D 0‖ ^ 2 ≤ 2 * osc * gridVariation D n := by
  have he := grid_energy hz hw (y := Z 0) (r := 0) (by
    intro j hj
    simpa only [zero_mul] using hn j hj _ h0)
  simp only [sub_self, inner_zero_left, zero_sub] at he
  linarith

/-- Bounds on any consecutive block of the actual projection iteration.
The variation bound uses a radius strictly larger than the input oscillation. -/
theorem grid_block_bounds {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) (i n : ℕ) {o : H} {r osc : ℝ}
    (hr : 0 < r) (hball : closedBall o r ⊆ K) (hK : IsBounded K)
    (hw : ∀ j < n, ‖w (i + (j + 1)) - w i‖ ≤ osc) :
    let D := fun j => gridCorrection hc hv x w (i + j)
    (r - osc) * gridVariation D n ≤ diam K ^ 2 / 2 ∧
      ‖D n - D 0‖ ^ 2 ≤ 2 * osc * gridVariation D n := by
  let D := fun j => gridCorrection hc hv x w (i + j)
  let Z := fun j => gridPosition hc hv x w (i + j)
  have hz : ∀ j ≤ n, Z j = Z 0 + (w (i + j) - w i) + (D j - D 0) := by
    intro j _
    simp only [Z, D, Nat.add_zero, gridCorrection]
    abel
  have hZ (j : ℕ) : Z j ∈ K := gridPosition_mem hc hv x w (i + j)
  have hn (j : ℕ) : Inward K (Z (j + 1)) (D (j + 1) - D j) :=
    gridCorrection_inward hc hv x w (i + j)
  have ho := hball (mem_closedBall_self hr.le)
  have hdiam : ‖o - Z 0‖ ≤ diam K := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem hK ho (hZ 0)
  exact ⟨grid_variation_bound hz hw (fun j _ => inball_estimate hr hball (hn j)) hdiam,
    grid_correction_bound hz hw (hZ 0) (fun j _ => hn j)⟩

/-- A cover by small-oscillation blocks bounds the full discrete variation,
independently of the number of steps inside each block. -/
theorem grid_total_variation {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w : ℕ → H) (b : ℕ → ℕ) (m : ℕ) {o : H} {r : ℝ}
    (hr : 0 < r) (hball : closedBall o r ⊆ K) (hK : IsBounded K)
    (hzero : b 0 = 0) (hb : Monotone b)
    (hw : ∀ l < m, ∀ j < b (l + 1) - b l, ‖w (b l + (j + 1)) - w (b l)‖ ≤ r / 2) :
    gridVariation (gridCorrection hc hv x w) (b m) ≤ (m : ℝ) * (diam K ^ 2 / r) := by
  induction m with
  | zero => simp [hzero, gridVariation]
  | succ m ih =>
    let n := b (m + 1) - b m
    have he : b m + n = b (m + 1) := Nat.add_sub_of_le (hb (Nat.le_succ m))
    have hvar := (grid_block_bounds hc hv x w (b m) n hr hball hK
      (hw m (Nat.lt_succ_self m))).1
    have hblock : gridVariation (fun j => gridCorrection hc hv x w (b m + j)) n ≤
        diam K ^ 2 / r := by
      apply (le_div_iff₀ hr).2
      linarith only [hvar]
    have hprev := ih (fun l hl => hw l (Nat.lt_succ_of_lt hl))
    rw [← he, gridVariation_add, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add hprev hblock

/-- Compare two discrete reflected paths on a common grid. A time where
one path does not update can be included by repeating its input and position. -/
theorem grid_stability {K : Set H} {w w' D D' Z Z' : ℕ → H} {n : ℕ} {ε : ℝ}
    (hz : ∀ j ≤ n, Z j - Z' j = (w j - w' j) + (D j - D' j))
    (hw : ∀ j < n, ‖w (j + 1) - w' (j + 1)‖ ≤ ε)
    (hZ : ∀ j ≤ n, Z j ∈ K) (hZ' : ∀ j ≤ n, Z' j ∈ K)
    (hn : ∀ j < n, Inward K (Z (j + 1)) (D (j + 1) - D j))
    (hn' : ∀ j < n, Inward K (Z' (j + 1)) (D' (j + 1) - D' j)) :
    ‖D n - D' n‖ ^ 2 ≤
      ‖D 0 - D' 0‖ ^ 2 + 2 * ε * (gridVariation D n + gridVariation D' n) := by
  induction n with
  | zero => simp [gridVariation]
  | succ n ih =>
    have hprev := ih (fun j hj => hz j (Nat.le_succ_of_le hj))
      (fun j hj => hw j (Nat.lt_succ_of_lt hj))
      (fun j hj => hZ j (Nat.le_succ_of_le hj))
      (fun j hj => hZ' j (Nat.le_succ_of_le hj))
      (fun j hj => hn j (Nat.lt_succ_of_lt hj))
      (fun j hj => hn' j (Nat.lt_succ_of_lt hj))
    let d := D (n + 1) - D n
    let d' := D' (n + 1) - D' n
    have h₁ := hn n (Nat.lt_succ_self n) _ (hZ' _ le_rfl)
    have h₂ := hn' n (Nat.lt_succ_self n) _ (hZ _ le_rfl)
    rw [← neg_sub (Z (n + 1)) (Z' (n + 1)), inner_neg_left] at h₁
    have hi : ⟪Z (n + 1) - Z' (n + 1), d - d'⟫ ≤ 0 := by
      rw [inner_sub_right]
      dsimp only [d, d']
      linarith only [h₁, h₂]
    rw [hz _ le_rfl, inner_add_left] at hi
    have hω : -⟪w (n + 1) - w' (n + 1), d - d'⟫ ≤ ε * (‖d‖ + ‖d'‖) := by
      have hε := (norm_nonneg _).trans (hw n (Nat.lt_succ_self n))
      rw [← inner_neg_left]
      calc
        _ ≤ ‖w (n + 1) - w' (n + 1)‖ * ‖d - d'‖ := by
          simpa only [norm_neg] using real_inner_le_norm (-(w (n + 1) - w' (n + 1))) (d - d')
        _ ≤ _ := mul_le_mul (hw n (Nat.lt_succ_self n)) (norm_sub_le _ _)
          (norm_nonneg _) hε
    have he : (D (n + 1) - D' (n + 1)) - (D n - D' n) = d - d' := by
      dsimp [d, d']
      abel
    have henergy := inner_sub_energy (D (n + 1) - D' (n + 1)) (D n - D' n)
    rw [he] at henergy
    simp only [gridVariation, Finset.sum_range_succ] at hprev ⊢
    change _ ≤ _ + 2 * ε *
      ((_ + ‖d‖) + (_ + ‖d'‖))
    nlinarith only [hprev, henergy, hi, hω, sq_nonneg ‖d - d'‖]

/-- Quantitative comparison on a refinement, with no dependence on its
number of inserted samples beyond the accumulated variation. -/
theorem grid_refinement_bound {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) (w v : ℕ → H) (q : ℕ → ℕ) (hq₀ : q 0 = 0)
    (hq : ∀ j, q (j + 1) = q j ∨ q (j + 1) = q j + 1) (n : ℕ) {ε : ℝ}
    (h0 : w 0 = v 0) (hε : ∀ j < n, ‖w (q (j + 1)) - v (j + 1)‖ ≤ ε) :
    ‖gridCorrection hc hv x w (q n) - gridCorrection hc hv x v n‖ ^ 2 ≤
      2 * ε * (gridVariation (gridCorrection hc hv x w) (q n) +
        gridVariation (gridCorrection hc hv x v) n) := by
  let Z := gridPosition hc hv x (w ∘ q)
  let Z' := gridPosition hc hv x v
  let D := gridCorrection hc hv x (w ∘ q)
  let D' := gridCorrection hc hv x v
  have hz (j : ℕ) : Z j - Z' j = (w (q j) - v j) + (D j - D' j) := by
    dsimp only [Z, Z', D, D', gridCorrection, Function.comp_apply]
    rw [hq₀, h0]
    abel
  have h := grid_stability (fun j _ => hz j) hε
    (fun j _ => gridPosition_mem hc hv x (w ∘ q) j)
    (fun j _ => gridPosition_mem hc hv x v j)
    (fun j _ => gridCorrection_inward hc hv x (w ∘ q) j)
    (fun j _ => gridCorrection_inward hc hv x v j)
  have hD : D = gridCorrection hc hv x w ∘ q :=
    funext (gridCorrection_repeat hc hv x w q hq₀ hq)
  change ‖D n - D' n‖ ^ 2 ≤ _ at h
  have hz₀ : D 0 = D' 0 := by simp [D, D', gridCorrection, gridPosition]
  rw [hz₀, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
    hD, gridVariation_repeat _ q hq₀ hq] at h
  exact h

/-- The corrections on nested left grids are uniformly Cauchy when
the variation is uniformly bounded and the refinement error tends to zero. -/
theorem grid_uniformCauchy {Time : Type*} {I : Set Time} {K : Set H}
    (hc : IsComplete K) (hv : Convex ℝ K) (x : K)
    {w : ℕ → ℕ → H} {last : ℕ → Time → ℕ} {q : ℕ → ℕ → ℕ → ℕ} {ω : ℕ → ℝ}
    {M : ℝ} (hω : ∀ m, 0 ≤ ω m) (hω₀ : Tendsto ω atTop (𝓝 0))
    (hinit : ∀ m n, w m 0 = w n 0)
    (hq₀ : ∀ m n, q m n 0 = 0)
    (hq : ∀ m n j, q m n (j + 1) = q m n j ∨ q m n (j + 1) = q m n j + 1)
    (hlast : ∀ m n, m ≤ n → ∀ t ∈ I, q m n (last n t) = last m t)
    (hsample : ∀ m n, m ≤ n → ∀ t ∈ I, ∀ j < last n t,
      ‖w m (q m n (j + 1)) - w n (j + 1)‖ ≤ ω m)
    (hvar : ∀ m t, t ∈ I → gridVariation (gridCorrection hc hv x (w m)) (last m t) ≤ M) :
    UniformCauchySeqOn (fun m t => gridCorrection hc hv x (w m) (last m t)) atTop I := by
  have hpair (m n : ℕ) (hmn : m ≤ n) (t : Time) (ht : t ∈ I) :
      ‖gridCorrection hc hv x (w m) (last m t) -
        gridCorrection hc hv x (w n) (last n t)‖ ^ 2 ≤ 2 * ω m * (M + M) := by
    have hb := grid_refinement_bound hc hv x (w m) (w n) (q m n)
      (hq₀ m n) (hq m n) (last n t) (hinit m n) (hsample m n hmn t ht)
    rw [hlast m n hmn t ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add (hvar m t ht) (hvar n t ht))
      (mul_nonneg zero_le_two (hω m)))
  have hb : Tendsto (fun m => 2 * ω m * (M + M)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ)).mul hω₀).mul
      (tendsto_const_nhds (x := M + M))
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually_lt_const (sq_pos_of_pos hε))
  have hclose (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) (t : Time) (ht : t ∈ I) :
      dist (gridCorrection hc hv x (w m) (last m t))
        (gridCorrection hc hv x (w n) (last n t)) < ε := by
    rw [dist_eq_norm]
    by_contra! hge
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hge 2))
      ((hpair m n hmn t ht).trans_lt (hN m hm))
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hclose m n hm hmn t ht
  · rw [dist_comm]
    exact hclose n m hn hnm t ht

/-- A closed relative ball suitable for the projection estimates. -/
theorem relativeBody_inball {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    0 < a / (2 * (k : ℝ)) ∧
      closedBall (0 : V k) (a / (2 * (k : ℝ))) ⊆ relativeBody k a := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨by positivity, (closedBall_subset_ball ?_).trans (ball_subset_relativeBody k a)⟩
  apply div_lt_div_of_pos_left ha hk'
  linarith

omit [InnerProductSpace ℝ H] in
/-- A pointwise limit inherits the variation bound of its left-grid corrections. -/
theorem boundedVariation_of_grid_limit {Time : Type*} [LinearOrder Time] {I : Set Time}
    {D : ℕ → ℕ → H} {N : ℕ → ℕ} {left : ℕ → Time → ℕ} {d : Time → H} {M : ℝ}
    (hmono : ∀ m, MonotoneOn (left m) I)
    (hleft : ∀ m t, t ∈ I → left m t ≤ N m)
    (hvar : ∀ m, gridVariation (D m) (N m) ≤ M)
    (hlim : ∀ t ∈ I, Tendsto (fun m => D m (left m t)) atTop (𝓝 (d t))) :
    BoundedVariationOn d I := by
  have hbound (m : ℕ) : eVariationOn (fun t => D m (left m t)) I ≤ ENNReal.ofReal M := by
    have hcomp := eVariationOn.comp_le_of_monotoneOn (D m) (left m) (hmono m)
      (show MapsTo (left m) I (Iic (N m)) from fun t ht => hleft m t ht)
    refine hcomp.trans ?_
    have he := eVariationOn.image_range_of_monotone (D m) (u := id) monotone_id (N m)
    have himage : (id : ℕ → ℕ) '' Iic (N m) = Iic (N m) := image_id _
    rw [himage] at he
    rw [he]
    simp only [edist_dist, dist_eq_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = gridVariation (D m) (N m) := by
        unfold gridVariation
        exact Finset.sum_congr rfl fun j _ => norm_sub_rev _ _
      _ ≤ M := hvar m
  have hle : eVariationOn d I ≤ ENNReal.ofReal M := by
    by_contra! hlt
    have h := eVariationOn.lowerSemicontinuous_aux hlim hlt
    obtain ⟨m, hm⟩ := h.exists
    exact (not_lt_of_ge (hbound m)) hm
  exact ne_of_lt (hle.trans_lt ENNReal.ofReal_lt_top)

/-- A convergent sequence of left-grid evaluations is Borel in any Borel
parameter space in which the initial point and each sample are continuous. -/
theorem measurable_grid_limit {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [MeasurableSpace H] [BorelSpace H]
    {K : Set H} (hne : K.Nonempty) (hc : IsComplete K) (hv : Convex ℝ K)
    {x : P → K} {sample : ℕ → ℕ → P → H} {left : ℕ → ℕ} {z : P → H}
    (hx : Continuous x) (hs : ∀ m j, Continuous (sample m j))
    (hlim : ∀ p, Tendsto (fun m => gridPosition hc hv (x p) (fun j => sample m j p) (left m))
      atTop (𝓝 (z p))) : Measurable z := by
  apply measurable_of_tendsto_metrizable (lim := tendsto_pi_nhds.mpr hlim)
  intro m
  exact ((continuous_gridPosition hne hc hv (left m)).comp
    (hx.prodMk (continuous_pi (hs m)))).measurable

/-- Agreement at the samples through the left grid point implies agreement
of the corresponding limiting evaluation. -/
theorem grid_limit_congr {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) {w w' : ℕ → ℕ → H} {left : ℕ → ℕ} {z z' : H}
    (h : ∀ m j, j ≤ left m → w m j = w' m j)
    (hz : Tendsto (fun m => gridPosition hc hv x (w m) (left m)) atTop (𝓝 z))
    (hz' : Tendsto (fun m => gridPosition hc hv x (w' m) (left m)) atTop (𝓝 z')) :
    z = z' :=
  tendsto_nhds_unique_of_forall hz hz' fun m => gridPosition_congr hc hv x _ (h m)

/-- The right endpoint sum for the normal inequality on a finite time partition.
The test point can be chosen separately on each subinterval. -/
noncomputable def normalSum {Time : Type*} (Z D : Time → H) (p : ℕ → Time)
    (y : ℕ → H) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ⟪y j - Z (p (j + 1)), D (p (j + 1)) - D (p j)⟫

private theorem grid_normal_block {K : Set H} {Z D : ℕ → H} {i n : ℕ}
    {y z : H} {η : ℝ} (hy : y ∈ K)
    (hn : ∀ j < n, Inward K (Z (i + (j + 1))) (D (i + (j + 1)) - D (i + j)))
    (hnear : ∀ j < n, ‖Z (i + (j + 1)) - z‖ ≤ η) :
    -(η * gridVariation (fun j => D (i + j)) n) ≤ ⟪y - z, D (i + n) - D i⟫ := by
  induction n with
  | zero => simp [gridVariation]
  | succ n ih =>
    have hprev := ih (fun j hj => hn j (Nat.lt_succ_of_lt hj))
      (fun j hj => hnear j (Nat.lt_succ_of_lt hj))
    let u := D (i + (n + 1)) - D (i + n)
    have hnorm := hn n (Nat.lt_succ_self n) y hy
    change 0 ≤ ⟪y - Z (i + (n + 1)), u⟫ at hnorm
    have hinner : -⟪Z (i + (n + 1)) - z, u⟫ ≤ η * ‖u‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans (by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right (hnear n (Nat.lt_succ_self n)) (norm_nonneg _))
    have hsum : ⟪y - z, u⟫ =
        ⟪y - Z (i + (n + 1)), u⟫ + ⟪Z (i + (n + 1)) - z, u⟫ := by
      rw [← inner_add_left]
      congr 1
      abel
    have hd : D (i + (n + 1)) - D i = (D (i + n) - D i) + u := by
      dsimp [u]
      abel
    rw [hd, inner_add_right]
    simp only [gridVariation, Finset.sum_range_succ] at hprev ⊢
    change -(η * (_ + ‖u‖)) ≤ _
    linarith only [hprev, hnorm, hinner, hsum]

/-- Coarsening projection increments into blocks preserves the normal inequalities
up to the approximation error in the reflected position times the total variation. -/
theorem grid_normal_sum_bound {K : Set H} {Z D : ℕ → H} {b : ℕ → ℕ} {y z : ℕ → H}
    {n : ℕ} {η : ℝ} (hb : Monotone b) (hy : ∀ j < n, y j ∈ K)
    (hn : ∀ j < b n, Inward K (Z (j + 1)) (D (j + 1) - D j))
    (hnear : ∀ l < n, ∀ j < b (l + 1) - b l, ‖Z (b l + (j + 1)) - z l‖ ≤ η) :
    -(η * (gridVariation D (b n) - gridVariation D (b 0))) ≤
      ∑ l ∈ Finset.range n, ⟪y l - z l, D (b (l + 1)) - D (b l)⟫ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun j hj => hy j (Nat.lt_succ_of_lt hj))
      (fun j hj => hn j (hj.trans_le (hb (Nat.le_succ n))))
      (fun l hl => hnear l (Nat.lt_succ_of_lt hl))
    let k := b (n + 1) - b n
    have he : b n + k = b (n + 1) := Nat.add_sub_of_le (hb (Nat.le_succ n))
    have hnormal (j : ℕ) (hj : j < k) :
        Inward K (Z (b n + (j + 1))) (D (b n + (j + 1)) - D (b n + j)) := by
      rw [← Nat.add_assoc]
      exact hn (b n + j) (by omega)
    have hlast := grid_normal_block (hy n (Nat.lt_succ_self n)) hnormal
      (hnear n (Nat.lt_succ_self n))
    rw [he] at hlast
    rw [Finset.sum_range_succ]
    conv_lhs => rw [← he, gridVariation_add]
    linarith only [hprev, hlast]

/-- The inward normal inequality in terms of right endpoint sums.
The error tends to zero with the mesh, uniformly over all choices of test points in `K`. -/
def NormalSums (K : Set H) (Z D : ℝ → H) (I : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (p : ℕ → ℝ) (y : ℕ → H) (n : ℕ),
    Monotone p → (∀ j, p j ∈ I) → (∀ j < n, y j ∈ K) →
    (∀ j < n, p (j + 1) - p j < δ) → -ε ≤ normalSum Z D p y n

private theorem normal_sum_energy {Z Z' D D' : ℝ → H} {p : ℕ → ℝ} {c : H}
    (n : ℕ) (hd : ∀ j, Z (p j) - Z' (p j) = c + (D (p j) - D' (p j))) :
    ‖Z (p n) - Z' (p n)‖ ^ 2 - ‖Z (p 0) - Z' (p 0)‖ ^ 2 ≤
      -2 * (normalSum Z D p (fun j => Z' (p (j + 1))) n +
        normalSum Z' D' p (fun j => Z (p (j + 1))) n) := by
  induction n with
  | zero => simp [normalSum]
  | succ n ih =>
    let a := Z (p (n + 1)) - Z' (p (n + 1))
    let b := Z (p n) - Z' (p n)
    have hdiff : a - b =
        (D (p (n + 1)) - D (p n)) - (D' (p (n + 1)) - D' (p n)) := by
      dsimp [a, b]
      rw [hd, hd]
      abel
    have h := inner_sub_energy a b
    rw [hdiff, inner_sub_right] at h
    have hneg : Z' (p (n + 1)) - Z (p (n + 1)) = -a := by dsimp [a]; abel
    simp only [normalSum, Finset.sum_range_succ, hneg, inner_neg_left] at ih ⊢
    change ‖a‖ ^ 2 - _ ≤ -2 * ((_ + -⟪a, D (p (n + 1)) - D (p n)⟫) +
      (_ + ⟪a, D' (p (n + 1)) - D' (p n)⟫))
    nlinarith only [ih, h, sq_nonneg ‖a - b‖,
      sq_nonneg ‖(D (p (n + 1)) - D (p n)) - (D' (p (n + 1)) - D' (p n))‖]

private theorem exists_smallPartition {s t ρ : ℝ} (hst : s ≤ t) (hρ : 0 < ρ) :
    ∃ (p : ℕ → ℝ) (n : ℕ), Monotone p ∧ p 0 = s ∧ p n = t ∧
      (∀ j, p j ∈ Icc s t) ∧ (∀ j < n, p (j + 1) - p j < ρ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / ρ)
  let n := N + 1
  have hnpos : 0 < (n : ℝ) := by dsimp [n]; positivity
  let p (j : ℕ) := s + (t - s) * (↑(min j n) / (n : ℝ))
  have hp : Monotone p := by
    intro i j hij
    have hmin : (↑(min i n) : ℝ) ≤ ↑(min j n) := by exact_mod_cast min_le_min_right n hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hmin hnpos.le) (sub_nonneg.mpr hst))
  have hp₀ : p 0 = s := by simp [p]
  have hpn : p n = t := by simp [p, hnpos.ne']
  have hmem (j : ℕ) : p j ∈ Icc s t := by
    constructor
    · have hh := hp (Nat.zero_le j)
      rw [hp₀] at hh
      exact hh
    · have hq : p j = p (min j n) := by simp [p]
      have hh := hp (min_le_right j n)
      rw [← hq, hpn] at hh
      exact hh
  have hmesh (j : ℕ) (hj : j < n) : p (j + 1) - p j < ρ := by
    have hstep : p (j + 1) - p j = (t - s) / (n : ℝ) := by
      simp only [p, min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le, Nat.cast_succ]
      field_simp
      ring
    rw [hstep, div_lt_iff₀ hnpos, mul_comm]
    exact (div_lt_iff₀ hρ).mp (hN.trans_le (by dsimp [n]; exact_mod_cast Nat.le_succ N))
  exact ⟨p, n, hp, hp₀, hpn, hmem, hmesh⟩

/-- The right endpoint normal conditions imply synchronous contraction on every subinterval. -/
theorem normalSums_contraction {K : Set H} {Z Z' D D' : ℝ → H} {a b s t : ℝ} {c : H}
    (hn : NormalSums K Z D (Icc a b)) (hn' : NormalSums K Z' D' (Icc a b))
    (hZ : ∀ u ∈ Icc a b, Z u ∈ K) (hZ' : ∀ u ∈ Icc a b, Z' u ∈ K)
    (hd : ∀ u ∈ Icc a b, Z u - Z' u = c + (D u - D' u))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖Z t - Z' t‖ ≤ ‖Z s - Z' s‖ := by
  suffices hsq : ‖Z t - Z' t‖ ^ 2 ≤ ‖Z s - Z' s‖ ^ 2 by
    by_contra! hlt
    exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide))
  by_contra! hlt
  let ε := (‖Z t - Z' t‖ ^ 2 - ‖Z s - Z' s‖ ^ 2) / 8
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ, hnorm⟩ := hn ε hε
  obtain ⟨δ', hδ', hnorm'⟩ := hn' ε hε
  let ρ := min δ δ'
  have hρ : 0 < ρ := lt_min hδ hδ'
  obtain ⟨p, n, hp, hp₀, hpn, hmem', hmesh⟩ := exists_smallPartition hst hρ
  have hmem (j : ℕ) : p j ∈ Icc a b := ⟨hs.1.trans (hmem' j).1, (hmem' j).2.trans ht.2⟩
  have h₁ := hnorm p (fun j => Z' (p (j + 1))) n hp hmem
    (fun j _ => hZ' _ (hmem _)) (fun j hj => (hmesh j hj).trans_le (min_le_left _ _))
  have h₂ := hnorm' p (fun j => Z (p (j + 1))) n hp hmem
    (fun j _ => hZ _ (hmem _)) (fun j hj => (hmesh j hj).trans_le (min_le_right _ _))
  have he := normal_sum_energy n (fun j => hd _ (hmem j))
  rw [hp₀, hpn] at he
  dsimp [ε] at h₁ h₂
  linarith only [h₁, h₂, he, hlt]

/-- Normal sums are preserved by restriction, increasing affine changes of time,
and subtraction of a constant from the cumulative correction. -/
theorem NormalSums.affine {K : Set H} {Z D : ℝ → H} {I J : Set ℝ}
    (h : NormalSums K Z D I) {a b : ℝ} (ha : 0 < a)
    (hm : MapsTo (fun t => a * t + b) J I) (c : H) :
    NormalSums K (fun t => Z (a * t + b)) (fun t => D (a * t + b) - c) J := by
  intro ε hε
  obtain ⟨δ, hδ, hnorm⟩ := h ε hε
  refine ⟨δ / a, by positivity, ?_⟩
  intro p y n hp hmem hy hmesh
  let q (j : ℕ) := a * p j + b
  have hq : Monotone q := fun i j hij =>
    add_le_add (mul_le_mul_of_nonneg_left (hp hij) ha.le) le_rfl
  have hqmesh (j : ℕ) (hj : j < n) : q (j + 1) - q j < δ := by
    have he : q (j + 1) - q j = (p (j + 1) - p j) * a := by dsimp [q]; ring
    rw [he]
    exact (lt_div_iff₀ ha).mp (hmesh j hj)
  simpa only [normalSum, q, sub_sub_sub_cancel_right] using
    hnorm q y n hq (fun j => hm (hmem j)) hy hqmesh

omit [InnerProductSpace ℝ H] in
private theorem boundedVariation_comp_sub {D : ℝ → H} {f : ℝ → ℝ} {I J : Set ℝ}
    (hD : BoundedVariationOn D I) (hf : MonotoneOn f J)
    (hm : MapsTo f J I) (c : H) :
    BoundedVariationOn (fun t => D (f t) - c) J := by
  have he : eVariationOn (fun t => D (f t) - c) J = eVariationOn (D ∘ f) J := by
    unfold eVariationOn
    congr 1 with p
    apply Finset.sum_congr rfl
    intro j _
    simp only [edist_dist, dist_eq_norm, sub_sub_sub_cancel_right, Function.comp_apply]
  rw [BoundedVariationOn, he]
  exact ne_of_lt ((eVariationOn.comp_le_of_monotoneOn D f hf hm).trans_lt (lt_top_iff_ne_top.mpr hD))

/-- The reflected position associated with a driving path and cumulative correction. -/
def position (x : H) (w D : ℝ → H) (t : ℝ) : H := x + (w t - w 0) + D t

/-- Pathwise solution on a finite interval, with the normal law tested by right endpoint sums. -/
def IsNormalSolution (K : Set H) (x : H) (w D : ℝ → H) (T : ℝ) : Prop :=
  ContinuousOn D (Icc 0 T) ∧ BoundedVariationOn D (Icc 0 T) ∧ D 0 = 0 ∧
    MapsTo (position x w D) (Icc 0 T) K ∧
    NormalSums K (position x w D) D (Icc 0 T)

theorem IsNormalSolution.eqOn {K : Set H} {x : H} {w D E : ℝ → H} {T U : ℝ}
    (hD : IsNormalSolution K x w D T) (hE : IsNormalSolution K x w E U) :
    EqOn D E (Icc 0 (min T U)) := by
  intro t ht
  have h₀ : (0 : ℝ) ∈ Icc 0 (min T U) := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : Icc (0 : ℝ) (min T U) ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_left _ _)
  have hsub' : Icc (0 : ℝ) (min T U) ⊆ Icc 0 U := Icc_subset_Icc_right (min_le_right _ _)
  have hrestrict {Z D : ℝ → H} {I J : Set ℝ} (h : NormalSums K Z D I) (hs : J ⊆ I) :
      NormalSums K Z D J := by
    intro ε hε
    obtain ⟨δ, hδ, htest⟩ := h ε hε
    exact ⟨δ, hδ, fun p y n hp hm => htest p y n hp (fun j => hs (hm j))⟩
  have h := normalSums_contraction (c := 0)
    (hrestrict hD.2.2.2.2 hsub) (hrestrict hE.2.2.2.2 hsub')
    (fun _ hu => hD.2.2.2.1 (hsub hu)) (fun _ hu => hE.2.2.2.1 (hsub' hu))
    (fun u _ => by unfold position; abel) h₀ ht ht.1
  simpa only [position, sub_self, add_zero, hD.2.2.1, hE.2.2.1,
    norm_zero, norm_le_zero_iff, sub_eq_zero, add_right_inj] using h

/-- Translation of the solution to a new initial position at any intermediate time. -/
theorem IsNormalSolution.restart {K : Set H} {x : H} {w D : ℝ → H} {T u v : ℝ}
    (h : IsNormalSolution K x w D T) (hu : 0 ≤ u) (huv : u + v ≤ T) :
    IsNormalSolution K (position x w D u)
      (fun t => w (u + t) - w u) (fun t => D (u + t) - D u) v := by
  have hm : MapsTo (fun t : ℝ => u + t) (Icc 0 v) (Icc 0 T) := fun t ht =>
    ⟨add_nonneg hu ht.1, (add_le_add (le_refl u) ht.2).trans huv⟩
  have hp : position (position x w D u) (fun t => w (u + t) - w u)
      (fun t => D (u + t) - D u) = fun t => position x w D (u + t) := by
    funext t
    simp only [position, add_zero]
    abel
  refine ⟨(h.1.comp (continuous_const.add continuous_id).continuousOn hm).sub continuousOn_const,
    boundedVariation_comp_sub h.2.1 (fun _ _ _ _ hst => add_le_add (le_refl u) hst) hm _,
    by simp, ?_, ?_⟩
  · rw [hp]
    exact h.2.2.2.1.comp hm
  · rw [hp]
    simpa only [one_mul, add_comm] using h.2.2.2.2.affine (a := 1) (b := u) one_pos
      (J := Icc 0 v) (by simpa only [one_mul, add_comm] using hm) (D u)

section Dyadic

/-- The time of the given sample of the level `m` dyadic grid. -/
noncomputable def dyadicTime (m j : ℕ) : ℝ := (j : ℝ) / 2 ^ m

/-- The last dyadic sample at or before a nonnegative time. -/
noncomputable def dyadicLeft (m : ℕ) (t : ℝ) : ℕ := ⌊t * 2 ^ m⌋₊

private theorem dyadic_mesh_tendsto : Tendsto (fun m : ℕ => (1 : ℝ) / 2 ^ m) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

private theorem dyadic_size {m n : ℕ} (h : m ≤ n) :
    (2 : ℕ) ^ n = 2 ^ m * 2 ^ (n - m) := by
  rw [← pow_add, Nat.add_sub_of_le h]

private theorem dyadic_time_mem {m j : ℕ} (hj : j ≤ 2 ^ m) :
    dyadicTime m j ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold dyadicTime; positivity, ?_⟩
  rw [dyadicTime, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hj

private theorem dyadic_left_le {m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dyadicLeft m t ≤ 2 ^ m := by
  have h : t * 2 ^ m ≤ ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    simpa using mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ (2 : ℝ) ^ m)
  simpa only [dyadicLeft, Nat.floor_natCast] using Nat.floor_mono h

private theorem dyadic_left_mem {m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dyadicTime m (dyadicLeft m t) ∈ Icc (0 : ℝ) 1 :=
  dyadic_time_mem (dyadic_left_le ht)

private theorem dyadic_left_error {m : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - dyadicTime m (dyadicLeft m t) ∧
      t - dyadicTime m (dyadicLeft m t) < 1 / 2 ^ m := by
  have hp : 0 < (2 : ℝ) ^ m := by positivity
  have hm := Nat.floor_le (show 0 ≤ t * 2 ^ m by positivity)
  have hl := Nat.lt_floor_add_one (t * (2 : ℝ) ^ m)
  rw [dyadicTime, dyadicLeft]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr hm)
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp]
    simpa only [add_comm] using hl

private theorem dyadic_refine_left {m n : ℕ} (hmn : m ≤ n) (t : ℝ) :
    dyadicLeft n t / 2 ^ (n - m) = dyadicLeft m t := by
  unfold dyadicLeft
  have hp : (2 : ℝ) ^ n = 2 ^ m * ↑((2 : ℕ) ^ (n - m)) := by
    exact_mod_cast dyadic_size hmn
  rw [hp, ← mul_assoc]
  exact Nat.mul_cast_floor_div_cancel (by positivity) _

private theorem quotient_succ (j d : ℕ) :
    (j + 1) / d = j / d ∨ (j + 1) / d = j / d + 1 := by
  by_cases hj : d ∣ j + 1
  · exact Or.inr (Nat.succ_div_of_dvd hj)
  · exact Or.inl (Nat.succ_div_of_not_dvd hj)

private theorem dyadic_time_mul {m n : ℕ} (hmn : m ≤ n) (j : ℕ) :
    dyadicTime n (j * 2 ^ (n - m)) = dyadicTime m j := by
  have hp : (2 : ℝ) ^ n = 2 ^ m * ↑((2 : ℕ) ^ (n - m)) := by
    exact_mod_cast dyadic_size hmn
  rw [dyadicTime, dyadicTime, Nat.cast_mul, hp]
  field_simp

private theorem dyadic_time_refine_error {m n : ℕ} (hmn : m ≤ n) (j : ℕ) :
    0 ≤ dyadicTime n j - dyadicTime m (j / 2 ^ (n - m)) ∧
      dyadicTime n j - dyadicTime m (j / 2 ^ (n - m)) < 1 / 2 ^ m := by
  let d : ℕ := 2 ^ (n - m)
  have hquot : dyadicLeft m (dyadicTime n j) = j / d := by
    have hself : dyadicLeft n (dyadicTime n j) = j := by
      unfold dyadicLeft dyadicTime
      rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), Nat.floor_natCast]
    rw [← dyadic_refine_left hmn, hself]
  simpa only [hquot, d] using
    (dyadic_left_error (m := m) (t := dyadicTime n j) (by unfold dyadicTime; positivity))

/-- A single bound on the variation of every sufficiently fine dyadic approximation. -/
theorem dyadic_eventually_variation {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) {w : ℝ → H} (hw : ContinuousOn w (Icc 0 1))
    {o : H} {r : ℝ} (hr : 0 < r) (hball : closedBall o r ⊆ K) (hK : IsBounded K) :
    ∃ M ≥ 0, ∀ᶠ m : ℕ in atTop,
      gridVariation (gridCorrection hc hv x (w ∘ dyadicTime m)) (2 ^ m) ≤ M := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hw
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc (r / 2) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (dyadic_mesh_tendsto.eventually_lt_const hδ)
  refine ⟨(↑((2 : ℕ) ^ L) : ℝ) * (diam K ^ 2 / r), by positivity, eventually_atTop.mpr ⟨L, ?_⟩⟩
  intro m hm
  let d : ℕ := 2 ^ (m - L)
  let b (l : ℕ) := l * d
  have hsize : b (2 ^ L) = 2 ^ m := (dyadic_size hm).symm
  rw [← hsize]
  refine grid_total_variation hc hv x (w ∘ dyadicTime m) b (2 ^ L) hr hball hK
    (by simp [b]) (fun i j hij => Nat.mul_le_mul_right d hij) ?_
  intro l hl j hj
  have hstep : b l + (j + 1) ≤ b (l + 1) := by
    have hb : b l ≤ b (l + 1) := Nat.mul_le_mul_right d (Nat.le_succ l)
    omega
  have hlast : b l + (j + 1) ≤ 2 ^ m :=
    hstep.trans (hsize ▸ Nat.mul_le_mul_right d (Nat.succ_le_of_lt hl))
  have hmono : Monotone (dyadicTime m) := fun i k hik =>
    div_le_div_of_nonneg_right (by exact_mod_cast hik) (by positivity)
  have hsmall : dist (dyadicTime m (b l + (j + 1))) (dyadicTime m (b l)) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_add_right _ _)))]
    calc
      _ ≤ dyadicTime m (b (l + 1)) - dyadicTime m (b l) :=
        sub_le_sub_right (hmono hstep) _
      _ = 1 / (2 : ℝ) ^ L := by
        rw [dyadic_time_mul hm (l + 1), dyadic_time_mul hm l]
        simp only [dyadicTime, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
      _ < δ := hL L le_rfl
  simpa only [Function.comp_apply, dist_eq_norm] using
    (hosc _ (dyadic_time_mem hlast) _
      (dyadic_time_mem ((Nat.le_add_right _ _).trans hlast)) hsmall).le

omit [InnerProductSpace ℝ H] in
theorem gridVariation_mono (D : ℕ → H) : Monotone (gridVariation D) := by
  intro a b hab
  rw [← Nat.add_sub_of_le hab, gridVariation_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- The actual left-grid dyadic corrections are uniformly Cauchy on the unit interval. -/
theorem dyadic_uniformCauchy {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) {w : ℝ → H} (hw : ContinuousOn w (Icc 0 1))
    {o : H} {r : ℝ} (hr : 0 < r) (hball : closedBall o r ⊆ K) (hK : IsBounded K) :
    UniformCauchySeqOn
      (fun m t => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
      atTop (Icc 0 1) := by
  obtain ⟨M, hM, hvar⟩ := dyadic_eventually_variation hc hv x hw hr hball hK
  obtain ⟨L, hL⟩ := eventually_atTop.mp hvar
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let η := ε ^ 2 / (8 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηM : 2 * η * (M + M) < ε ^ 2 := by
    dsimp [η]
    have hp : 0 < 8 * (M + 1) := by positivity
    field_simp
    nlinarith only [sq_pos_of_pos hε, mul_nonneg hM (sq_nonneg ε)]
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hw
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (dyadic_mesh_tendsto.eventually_lt_const hδ)
  have hclose (m n : ℕ) (hm : max L J ≤ m) (hmn : m ≤ n) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
        (gridCorrection hc hv x (w ∘ dyadicTime n) (dyadicLeft n t)) < ε := by
    let d : ℕ := 2 ^ (n - m)
    have hsample : ∀ j < dyadicLeft n t,
        ‖w (dyadicTime m ((j + 1) / d)) - w (dyadicTime n (j + 1))‖ ≤ η := by
      intro j hj
      have hmem := dyadic_time_mem ((Nat.succ_le_of_lt hj).trans (dyadic_left_le ht))
      obtain ⟨he₀, he⟩ := dyadic_time_refine_error hmn (j + 1)
      have hmem' : dyadicTime m ((j + 1) / d) ∈ Icc (0 : ℝ) 1 :=
        ⟨by unfold dyadicTime; positivity, (sub_nonneg.mp he₀).trans hmem.2⟩
      have hdist : dist (dyadicTime n (j + 1)) (dyadicTime m ((j + 1) / d)) < δ := by
        rw [Real.dist_eq, abs_of_nonneg he₀]
        exact he.trans (hJ m ((le_max_right L J).trans hm))
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (hosc _ hmem _ hmem' hdist).le
    have h := grid_refinement_bound hc hv x (w ∘ dyadicTime m) (w ∘ dyadicTime n)
      (fun j => j / d) (Nat.zero_div _) (fun j => quotient_succ j d) (dyadicLeft n t)
      (by simp [dyadicTime]) hsample
    change ‖gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft n t / d) - _‖ ^ 2 ≤ _ at h
    dsimp only [d] at h
    rw [dyadic_refine_left hmn] at h
    have hbound (k : ℕ) (hk : L ≤ k) :
        gridVariation (gridCorrection hc hv x (w ∘ dyadicTime k)) (dyadicLeft k t) ≤ M :=
      (gridVariation_mono _ (dyadic_left_le ht)).trans (hL k hk)
    have hm' := (le_max_left L J).trans hm
    rw [dist_eq_norm]
    by_contra! hge
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hge 2))
      ((h.trans (mul_le_mul_of_nonneg_left
        (add_le_add (hbound m hm') (hbound n (hm'.trans hmn)))
        (mul_nonneg zero_le_two hη.le))).trans_lt hηM)
  refine ⟨max L J, fun m hm n hn t ht => ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hclose m n hm hmn t ht
  · rw [dist_comm]
    exact hclose n m hn hnm t ht

/-- Uniform convergence to a bounded-variation correction on the unit interval. -/
theorem exists_dyadic_limit {K : Set H} [CompleteSpace H] (hc : IsComplete K)
    (hv : Convex ℝ K) (x : K) {w : ℝ → H} (hw : ContinuousOn w (Icc 0 1))
    {o : H} {r : ℝ} (hr : 0 < r) (hball : closedBall o r ⊆ K) (hK : IsBounded K) :
    ∃ d : ℝ → H, BoundedVariationOn d (Icc 0 1) ∧
      TendstoUniformlyOn
        (fun m t => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
        d atTop (Icc 0 1) := by
  have hC := dyadic_uniformCauchy hc hv x hw hr hball hK
  have hpoint (t : Icc (0 : ℝ) 1) :
      ∃ d : H, Tendsto
        (fun m => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t.val))
        atTop (𝓝 d) := cauchySeq_tendsto_of_complete (hC.cauchySeq t.property)
  classical
  let d (t : ℝ) := if ht : t ∈ Icc (0 : ℝ) 1 then (hpoint ⟨t, ht⟩).choose else 0
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto
      (fun m => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
      atTop (𝓝 (d t)) := by
    simpa only [d, dite_eq_left ht] using (hpoint ⟨t, ht⟩).choose_spec
  obtain ⟨M, _, hvar⟩ := dyadic_eventually_variation hc hv x hw hr hball hK
  obtain ⟨L, hL⟩ := eventually_atTop.mp hvar
  refine ⟨d, ?_, hC.tendstoUniformlyOn_of_tendsto hd⟩
  apply boundedVariation_of_grid_limit
    (D := fun m => gridCorrection hc hv x (w ∘ dyadicTime (m + L)))
    (N := fun m => 2 ^ (m + L)) (left := fun m => dyadicLeft (m + L)) (M := M)
  · intro m s _ t _ hst
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity))
  · exact fun m t ht => dyadic_left_le ht
  · exact fun m => hL (m + L) (Nat.le_add_left L m)
  · exact fun t ht => (hd t ht).comp (tendsto_add_atTop_nat L)

private theorem dyadicLeft_mono (m : ℕ) : Monotone (dyadicLeft m) :=
  fun _ _ hst => Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity))

private theorem dyadicTime_mono (m : ℕ) : Monotone (dyadicTime m) :=
  fun _ _ hst => div_le_div_of_nonneg_right (by exact_mod_cast hst) (by positivity)

/-- The local block estimate makes the limiting correction uniformly continuous. -/
theorem dyadic_limit_uniformContinuous {K : Set H} (hc : IsComplete K)
    (hv : Convex ℝ K) (x : K) {w d : ℝ → H} (hw : ContinuousOn w (Icc 0 1))
    {o : H} {r : ℝ} (hr : 0 < r) (hball : closedBall o r ⊆ K) (hK : IsBounded K)
    (hlim : TendstoUniformlyOn
      (fun m t => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
      d atTop (Icc 0 1)) :
    UniformContinuousOn d (Icc 0 1) := by
  obtain ⟨M, hM, hvar⟩ := dyadic_eventually_variation hc hv x hw hr hball hK
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  let η := ε ^ 2 / (4 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηM : 2 * η * M < ε ^ 2 := by
    dsimp [η]
    have hp : 0 < 4 * (M + 1) := by positivity
    field_simp
    nlinarith only [sq_pos_of_pos hε, mul_nonneg hM (sq_nonneg ε)]
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hw
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ / 2, by positivity, ?_⟩
  have hordered (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) (hδst : dist t s < δ / 2) : dist (d t) (d s) < ε := by
    have hδ' : t - s < δ / 2 := by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hδst
    have hlim' := ((hlim.tendsto_at ht).sub (hlim.tendsto_at hs)).norm.pow 2
    have hle : ‖d t - d s‖ ^ 2 ≤ 2 * η * M := by
      apply le_of_tendsto hlim'
      filter_upwards [hvar, dyadic_mesh_tendsto.eventually_lt_const (show 0 < δ / 2 by positivity)]
        with m hm hmesh
      let i := dyadicLeft m s
      let n := dyadicLeft m t - i
      have he : i + n = dyadicLeft m t := Nat.add_sub_of_le (dyadicLeft_mono m hst)
      have hosc' (j : ℕ) (hj : j < n) :
          ‖(w ∘ dyadicTime m) (i + (j + 1)) - (w ∘ dyadicTime m) i‖ ≤ η := by
        have hj' : i + (j + 1) ≤ dyadicLeft m t := by omega
        have hp := dyadicTime_mono m (show i ≤ i + (j + 1) by omega)
        have hpt := (dyadicTime_mono m hj').trans
          (sub_nonneg.mp (dyadic_left_error ht.1).1)
        have hps := (dyadic_left_error (m := m) hs.1).2.trans hmesh
        have hd : dist (dyadicTime m (i + (j + 1))) (dyadicTime m i) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp)]
          linarith only [hpt, hps, hδ']
        simpa only [Function.comp_apply, dist_eq_norm] using
          (hosc _ (dyadic_time_mem (hj'.trans (dyadic_left_le ht))) _
            (dyadic_left_mem hs) hd).le
      have hblock := (grid_block_bounds hc hv x (w ∘ dyadicTime m) i n hr hball hK hosc').2
      dsimp only at hblock
      rw [he, Nat.add_zero] at hblock
      have htotal := (gridVariation_mono (gridCorrection hc hv x (w ∘ dyadicTime m))
        (dyadic_left_le ht)).trans hm
      rw [← he, gridVariation_add] at htotal
      have hnonneg : 0 ≤ gridVariation (gridCorrection hc hv x (w ∘ dyadicTime m)) i :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      exact hblock.trans (mul_le_mul_of_nonneg_left (by linarith only [htotal, hnonneg])
        (by positivity))
    rw [dist_eq_norm]
    by_contra! hge
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hge 2)) (hle.trans_lt hηM)
  intro s hs t ht hst
  rcases le_total s t with h | h
  · rw [dist_comm]
    exact hordered s t hs ht h (dist_comm s t ▸ hst)
  · exact hordered t s ht hs h hst

theorem dyadic_position_tendsto {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) {w d : ℝ → H} (hw : ContinuousOn w (Icc 0 1))
    (hlim : TendstoUniformlyOn
      (fun m t => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
      d atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun m t => gridPosition hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
      (fun t => x.val + (w t - w 0) + d t) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hw
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc _ he
  filter_upwards [hlim _ he, dyadic_mesh_tendsto.eventually_lt_const hδ] with m hm hmesh t ht
  obtain ⟨herr₀, herr⟩ := dyadic_left_error (m := m) ht.1
  have hdist : dist t (dyadicTime m (dyadicLeft m t)) < δ := by
    rw [Real.dist_eq, abs_of_nonneg herr₀]
    exact herr.trans hmesh
  have hsample := hosc _ ht _ (dyadic_left_mem ht) hdist
  have hcorr := hm t ht
  rw [dist_comm, dist_eq_norm] at hsample hcorr ⊢
  have hdecomp :
      gridPosition hc hv x (w ∘ dyadicTime m) (dyadicLeft m t) -
          (x.val + (w t - w 0) + d t) =
        (w (dyadicTime m (dyadicLeft m t)) - w t) +
          (gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t) - d t) := by
    simp only [gridCorrection, Function.comp_apply, dyadicTime, Nat.cast_zero, zero_div]
    abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans_lt (by linarith only [hsample, hcorr])

/-- The limiting correction starts from zero, and its positions stay in the constraint set. -/
theorem dyadic_limit_mem {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) {w d : ℝ → H} (hw : ContinuousOn w (Icc 0 1))
    (hlim : TendstoUniformlyOn
      (fun m t => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
      d atTop (Icc 0 1)) :
    d 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, x.val + (w t - w 0) + d t ∈ K := by
  constructor
  · have h := hlim.tendsto_at (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    simp only [dyadicLeft, zero_mul, Nat.floor_zero, gridCorrection, gridPosition,
      sub_self, add_zero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro t ht
    exact hc.isClosed.mem_of_tendsto ((dyadic_position_tendsto hc hv x hw hlim).tendsto_at ht)
      (Eventually.of_forall fun m => gridPosition_mem hc hv x _ _)

private theorem dyadicLeft_time (m j : ℕ) :
    dyadicLeft m (dyadicTime m j) = j := by
  unfold dyadicLeft dyadicTime
  rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0), Nat.floor_natCast]

/-- The normal inequalities of the projection scheme pass to arbitrary
right endpoint sums of the limit as the partition mesh tends to zero. -/
theorem dyadic_limit_normalSums {K : Set H} (hc : IsComplete K) (hv : Convex ℝ K)
    (x : K) {w d : ℝ → H} (hw : ContinuousOn w (Icc 0 1))
    {o : H} {r : ℝ} (hr : 0 < r) (hball : closedBall o r ⊆ K) (hK : IsBounded K)
    (hlim : TendstoUniformlyOn
      (fun m t => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
      d atTop (Icc 0 1)) :
    NormalSums K (fun t => x.val + (w t - w 0) + d t) d (Icc 0 1) := by
  let Z (t : ℝ) := x.val + (w t - w 0) + d t
  let D (m : ℕ) := gridCorrection hc hv x (w ∘ dyadicTime m)
  let Y (m : ℕ) := gridPosition hc hv x (w ∘ dyadicTime m)
  have hY : TendstoUniformlyOn (fun m t => Y m (dyadicLeft m t)) Z atTop (Icc 0 1) :=
    dyadic_position_tendsto hc hv x hw hlim
  have hZ : ContinuousOn Z (Icc 0 1) :=
    (continuousOn_const.add (hw.sub continuousOn_const)).add
      (dyadic_limit_uniformContinuous hc hv x hw hr hball hK hlim).continuousOn
  obtain ⟨M, hM, hvar⟩ := dyadic_eventually_variation hc hv x hw hr hball hK
  intro ε hε
  let η := ε / (M + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηM : η * M ≤ ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hε]
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hZ
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (by positivity)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro p y n hp hmem hy hmesh
  have hlimSum : Tendsto
      (fun m => ∑ l ∈ Finset.range n,
        ⟪y l - Z (p (l + 1)), D m (dyadicLeft m (p (l + 1))) - D m (dyadicLeft m (p l))⟫)
      atTop (𝓝 (normalSum Z d p y n)) := by
    unfold normalSum
    apply tendsto_finsetSum
    intro l _
    exact tendsto_const_nhds.inner ((hlim.tendsto_at (hmem (l + 1))).sub
      (hlim.tendsto_at (hmem l)))
  apply ge_of_tendsto hlimSum
  have hclose := (Metric.tendstoUniformlyOn_iff.mp hY) (η / 2) (by positivity)
  -- A fixed partition is coarsened from the fine grid by rounding each endpoint down.
  filter_upwards [hvar, hclose,
    dyadic_mesh_tendsto.eventually_lt_const (show 0 < δ / 2 by positivity)] with m hm happrox hstep
  let b : ℕ → ℕ := dyadicLeft m ∘ p
  have hb : Monotone b := (dyadicLeft_mono m).comp hp
  have hn (j : ℕ) (_ : j < b n) : Inward K (Y m (j + 1)) (D m (j + 1) - D m j) :=
    gridCorrection_inward hc hv x _ j
  have hnear (l : ℕ) (hl : l < n) (j : ℕ) (hj : j < b (l + 1) - b l) :
      ‖Y m (b l + (j + 1)) - Z (p (l + 1))‖ ≤ η := by
    let k := b l + (j + 1)
    have hkb : k ≤ b (l + 1) := by
      have hb' := hb (Nat.le_succ l)
      dsimp [k]
      omega
    have ht₀ : dyadicTime m (b l) ≤ dyadicTime m k :=
      dyadicTime_mono m (Nat.le_add_right _ _)
    have ht₁ : dyadicTime m k ≤ p (l + 1) :=
      (dyadicTime_mono m hkb).trans (sub_nonneg.mp (dyadic_left_error (hmem (l + 1)).1).1)
    have hpt : p l - dyadicTime m (b l) < δ / 2 :=
      (dyadic_left_error (m := m) (hmem l).1).2.trans hstep
    have htk : dyadicTime m k ∈ Icc (0 : ℝ) 1 :=
      ⟨by unfold dyadicTime; positivity, ht₁.trans (hmem (l + 1)).2⟩
    have hdist : dist (p (l + 1)) (dyadicTime m k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁)]
      linarith only [ht₀, hpt, hmesh l hl]
    have hosc' := hosc _ (hmem (l + 1)) _ htk hdist
    have happrox' := happrox _ htk
    rw [dyadicLeft_time] at happrox'
    rw [dist_comm, dist_eq_norm] at hosc' happrox'
    calc
      _ ≤ ‖Y m k - Z (dyadicTime m k)‖ + ‖Z (dyadicTime m k) - Z (p (l + 1))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η := by linarith only [hosc', happrox']
  have hsum := grid_normal_sum_bound hb hy hn hnear
  have hMv : gridVariation (D m) (b n) ≤ M :=
    (gridVariation_mono (D m) (dyadic_left_le (hmem n))).trans hm
  have h₀ : 0 ≤ gridVariation (D m) (b 0) := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdiff : gridVariation (D m) (b n) - gridVariation (D m) (b 0) ≤ M := by
    linarith only [hMv, h₀]
  exact (by linarith only [hηM, mul_le_mul_of_nonneg_left hdiff hη.le] :
    -ε ≤ -(η * (gridVariation (D m) (b n) - gridVariation (D m) (b 0)))).trans hsum

/-- Existence for continuous input on the unit interval. -/
theorem exists_unit_normalSolution {K : Set H} [CompleteSpace H] (hc : IsComplete K)
    (hv : Convex ℝ K) (x : K) {w : ℝ → H} (hw : ContinuousOn w (Icc 0 1))
    {o : H} {r : ℝ} (hr : 0 < r) (hball : closedBall o r ⊆ K) (hK : IsBounded K) :
    ∃ d : ℝ → H, IsNormalSolution K x.val w d 1 ∧
      TendstoUniformlyOn
        (fun m t => gridCorrection hc hv x (w ∘ dyadicTime m) (dyadicLeft m t))
        d atTop (Icc 0 1) := by
  obtain ⟨d, hd, hlim⟩ := exists_dyadic_limit hc hv x hw hr hball hK
  obtain ⟨hzero, hmem⟩ := dyadic_limit_mem hc hv x hw hlim
  exact ⟨d, ⟨(dyadic_limit_uniformContinuous hc hv x hw hr hball hK hlim).continuousOn,
    hd, hzero, fun t ht => hmem t ht, dyadic_limit_normalSums hc hv x hw hr hball hK hlim⟩, hlim⟩

/-- A positive finite horizon is reduced to the unit interval by a change of time. -/
private theorem exists_normalSolution_with_grid {K : Set H} [CompleteSpace H] (hc : IsComplete K)
    (hv : Convex ℝ K) (x : K) {T : ℝ} (hT : 0 < T) {w : ℝ → H}
    (hw : ContinuousOn w (Icc 0 T)) {o : H} {r : ℝ} (hr : 0 < r)
    (hball : closedBall o r ⊆ K) (hK : IsBounded K) :
    ∃ D : ℝ → H, IsNormalSolution K x.val w D T ∧
      ∀ t ∈ Icc 0 T, Tendsto
        (fun m => gridCorrection hc hv x (fun j => w (T * dyadicTime m j))
          (dyadicLeft m (T⁻¹ * t))) atTop (𝓝 (D t)) := by
  have hin : MapsTo (fun t : ℝ => T * t) (Icc 0 1) (Icc 0 T) := fun t ht =>
    ⟨mul_nonneg hT.le ht.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hT.le⟩
  have hout : MapsTo (fun t : ℝ => T⁻¹ * t) (Icc 0 T) (Icc 0 1) := by
    intro t ht
    refine ⟨mul_nonneg (inv_nonneg.mpr hT.le) ht.1, ?_⟩
    change T⁻¹ * t ≤ 1
    rw [← div_eq_inv_mul, div_le_iff₀ hT, one_mul]
    exact ht.2
  have hw' : ContinuousOn (fun u => w (T * u)) (Icc 0 1) :=
    hw.comp (continuous_const.mul continuous_id).continuousOn hin
  obtain ⟨d, hd, hlim⟩ := exists_unit_normalSolution hc hv x hw' hr hball hK
  have hcancel (t : ℝ) : T * (T⁻¹ * t) = t := by
    rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  let D (t : ℝ) := d (T⁻¹ * t)
  have hp : (fun t => position x.val (fun u => w (T * u)) d (T⁻¹ * t)) =
      position x.val w D := by
    funext t
    simp only [position, D, hcancel, mul_zero]
  refine ⟨D, ⟨hd.1.comp (continuous_const.mul continuous_id).continuousOn hout, ?_,
    by simpa only [D, mul_zero] using hd.2.2.1, ?_, ?_⟩, ?_⟩
  · simpa only [sub_zero] using boundedVariation_comp_sub hd.2.1
      (fun _ _ _ _ hst => mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hT.le)) hout 0
  · rw [← hp]
    exact hd.2.2.2.1.comp hout
  · rw [← hp]
    simpa only [D, add_zero, sub_zero] using
      hd.2.2.2.2.affine (a := T⁻¹) (b := 0) (inv_pos.mpr hT)
        (J := Icc 0 T) (by simpa only [add_zero] using hout) 0
  · exact fun t ht => hlim.tendsto_at (hout ht)

/-- Existence on every positive finite time interval. -/
theorem exists_normalSolution {K : Set H} [CompleteSpace H] (hc : IsComplete K)
    (hv : Convex ℝ K) (x : K) {T : ℝ} (hT : 0 < T) {w : ℝ → H}
    (hw : ContinuousOn w (Icc 0 T)) {o : H} {r : ℝ} (hr : 0 < r)
    (hball : closedBall o r ⊆ K) (hK : IsBounded K) :
    ∃ D : ℝ → H, IsNormalSolution K x.val w D T :=
  (exists_normalSolution_with_grid hc hv x hT hw hr hball hK).imp fun _ h => h.1

/-- Piecewise linear interpolation of a dyadic grid, with the terminal sample
repeated at the endpoint of the unit interval. -/
noncomputable def dyadicInterpolate (f : ℕ → H) (m : ℕ) (t : ℝ) : H :=
  let j := dyadicLeft m t
  let u := min (j + 1) (2 ^ m)
  let θ := (t - dyadicTime m j) * (2 : ℝ) ^ m
  (1 - θ) • f j + θ • f u

/-- The linear interpolants and the left grid evaluations have the same
uniform limit whenever the latter converge uniformly to a continuous path. -/
theorem dyadicInterpolate_tendsto {f : ℕ → ℕ → H} {d : ℝ → H}
    (hd : ContinuousOn d (Icc 0 1))
    (hlim : TendstoUniformlyOn (fun m t => f m (dyadicLeft m t)) d atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun m => dyadicInterpolate (f m) m) d atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hd) (ε / 2) hε'
  filter_upwards [hlim _ hε', dyadic_mesh_tendsto.eventually_lt_const hδ] with m hm hmesh t ht
  let j := dyadicLeft m t
  let k := min (j + 1) (2 ^ m)
  let θ := (t - dyadicTime m j) * (2 : ℝ) ^ m
  have hj : j ≤ 2 ^ m := dyadic_left_le ht
  obtain ⟨hlo, herr⟩ := dyadic_left_error (m := m) ht.1
  have hθ₀ : 0 ≤ θ := mul_nonneg hlo (by positivity)
  have hθ₁ : θ ≤ 1 := ((lt_div_iff₀ (by positivity)).mp herr).le
  have hk : dyadicTime m k ∈ Icc (0 : ℝ) 1 := dyadic_time_mem (min_le_right _ _)
  have hlow : dyadicTime m j ≤ dyadicTime m k :=
    dyadicTime_mono m (le_min (Nat.le_succ j) hj)
  have hhigh : dyadicTime m k ≤ dyadicTime m j + 1 / 2 ^ m := by
    refine (dyadicTime_mono m (min_le_left _ _)).trans_eq ?_
    simp only [dyadicTime, Nat.cast_succ, add_div]
  have hnear : dist t (dyadicTime m k) < δ := by
    rw [Real.dist_eq, abs_lt]
    change t - dyadicTime m j < 1 / 2 ^ m at herr
    change 0 ≤ t - dyadicTime m j at hlo
    constructor <;> linarith only [hlow, hhigh, herr, hlo, hmesh]
  have h₁ : ‖d t - f m j‖ < ε / 2 := by
    simpa only [dist_eq_norm, j] using hm t ht
  have hgrid := hm _ hk
  rw [dyadicLeft_time] at hgrid
  have h₂ : ‖d t - f m k‖ < ε := by
    have hpath := huc _ ht _ hk hnear
    rw [dist_eq_norm] at hpath hgrid
    exact (norm_sub_le_norm_sub_add_norm_sub (d t) (d (dyadicTime m k)) (f m k)).trans_lt
      (by linarith only [hpath, hgrid])
  have he : d t - dyadicInterpolate (f m) m t =
      (1 - θ) • (d t - f m j) + θ • (d t - f m k) := by
    change d t - ((1 - θ) • f m j + θ • f m k) = _
    rw [smul_sub, smul_sub]
    have hc : (1 - θ) • d t + θ • d t = d t := by rw [← add_smul]; simp
    calc
      d t - ((1 - θ) • f m j + θ • f m k) =
          ((1 - θ) • d t + θ • d t) - ((1 - θ) • f m j + θ • f m k) := by rw [hc]
      _ = _ := by abel
  rw [dist_eq_norm, he]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hθ₁), abs_of_nonneg hθ₀]
  by_cases hθ : θ = 0
  · simpa [hθ] using h₁.trans (by linarith only [hε] : ε / 2 < ε)
  · have hu := mul_lt_mul_of_pos_left h₂ (hθ₀.lt_of_ne' hθ)
    have hl : (1 - θ) * ‖d t - f m j‖ ≤ (1 - θ) * ε :=
      mul_le_mul_of_nonneg_left (h₁.le.trans (by linarith only [hε])) (sub_nonneg.mpr hθ₁)
    calc
      _ < (1 - θ) * ε + θ * ε := add_lt_add_of_le_of_lt hl hu
      _ = ε := by ring

end Dyadic

/-- The continuous correction determines an atomless Stieltjes vector measure
with the correction increments as its interval masses. -/
theorem IsNormalSolution.exists_stieltjesMeasure [CompleteSpace H]
    {K : Set H} {x : H} {w D : ℝ → H} {T : ℝ}
    (h : IsNormalSolution K x w D T) (hT : 0 ≤ T) :
    ∃ μ : MeasureTheory.VectorMeasure ℝ H,
      MeasureTheory.IsFiniteMeasure μ.variation ∧
      (∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → μ (Ioc a b) = D b - D a) ∧
      ∀ t, μ.variation {t} = 0 := by
  let clip (t : ℝ) := (projIcc 0 T hT t).val
  have hclip : MapsTo clip univ (Icc 0 T) := fun t _ => (projIcc 0 T hT t).property
  have hm : Monotone clip := fun _ _ hst => monotone_projIcc hT hst
  have hc : Continuous (D ∘ clip) := by
    change Continuous ((fun t : Icc (0 : ℝ) T => D t.val) ∘ projIcc 0 T hT)
    exact (continuousOn_iff_continuous_domRestrict.mp h.1).comp continuous_projIcc
  have hD : BoundedVariationOn (D ∘ clip) univ := by
    change BoundedVariationOn (fun t => D (clip t)) univ
    simpa only [Function.comp_apply, sub_zero] using
      boundedVariation_comp_sub h.2.1 (hm.monotoneOn univ) hclip 0
  refine ⟨hD.vectorMeasure, inferInstance, ?_, ?_⟩
  · intro a b ha hb hab
    rw [hD.vectorMeasure_Ioc hab, hc.continuousAt.continuousWithinAt.rightLim_eq,
      hc.continuousAt.continuousWithinAt.rightLim_eq]
    simp only [Function.comp_apply, clip, projIcc_of_mem hT ha, projIcc_of_mem hT hb]
  · intro t
    rw [hD.variation_vectorMeasure_singleton, hc.continuousAt.continuousWithinAt.rightLim_eq,
      hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self, eNorm_zero]

open MeasureTheory

/-- Fixed-test almost-everywhere inequalities yield a common full-measure
set for the entire inward normal cone, by testing a countable dense subset. -/
theorem ae_inward_of_fixed_tests {Time : Type*} [MeasurableSpace Time] {μ : Measure Time}
    {K : Set H} (hK : IsCompact K) {Z v : Time → H}
    (h : ∀ y ∈ K, ∀ᵐ t ∂μ, 0 ≤ ⟪y - Z t, v t⟫) :
    ∀ᵐ t ∂μ, Inward K (Z t) (v t) := by
  obtain ⟨A, hAK, hA, hdense⟩ := hK.exists_countable_dense_subset
  have hcount := (ae_ball_iff hA).2 fun y hy => h y (hAK hy)
  filter_upwards [hcount] with t ht
  intro y hy
  have hclosed : IsClosed {z : H | 0 ≤ ⟪z - Z t, v t⟫} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  exact closure_minimal (fun z hz => ht z hz) hclosed (hdense hy)

private theorem exists_mem_partition_Ioc {p : ℕ → ℝ} {u : ℝ}
    {n : ℕ} (hu : u ∈ Ioc (p 0) (p n)) : ∃ j < n, u ∈ Ioc (p j) (p (j + 1)) := by
  induction n with
  | zero => exact (not_lt_of_ge hu.2 hu.1).elim
  | succ n ih =>
    by_cases h : u ≤ p n
    · obtain ⟨j, hj, hmem⟩ := ih ⟨hu.1, h⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · exact ⟨n, Nat.lt_succ_self n, ⟨lt_of_not_ge h, hu.2⟩⟩

private noncomputable def rightStep (F : ℝ → H) (p : ℕ → ℝ) (n : ℕ) (u : ℝ) : H :=
  ∑ j ∈ Finset.range n, (Ioc (p j) (p (j + 1))).indicator (fun _ => F (p (j + 1))) u

omit [InnerProductSpace ℝ H] in
private theorem rightStep_error (F : ℝ → H) {p : ℕ → ℝ} {n : ℕ} {s t δ η : ℝ}
    (hp : Monotone p) (hp₀ : p 0 = s) (hpn : p n = t) (hpI : ∀ j, p j ∈ Icc s t)
    (hpmesh : ∀ j < n, p (j + 1) - p j < δ) (hη : 0 ≤ η)
    (huc : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, dist a b < δ → dist (F a) (F b) < η) (u : ℝ) :
    ‖rightStep F p n u - (Ioc s t).indicator F u‖ ≤ η := by
  let U := rightStep F p n
  let G := (Ioc s t).indicator F
  change ‖U u - G u‖ ≤ η
  by_cases hu : u ∈ Ioc s t
  · have hu' : u ∈ Ioc (p 0) (p n) := by simpa only [hp₀, hpn] using hu
    obtain ⟨j, hj, hmem⟩ := exists_mem_partition_Ioc hu'
    have hval : U u = F (p (j + 1)) := by
      unfold U rightStep
      rw [Finset.sum_eq_single j]
      · exact indicator_of_mem hmem _
      · intro k _ hkj
        apply indicator_of_notMem
        intro hk
        rcases lt_or_gt_of_ne hkj with h | h
        · exact (not_lt_of_ge (hk.2.trans (hp (Nat.succ_le_of_lt h)))) hmem.1
        · exact (not_lt_of_ge (hmem.2.trans (hp (Nat.succ_le_of_lt h)))) hk.1
      · exact fun hn => False.elim (hn (Finset.mem_range.mpr hj))
    rw [hval, show G u = F u from indicator_of_mem hu _, ← dist_eq_norm]
    have hdist : dist (p (j + 1)) u < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
      exact (sub_lt_sub_left hmem.1 _).trans
        (hpmesh j hj)
    exact (huc _ (hpI (j + 1)) _ (Ioc_subset_Icc_self hu) hdist).le
  · have hU0 : U u = 0 := Finset.sum_eq_zero fun j _ =>
      indicator_of_notMem (fun (hj : u ∈ Ioc (p j) (p (j + 1))) => hu ⟨(hpI j).1.trans_lt hj.1,
        hj.2.trans (hpI (j + 1)).2⟩) _
    rw [hU0, show G u = 0 from indicator_of_notMem hu _, sub_zero, norm_zero]
    exact hη

/-- The right endpoint condition gives the nonnegative Stieltjes inner-product
integral on every subinterval, for every fixed test point in the convex set. -/
theorem NormalSums.stieltjes_nonneg {K : Set H} {Z D : ℝ → H} {T s t : ℝ}
    (hn : NormalSums K Z D (Icc 0 T)) (hZ : ContinuousOn Z (Icc 0 T))
    {μ : VectorMeasure ℝ H} [IsFiniteMeasure μ.variation]
    (hμ : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → μ (Ioc a b) = D b - D a)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) {y : H} (hy : y ∈ K) :
    0 ≤ ∫ᵛ u, (Ioc s t).indicator (fun u => y - Z u) u ∂[innerSL ℝ; μ] := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let F : ℝ → H := fun u => y - Z u
  let G := (Ioc s t).indicator F
  let A : ℝ := ∫ᵛ u, G u ∂[B; μ]
  change 0 ≤ A
  by_contra! hA
  let ε := -A / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let C := ‖B‖ * μ.variation.real univ
  have hC : 0 ≤ C := mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) ENNReal.toReal_nonneg
  let η := ε / (C + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηC : η * C ≤ ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hε]
  have hF : ContinuousOn F (Icc s t) :=
    (continuousOn_const.sub hZ).mono (Icc_subset_Icc hs.1 ht.2)
  have hFi : IntegrableOn F (Ioc s t) μ.variation :=
    hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hG : μ.Integrable G := hFi.integrable_indicator measurableSet_Ioc
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) η hη
  obtain ⟨δ', hδ', htest⟩ := hn ε hε
  obtain ⟨p, n, hp, hp₀, hpn, hpI, hpmesh⟩ := exists_smallPartition hst (lt_min hδ hδ')
  have hpT (j : ℕ) : p j ∈ Icc (0 : ℝ) T := ⟨hs.1.trans (hpI j).1, (hpI j).2.trans ht.2⟩
  let J (j : ℕ) := Ioc (p j) (p (j + 1))
  let step (j : ℕ) := (J j).indicator (fun _ => F (p (j + 1)))
  let U (u : ℝ) := ∑ j ∈ Finset.range n, step j u
  have hstepInt (j : ℕ) : μ.Integrable (step j) :=
    (integrable_const _).indicator measurableSet_Ioc
  have hU : μ.Integrable U := integrable_finsetSum _ (fun j _ => hstepInt j)
  have hsum : ∫ᵛ u, U u ∂[B; μ] = normalSum Z D p (fun _ => y) n := by
    rw [VectorMeasure.integral_finsetSum _ (fun j _ => hstepInt j)]
    apply Finset.sum_congr rfl
    intro j _
    change (∫ᵛ u, step j u ∂[B; μ]) =
      ⟪y - Z (p (j + 1)), D (p (j + 1)) - D (p j)⟫
    rw [VectorMeasure.integral_eq_setToFun, setToFun_indicator_const _
      measurableSet_Ioc (measure_ne_top _ _) (F (p (j + 1))),
      transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply, hμ _ _ (hpT _) (hpT _) (hp (Nat.le_succ j))]
    rfl
  have hdiff (u : ℝ) : ‖U u - G u‖ ≤ η :=
    rightStep_error F hp hp₀ hpn hpI
      (fun j hj => (hpmesh j hj).trans_le (min_le_left δ δ')) hη.le huc u
  have herror := VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ) (B := B)
    (f := fun u => U u - G u) (Eventually.of_forall hdiff)
  rw [VectorMeasure.integral_fun_sub hU hG, hsum] at herror
  change ‖normalSum Z D p (fun _ => y) n - A‖ ≤ _ at herror
  have herror' : normalSum Z D p (fun _ => y) n - A ≤ η * C := by
    simpa only [C, mul_assoc] using (le_abs_self _).trans herror
  have hnonneg := htest p (fun _ => y) n hp hpT (fun _ _ => hy)
    (fun j hj => (hpmesh j hj).trans_le (min_le_right δ δ'))
  dsimp [ε] at hnonneg hηC
  linarith only [hA, hnonneg, hηC, herror']

/-- A normal solution has an atomless correction measure satisfying the inward
Stieltjes inequality on every time subinterval. -/
theorem IsNormalSolution.exists_stieltjesNormal [CompleteSpace H]
    {K : Set H} {x : H} {w D : ℝ → H} {T : ℝ}
    (h : IsNormalSolution K x w D T) (hT : 0 ≤ T) (hw : ContinuousOn w (Icc 0 T)) :
    ∃ μ : VectorMeasure ℝ H,
      IsFiniteMeasure μ.variation ∧ (∀ t, μ.variation {t} = 0) ∧
      (∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → μ (Ioc a b) = D b - D a) ∧
      ∀ s t, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → ∀ y ∈ K,
        0 ≤ ∫ᵛ u, (Ioc s t).indicator (fun u => y - position x w D u) u ∂[innerSL ℝ; μ] := by
  obtain ⟨μ, hfin, hμ, hatom⟩ := h.exists_stieltjesMeasure hT
  let : IsFiniteMeasure μ.variation := hfin
  have hZ : ContinuousOn (position x w D) (Icc 0 T) :=
    (continuousOn_const.add (hw.sub continuousOn_const)).add h.1
  exact ⟨μ, hfin, hatom, hμ, fun s t hs ht hst y hy =>
    h.2.2.2.2.stieltjes_nonneg hZ hμ hs ht hst hy⟩

/-- A finite-dimensional vector measure of finite variation has a Bochner
density with respect to its variation, by taking signed densities in an orthonormal basis. -/
theorem exists_variation_density {Time : Type*} [MeasurableSpace Time] [CompleteSpace H]
    [FiniteDimensional ℝ H] (μ : VectorMeasure Time H) [IsFiniteMeasure μ.variation] :
    ∃ v : Time → H, Integrable v μ.variation ∧ μ.variation.withDensityᵥ v = μ := by
  let e := stdOrthonormalBasis ℝ H
  let ℓ (i : Fin (Module.finrank ℝ H)) : H →L[ℝ] ℝ := innerSL ℝ (e i)
  let m (i : Fin (Module.finrank ℝ H)) : SignedMeasure Time :=
    μ.mapRange (ℓ i).toAddMonoidHom (ℓ i).continuous
  have hAC (i : Fin (Module.finrank ℝ H)) : (m i).AbsolutelyContinuous μ.variation.toENNRealVectorMeasure := by
    intro s hs
    by_cases hsm : MeasurableSet s
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hsm] at hs
      have hzero : μ s = 0 := eNorm_eq_zero.mp
        (le_antisymm ((μ.eNorm_measure_le_variation s).trans_eq hs) zero_le)
      change ℓ i (μ s) = 0
      rw [hzero, map_zero]
    · exact (m i).not_measurable' hsm
  let f (i : Fin (Module.finrank ℝ H)) := (m i).rnDeriv μ.variation
  let L (i : Fin (Module.finrank ℝ H)) : ℝ →L[ℝ] H :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (e i)
  let v (t : Time) := ∑ i, L i (f i t)
  have hf (i : Fin (Module.finrank ℝ H)) : Integrable (f i) μ.variation :=
    (m i).integrable_rnDeriv μ.variation
  have hv : Integrable v μ.variation :=
    integrable_finsetSum _ fun i _ => (L i).integrable_comp (hf i)
  refine ⟨v, hv, ?_⟩
  ext s hs
  rw [withDensityᵥ_apply hv hs]
  change ∫ t in s, ∑ i, L i (f i t) ∂μ.variation = μ s
  rw [integral_finsetSum _ (fun i _ => (L i).integrable_comp (hf i).integrableOn)]
  have hcoord (i : Fin (Module.finrank ℝ H)) : ∫ t in s, f i t ∂μ.variation = (m i) s := by
    rw [← withDensityᵥ_apply (hf i) hs, (m i).withDensityᵥ_rnDeriv_eq _ (hAC i)]
  have happly (i : Fin (Module.finrank ℝ H)) : m i s = ⟪e i, μ s⟫ := rfl
  calc
    _ = ∑ i, L i (m i s) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(L i).integral_comp_comm (hf i).integrableOn, hcoord]
    _ = μ s := by
      simpa only [L, happly, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
        e.sum_repr' (μ s)

private theorem continuousWithinAt_integral_Iic {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g μ) (x : ℝ) :
    ContinuousWithinAt (fun y => ∫ u in Iic y, g u ∂μ) (Ici x) x := by
  rw [ContinuousWithinAt]
  simp only [← integral_indicator measurableSet_Iic]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖g u‖)
  · exact Eventually.of_forall fun y => (hg.indicator measurableSet_Iic).aestronglyMeasurable
  · exact Eventually.of_forall fun y => Eventually.of_forall fun u =>
      norm_indicator_le_norm_self _ _
  · exact hg.norm
  · apply Eventually.of_forall
    intro u
    by_cases hu : u ≤ x
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ici x)] with y hy
      simp only [indicator_of_mem (show u ∈ Iic y from hu.trans hy),
        indicator_of_mem (show u ∈ Iic x from hu)]
    · apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hu))] with y hy
      simp only [indicator_of_notMem (show u ∉ Iic y from not_le_of_gt hy),
        indicator_of_notMem (show u ∉ Iic x from hu)]

/-- For an integrable real density, nonnegative integrals on the real
intervals `(a,b]` imply almost-everywhere nonnegativity. -/
theorem ae_nonneg_of_Ioc_integrals {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g μ) (hI : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ u in Ioc a b, g u ∂μ) :
    ∀ᵐ t ∂μ, 0 ≤ g t := by
  let m : SignedMeasure ℝ := μ.withDensityᵥ g
  let P := m.toJordanDecomposition.posPart
  let N := m.toJordanDecomposition.negPart
  let C (x : ℝ) := ∫ u in Iic x, g u ∂μ
  have hdiff {a b : ℝ} (h : a ≤ b) : C b - C a = ∫ u in Ioc a b, g u ∂μ := by
    rw [← Iic_sdiff_Iic]
    exact (setIntegral_sdiff measurableSet_Iic hg.integrableOn (Iic_subset_Iic.mpr h)).symm
  let F : StieltjesFunction ℝ :=
    ⟨C, fun a b hab => sub_nonneg.mp (hdiff hab ▸ hI a b hab),
      continuousWithinAt_integral_Iic hg⟩
  have hmeq : P = N + F.measure := by
    apply Measure.ext_of_Ioc
    intro a b hab
    have hp : P.real (Ioc a b) - N.real (Ioc a b) = C b - C a := by
      rw [hdiff hab.le, ← withDensityᵥ_apply hg measurableSet_Ioc]
      exact (m.apply_eq_posPart_real_sub_negPart_real measurableSet_Ioc).symm
    have hle : 0 ≤ C b - C a := sub_nonneg.mpr (F.mono hab.le)
    rw [add_apply, F.measure_Ioc]
    change P (Ioc a b) = N (Ioc a b) + ENNReal.ofReal (C b - C a)
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) |>.mp
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hle]
    exact (sub_eq_iff_eq_add.mp hp).trans (add_comm _ _)
  apply ae_nonneg_of_forall_setIntegral_nonneg hg
  intro s hs _
  rw [← withDensityᵥ_apply hg hs]
  change 0 ≤ m s
  rw [m.apply_eq_posPart_real_sub_negPart_real hs]
  apply sub_nonneg.mpr
  have hNP : N ≤ P := by
    intro E
    rw [hmeq, add_apply]
    exact le_self_add
  exact ENNReal.toReal_mono (measure_ne_top P s) (hNP s)

/-- On a compact time interval the pairing integral against a vector measure
is the ordinary inner-product integral against its Bochner density. -/
theorem stieltjes_pairing_eq_density_integral [CompleteSpace H]
    {μ : VectorMeasure ℝ H} [IsFiniteMeasure μ.variation] {v F : ℝ → H}
    (hv : Integrable v μ.variation) (hμ : μ.variation.withDensityᵥ v = μ)
    {s t : ℝ} (hst : s ≤ t) (hF : ContinuousOn F (Icc s t)) :
    (∫ᵛ u, (Ioc s t).indicator F u ∂[innerSL ℝ; μ]) =
      ∫ u in Ioc s t, ⟪F u, v u⟫ ∂μ.variation := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let G := (Ioc s t).indicator F
  let A : ℝ := ∫ᵛ u, G u ∂[B; μ]
  let R : ℝ := ∫ u, ⟪G u, v u⟫ ∂μ.variation
  have hR : R = ∫ u in Ioc s t, ⟪F u, v u⟫ ∂μ.variation := by
    unfold R
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext u
    by_cases hu : u ∈ Ioc s t <;> simp only [G, indicator_of_mem, indicator_of_notMem, hu,
      not_false_eq_true, inner_zero_left]
  rw [← hR]
  change A = R
  by_contra hne
  let C := ‖B‖ * μ.variation.real univ + (∫ u, ‖v u‖ ∂μ.variation)
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) ENNReal.toReal_nonneg)
    (integral_nonneg fun _ => norm_nonneg _)
  let η := ‖A - R‖ / (2 * (C + 1))
  have hη : 0 < η := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by positivity)
  have hηC : η * C < ‖A - R‖ := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith only [hC])
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hG : μ.Integrable G :=
    (hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) η hη
  obtain ⟨p, n, hp, hp₀, hpn, hpI, hpmesh⟩ := exists_smallPartition hst hδ
  let J (j : ℕ) := Ioc (p j) (p (j + 1))
  let step (j : ℕ) := (J j).indicator (fun _ => F (p (j + 1)))
  let U := rightStep F p n
  let S : ℝ := ∑ j ∈ Finset.range n, ⟪F (p (j + 1)), μ (J j)⟫
  have hstep (j : ℕ) : μ.Integrable (step j) :=
    (integrable_const _).indicator measurableSet_Ioc
  have hU : μ.Integrable U := integrable_finsetSum _ fun j _ => hstep j
  have hSU : (∫ᵛ u, U u ∂[B; μ]) = S := by
    change (∫ᵛ u, ∑ j ∈ Finset.range n, step j u ∂[B; μ]) = S
    rw [VectorMeasure.integral_finsetSum _ (fun j _ => hstep j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [VectorMeasure.integral_eq_setToFun, setToFun_indicator_const _
      measurableSet_Ioc (measure_ne_top _ _) (F (p (j + 1))),
      transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply]
    rfl
  have hstepPair (j : ℕ) :
      (fun u => ⟪step j u, v u⟫) = (J j).indicator (fun u => ⟪F (p (j + 1)), v u⟫) := by
    funext u
    by_cases hu : u ∈ J j <;> simp [step, hu]
  have hpairInt (j : ℕ) : Integrable (fun u => ⟪step j u, v u⟫) μ.variation := by
    rw [hstepPair]
    exact ((B (F (p (j + 1)))).integrable_comp hv).indicator measurableSet_Ioc
  have hSU' : (∫ u, ⟪U u, v u⟫ ∂μ.variation) = S := by
    simp only [U, rightStep, sum_inner]
    change (∫ u, ∑ j ∈ Finset.range n, ⟪step j u, v u⟫ ∂μ.variation) = S
    rw [integral_finsetSum _ (fun j _ => hpairInt j)]
    apply Finset.sum_congr rfl
    intro j _
    change (∫ u, (fun u => ⟪step j u, v u⟫) u ∂μ.variation) =
      ⟪F (p (j + 1)), μ (J j)⟫
    rw [hstepPair, integral_indicator measurableSet_Ioc]
    change ∫ u in J j, B (F (p (j + 1))) (v u) ∂μ.variation = _
    rw [(B (F (p (j + 1)))).integral_comp_comm hv.integrableOn,
      ← withDensityᵥ_apply hv measurableSet_Ioc, hμ]
    rfl
  have hdiff (u : ℝ) : ‖U u - G u‖ ≤ η :=
    rightStep_error F hp hp₀ hpn hpI hpmesh hη.le huc u
  have hbound₁ := VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ) (B := B)
    (f := fun u => U u - G u) (Eventually.of_forall hdiff)
  rw [VectorMeasure.integral_fun_sub hU hG, hSU] at hbound₁
  have hbound₂ : ‖S - R‖ ≤ η * (∫ u, ‖v u‖ ∂μ.variation) := by
    have hdom : ∀ᵐ u ∂μ.variation, ‖⟪U u - G u, v u⟫‖ ≤ η * ‖v u‖ :=
      Eventually.of_forall fun u =>
        (norm_inner_le_norm (U u - G u) (v u)).trans
          (mul_le_mul_of_nonneg_right (hdiff u) (norm_nonneg _))
    have hi : Integrable (fun u => ⟪U u - G u, v u⟫) μ.variation :=
      (hv.norm.const_mul η).mono'
        ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          ((hU.sub hG).aestronglyMeasurable.prodMk hv.aestronglyMeasurable)) hdom
    have hiU : Integrable (fun u => ⟪U u, v u⟫) μ.variation := by
      simp only [U, rightStep, sum_inner]
      exact integrable_finsetSum _ fun j _ => hpairInt j
    have hiG : Integrable (fun u => ⟪G u, v u⟫) μ.variation := by
      simpa only [Pi.sub_def, inner_sub_left, sub_sub_cancel] using hiU.sub hi
    have hb := norm_integral_le_of_norm_le (hv.norm.const_mul η) hdom
    simp only [inner_sub_left] at hb
    rw [integral_sub hiU hiG, hSU', integral_const_mul] at hb
    exact hb
  have hb := (norm_sub_le_norm_sub_add_norm_sub A S R).trans
    (add_le_add (by simpa only [A, norm_sub_rev] using hbound₁) hbound₂)
  apply (not_le_of_gt hηC)
  simpa only [C, mul_add, mul_assoc] using hb

private theorem norm_variation_density {Time : Type*} [MeasurableSpace Time] [CompleteSpace H]
    {μ : VectorMeasure Time H} [IsFiniteMeasure μ.variation] {v : Time → H}
    (hv : Integrable v μ.variation) (hμ : μ.variation.withDensityᵥ v = μ) :
    ∀ᵐ t ∂μ.variation, ‖v t‖ = 1 := by
  have he : μ.variation.withDensity (fun t => ‖v t‖ₑ) = μ.variation := by
    rw [← Measure.variation_withDensityᵥ hv, hμ]
  have hd := Measure.rnDeriv_withDensity₀ μ.variation hv.aestronglyMeasurable.eNorm
  rw [he] at hd
  filter_upwards [hd, Measure.rnDeriv_self μ.variation] with t h₁ h₂
  have hh : ‖v t‖ₑ = 1 := h₁.symm.trans h₂
  simpa only [toReal_eNorm, ENNReal.toReal_one] using congrArg ENNReal.toReal hh

private theorem IsNormalSolution.inward_density_for_measure [CompleteSpace H] [FiniteDimensional ℝ H]
    {K : Set H} {x : H} {w D : ℝ → H} {T : ℝ}
    (hK : IsCompact K) (h : IsNormalSolution K x w D T) (hT : 0 ≤ T)
    (hw : ContinuousOn w (Icc 0 T)) (μ : VectorMeasure ℝ H) [IsFiniteMeasure μ.variation]
    (hatom : ∀ t, μ.variation {t} = 0)
    (hμ : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → μ (Ioc a b) = D b - D a) :
    ∃ v : ℝ → H, Integrable v μ.variation ∧ μ.variation.withDensityᵥ v = μ ∧
      (∀ t ∈ Icc 0 T, (∫ u in Ioc 0 t, v u ∂μ.variation) = D t) ∧
      (∀ᵐ t ∂μ.variation, ‖v t‖ = 1) ∧
      ∀ᵐ t ∂μ.variation.restrict (Icc 0 T), Inward K (position x w D t) (v t) := by
  obtain ⟨v, hv, hvμ⟩ := exists_variation_density μ
  have hprimitive (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∫ u in Ioc 0 t, v u ∂μ.variation) = D t := by
    rw [← withDensityᵥ_apply hv measurableSet_Ioc, hvμ, hμ 0 t ⟨le_rfl, hT⟩ ht ht.1,
      h.2.2.1, sub_zero]
  have hnorm := norm_variation_density hv hvμ
  refine ⟨v, hv, hvμ, hprimitive, hnorm, ae_inward_of_fixed_tests hK ?_⟩
  intro y hy
  let F (t : ℝ) := y - position x w D t
  let G := (Ioc 0 T).indicator F
  let g (t : ℝ) := (Ioc 0 T).indicator (fun u => ⟪F u, v u⟫) t
  have hF : ContinuousOn F (Icc 0 T) :=
    continuousOn_const.sub ((continuousOn_const.add (hw.sub continuousOn_const)).add h.1)
  have hG : Integrable G μ.variation :=
    (hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have he : g = fun t => ⟪G t, v t⟫ := by
    funext t
    by_cases ht : t ∈ Ioc 0 T <;> simp [g, G, ht]
  have hg : Integrable g μ.variation := by
    rw [he]
    apply hG.norm.mono' ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hG.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    filter_upwards [hnorm] with t ht
    simpa only [ht, mul_one] using norm_inner_le_norm (G t) (v t)
  have hgpos : ∀ᵐ t ∂μ.variation, 0 ≤ g t := by
    apply ae_nonneg_of_Ioc_integrals hg
    intro a b hab
    unfold g
    rw [setIntegral_indicator measurableSet_Ioc]
    have hI : Ioc a b ∩ Ioc 0 T = Ioc (max a 0) (min b T) := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
      tauto
    rw [hI]
    by_cases hst : max a 0 ≤ min b T
    · have hs : max a 0 ∈ Icc 0 T :=
        ⟨le_max_right _ _, hst.trans (min_le_right _ _)⟩
      have ht : min b T ∈ Icc 0 T :=
        ⟨(le_max_right _ _).trans hst, min_le_right _ _⟩
      rw [← stieltjes_pairing_eq_density_integral hv hvμ hst
        (hF.mono (Icc_subset_Icc hs.1 ht.2))]
      exact h.2.2.2.2.stieltjes_nonneg
        ((continuousOn_const.add (hw.sub continuousOn_const)).add h.1) hμ hs ht hst hy
    · rw [Ioc_eq_empty (fun hab => hst hab.le), setIntegral_empty]
  have hnozero : ∀ᵐ t ∂μ.variation, t ∉ ({0} : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hatom 0
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hgpos, hnozero] with t ht htz hmem
  have htz' : t ≠ 0 := by simpa only [mem_singleton_iff] using htz
  have htI : t ∈ Ioc 0 T := ⟨hmem.1.lt_of_ne htz'.symm, hmem.2⟩
  simpa only [g, indicator_of_mem htI, F] using ht

/-- The Stieltjes condition implies that the variation density is inward
almost everywhere on the time interval. -/
theorem IsNormalSolution.exists_inward_density [CompleteSpace H] [FiniteDimensional ℝ H]
    {K : Set H} {x : H} {w D : ℝ → H} {T : ℝ}
    (hK : IsCompact K) (h : IsNormalSolution K x w D T) (hT : 0 ≤ T)
    (hw : ContinuousOn w (Icc 0 T)) :
    ∃ (μ : VectorMeasure ℝ H) (v : ℝ → H),
      IsFiniteMeasure μ.variation ∧ (∀ t, μ.variation {t} = 0) ∧
      (∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → μ (Ioc a b) = D b - D a) ∧
      Integrable v μ.variation ∧ μ.variation.withDensityᵥ v = μ ∧
      (∀ t ∈ Icc 0 T, (∫ u in Ioc 0 t, v u ∂μ.variation) = D t) ∧
      (∀ᵐ t ∂μ.variation, ‖v t‖ = 1) ∧
      ∀ᵐ t ∂μ.variation.restrict (Icc 0 T), Inward K (position x w D t) (v t) := by
  obtain ⟨μ, hfin, hμ, hatom⟩ := h.exists_stieltjesMeasure hT
  let : IsFiniteMeasure μ.variation := hfin
  obtain ⟨v, hv, he, hp, hn, hi⟩ := h.inward_density_for_measure hK hT hw μ hatom hμ
  exact ⟨μ, v, hfin, hatom, hμ, hv, he, hp, hn, hi⟩

open scoped ContinuousMap

/-- A jointly Borel map returning the reflected position and the cumulative correction.
Inputs are continuous paths, normalized by subtracting their value at time zero. -/
def ExistsCausalNormalMap (K : Set H) [MeasurableSpace H] : Prop :=
  ∀ T : ℝ, 0 < T → ∃ S : K × C(ℝ, H) → C(Icc 0 T, H × H),
    Measurable S ∧
    (∀ (x : K) (w : C(ℝ, H)), ∃ D : ℝ → H, IsNormalSolution K x.val w D T ∧
      ∀ t : Icc 0 T, S (x, w) t = (position x.val w D t.val, D t.val)) ∧
    (∀ (x : K) (w w' : C(ℝ, H)) (t : Icc 0 T),
      EqOn (w : ℝ → H) w' (Icc 0 t.val) → S (x, w) t = S (x, w') t)

theorem existsCausalNormalMap {K : Set H} [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (hcompact : IsCompact K) (hv : Convex ℝ K)
    {o : H} {r : ℝ} (hr : 0 < r) (hball : closedBall o r ⊆ K) :
    ExistsCausalNormalMap K := by
  intro T hT
  let P := K × C(ℝ, H)
  let hc := hcompact.isComplete
  have hne : K.Nonempty := ⟨o, hball (mem_closedBall_self hr.le)⟩
  have hex (p : P) := exists_normalSolution_with_grid hc hv p.1 hT p.2.continuous.continuousOn
    hr hball hcompact.isBounded
  let D (p : P) := (hex p).choose
  have hs (p : P) : IsNormalSolution K p.1.val p.2 (D p) T := (hex p).choose_spec.1
  let Z (p : P) := position p.1.val p.2 (D p)
  let S (p : P) : C(Icc 0 T, H × H) := ⟨fun t => (Z p t.val, D p t.val),
    (continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_const.add (p.2.continuous.continuousOn.sub continuousOn_const)).add
        (hs p).1)).prodMk (continuousOn_iff_continuous_domRestrict.mp (hs p).1)⟩
  have hsample (m j : ℕ) :
      Continuous (fun p : P => p.2 (T * dyadicTime m j)) :=
    (continuous_eval_const _).comp continuous_snd
  have hleft (t : Icc (0 : ℝ) T) : ∀ p : P, Tendsto
      (fun m => gridCorrection hc hv p.1 (fun j => p.2 (T * dyadicTime m j))
        (dyadicLeft m (T⁻¹ * t.val))) atTop (𝓝 (D p t.val)) :=
    fun p => (hex p).choose_spec.2 t.val t.property
  refine ⟨S, ?_, fun x w => ⟨D (x, w), hs (x, w), fun _ => rfl⟩, ?_⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have hd : Measurable (fun p : P => D p t.val) := by
      apply measurable_of_tendsto_metrizable (lim := tendsto_pi_nhds.mpr (hleft t))
      intro m
      have hpos := (continuous_gridPosition hne hc hv (dyadicLeft m (T⁻¹ * t.val))).comp
        (continuous_fst.prodMk (continuous_pi (hsample m)))
      exact (hpos.sub ((continuous_subtype_val.comp continuous_fst).add
        ((hsample m (dyadicLeft m (T⁻¹ * t.val))).sub (hsample m 0)))).measurable
    have hz : Measurable (fun p : P => Z p t.val) :=
      (((continuous_subtype_val.comp continuous_fst).add
        (((continuous_eval_const t.val).comp continuous_snd).sub
          ((continuous_eval_const 0).comp continuous_snd))).measurable.add hd)
    exact hz.prodMk hd
  · intro x w w' t h
    have hprefix (m j : ℕ) (hj : j ≤ dyadicLeft m (T⁻¹ * t.val)) :
        w (T * dyadicTime m j) = w' (T * dyadicTime m j) := by
      have hnonneg : 0 ≤ T⁻¹ * t.val := mul_nonneg (inv_nonneg.mpr hT.le) t.property.1
      have hsample_le := (dyadicTime_mono m hj).trans
        (sub_nonneg.mp (dyadic_left_error hnonneg).1)
      apply h
      refine ⟨by unfold dyadicTime; positivity, ?_⟩
      have hh := mul_le_mul_of_nonneg_left hsample_le hT.le
      rwa [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul] at hh
    have hd : D (x, w) t.val = D (x, w') t.val := by
      apply tendsto_nhds_unique_of_forall (hleft t (x, w)) (hleft t (x, w'))
      intro m
      change gridCorrection hc hv x (fun j => w (T * dyadicTime m j))
          (dyadicLeft m (T⁻¹ * t.val)) =
        gridCorrection hc hv x (fun j => w' (T * dyadicTime m j))
          (dyadicLeft m (T⁻¹ * t.val))
      unfold gridCorrection
      rw [gridPosition_congr hc hv x _ (hprefix m)]
      simp only [hprefix m _ le_rfl, hprefix m 0 (Nat.zero_le _)]
    have ht : w t.val = w' t.val := h ⟨t.property.1, le_rfl⟩
    have h0 : w 0 = w' 0 := h ⟨le_rfl, t.property.1⟩
    change (position x.val w (D (x, w)) t.val, D (x, w) t.val) =
      (position x.val w' (D (x, w')) t.val, D (x, w') t.val)
    simp only [position, ht, h0, hd]

/-- Specialization to the relative Euclidean Birkhoff body. -/
theorem existsCausalNormalMap_relativeBody {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    ExistsCausalNormalMap (relativeBody k a) := by
  obtain ⟨hr, hball⟩ := relativeBody_inball hk ha
  exact existsCausalNormalMap (compact_relativeBody k a) (convex_relativeBody k a) hr hball

theorem NormalSums.mono_time {K : Set H} {Z D : ℝ → H} {I J : Set ℝ}
    (h : NormalSums K Z D I) (hJI : J ⊆ I) : NormalSums K Z D J := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h ε hε
  exact ⟨δ, hδ, fun p y n hp hmem => hδ' p y n hp (fun j => hJI (hmem j))⟩

theorem IsNormalSolution.restrict {K : Set H} {x : H} {w D : ℝ → H} {T U : ℝ}
    (h : IsNormalSolution K x w D T) (hUT : U ≤ T) : IsNormalSolution K x w D U := by
  have hsub : Icc (0 : ℝ) U ⊆ Icc 0 T := Icc_subset_Icc_right hUT
  exact ⟨h.1.mono hsub, h.2.1.mono hsub, h.2.2.1, h.2.2.2.1.mono_left hsub,
    h.2.2.2.2.mono_time hsub⟩

/-- A causal normal map on nonnegative times, represented by continuous paths
on the real line. The represented paths are constant at negative times. -/
def ExistsGlobalCausalNormalMap (K : Set H) [MeasurableSpace H] : Prop :=
  ∃ S : K × C(ℝ, H) → C(ℝ, H × H), Measurable S ∧
    (∀ (x : K) (w : C(ℝ, H)), let D := fun t => (S (x, w) t).2
      (∀ T ≥ 0, IsNormalSolution K x.val w D T) ∧
      (∀ t, S (x, w) t =
        (position x.val w D (max t 0), D (max t 0)))) ∧
    (∀ (x : K) (w w' : C(ℝ, H)) (t : ℝ), 0 ≤ t →
      EqOn (w : ℝ → H) w' (Icc 0 t) → S (x, w) t = S (x, w') t)

private noncomputable def horizonIndex (t : ℝ) : ℕ := ⌈max t 0⌉₊

private theorem lt_horizonIndex (t : ℝ) : max t 0 < (horizonIndex t : ℝ) + 1 :=
  (Nat.le_ceil _).trans_lt (lt_add_one _)

/-- Patch the finite-horizon maps by uniqueness. Each evaluation of the
patched map is an evaluation from a fixed finite horizon. -/
theorem ExistsCausalNormalMap.global {K : Set H} [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (h : ExistsCausalNormalMap K) :
    ExistsGlobalCausalNormalMap K := by
  classical
  let P := K × C(ℝ, H)
  let T (n : ℕ) : ℝ := (n : ℝ) + 1
  have hT (n : ℕ) : 0 < T n := by dsimp [T]; positivity
  choose S hmeas hsol hcausal using fun n : ℕ => h (T n) (hT n)
  have hx (n : ℕ) (p : P) := hsol n p.1 p.2
  let D (n : ℕ) (p : P) := (hx n p).choose
  have hD (n : ℕ) (p : P) : IsNormalSolution K p.1.val p.2 (D n p) (T n) :=
    (hx n p).choose_spec.1
  have hS (n : ℕ) (p : P) (t : Icc (0 : ℝ) (T n)) :
      S n p t = (position p.1.val p.2 (D n p) t.val, D n p t.val) :=
    (hx n p).choose_spec.2 t
  let clip (t : ℝ) : ℝ := max t 0
  let τ (t : ℝ) : Icc (0 : ℝ) (T (horizonIndex t)) :=
    ⟨clip t, le_max_right _ _, (lt_horizonIndex t).le⟩
  let G (p : P) (t : ℝ) := S (horizonIndex t) p (τ t)
  have he (p : P) (n : ℕ) (t : ℝ) (ht : clip t ≤ T n) :
      G p t = (position p.1.val p.2 (D n p) (clip t), D n p (clip t)) := by
    have heq : D (horizonIndex t) p (clip t) = D n p (clip t) :=
      (hD (horizonIndex t) p).eqOn (hD n p)
        ⟨le_max_right _ _, le_min (lt_horizonIndex t).le ht⟩
    change S (horizonIndex t) p (τ t) = _
    rw [hS]
    simp only [τ, position, heq]
  have hG (p : P) : Continuous (G p) := by
    rw [continuous_iff_continuousAt]
    intro t
    let n := horizonIndex t
    have ht : clip t < T n := lt_horizonIndex t
    have hclip : Continuous clip := continuous_id.max continuous_const
    have hnear : ∀ᶠ u in 𝓝 t, clip u ≤ T n := hclip.continuousAt.eventually_le_const ht
    let F (u : ℝ) := (position p.1.val p.2 (D n p) (clip u), D n p (clip u))
    have hlocal : ContinuousWithinAt F {u | clip u ≤ T n} t := by
      have hm : MapsTo clip {u | clip u ≤ T n} (Icc 0 (T n)) :=
        fun u hu => ⟨le_max_right _ _, hu⟩
      have hc := (hD n p).1.comp hclip.continuousOn hm
      have hpos : ContinuousOn (fun u => position p.1.val p.2 (D n p) (clip u))
          {u | clip u ≤ T n} :=
        (continuousOn_const.add ((p.2.continuous.comp hclip).continuousOn.sub
          continuousOn_const)).add hc
      exact (hpos t ht.le).prodMk (hc t ht.le)
    exact (hlocal.continuousAt hnear).congr_of_eventuallyEq (hnear.mono fun u hu => he p n u hu)
  let Sglobal (p : P) : C(ℝ, H × H) := ⟨G p, hG p⟩
  have hfinite (p : P) (U : ℝ) (hU : 0 ≤ U) :
      IsNormalSolution K p.1.val p.2 (fun t => (G p t).2) U := by
    have hU' : U ≤ T (horizonIndex U) := (lt_horizonIndex U).le.trans' (le_max_left _ _)
    obtain h := (hD (horizonIndex U) p).restrict hU'
    have hEq : EqOn (fun t => (G p t).2) (D (horizonIndex U) p) (Icc 0 U) := by
      intro t ht
      have hclip : clip t = t := max_eq_left ht.1
      have hEt := he p (horizonIndex U) t (hclip.symm ▸ ht.2.trans hU')
      exact congrArg Prod.snd hEt |>.trans (congrArg (D (horizonIndex U) p) hclip)
    have hpEq : EqOn (position p.1.val p.2 (fun t => (G p t).2))
        (position p.1.val p.2 (D (horizonIndex U) p)) (Icc 0 U) :=
      fun t ht => by simp only [position, hEq ht]
    refine ⟨h.1.congr hEq, ?_, (hEq ⟨le_rfl, hU⟩).trans h.2.2.1,
      fun t ht => hpEq ht ▸ h.2.2.2.1 ht, ?_⟩
    · rw [BoundedVariationOn, eVariationOn.eq_of_eqOn hEq]
      exact h.2.1
    · intro ε hε
      obtain ⟨δ, hδ, htest⟩ := h.2.2.2.2 ε hε
      refine ⟨δ, hδ, ?_⟩
      intro p' y n hp' hmem hy hm
      simpa only [normalSum, hpEq (hmem _), hEq (hmem _)] using
        htest p' y n hp' hmem hy hm
  refine ⟨Sglobal, ?_, ?_, ?_⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval (τ t)).comp (hmeas (horizonIndex t))
  · intro x w
    refine ⟨hfinite (x, w), ?_⟩
    intro t
    let n := horizonIndex t
    have h₁ := he (x, w) n t (lt_horizonIndex t).le
    have h₂ : (G (x, w) (max t 0)).2 = D n (x, w) (max t 0) := by
      have hh := he (x, w) n (max t 0) (by simpa [clip] using (lt_horizonIndex t).le)
      simpa only [clip, max_eq_left (le_max_right t 0)] using congrArg Prod.snd hh
    apply h₁.trans
    change (position x.val w (D n (x, w)) (max t 0), D n (x, w) (max t 0)) =
      (position x.val w (fun u => (G (x, w) u).2) (max t 0), (G (x, w) (max t 0)).2)
    rw [position, position, h₂]
  · intro x w w' t ht hprefix
    have hclip : clip t = t := max_eq_left ht
    exact hcausal (horizonIndex t) x w w' (τ t) (by simpa only [τ, hclip] using hprefix)

noncomputable def scaledDyadicTime (t : ℝ) (n j : ℕ) : ℝ :=
  t * dyadicTime n j

private theorem scaledDyadicTime_mem {t : ℝ} (ht : 0 ≤ t) {n j : ℕ} (hj : j ≤ 2 ^ n) :
    scaledDyadicTime t n j ∈ Icc 0 t := by
  have h := dyadic_time_mem hj
  exact ⟨mul_nonneg ht h.1, by simpa only [scaledDyadicTime, mul_one] using mul_le_mul_of_nonneg_left h.2 ht⟩

private theorem dyadic_sample_tendsto {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => dyadicTime n (dyadicLeft n u)) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (dyadic_mesh_tendsto.eventually_lt_const hε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h₀, hlt⟩ := dyadic_left_error (m := n) hu
  rw [dist_comm, Real.dist_eq, abs_of_nonneg h₀]
  exact hlt.trans (hN n hn)

omit [InnerProductSpace ℝ H] in
/-- For a continuous path the total variation is the supremum of the
partition sums along the scaled dyadic grids. -/
theorem eVariationOn_eq_iSup_dyadic {D : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hD : ContinuousOn D (Icc 0 t)) :
    eVariationOn D (Icc 0 t) = ⨆ n : ℕ,
      ∑ j ∈ Finset.range (2 ^ n), edist (D (scaledDyadicTime t n j))
        (D (scaledDyadicTime t n (j + 1))) := by
  have hmono (n : ℕ) : Monotone (scaledDyadicTime t n) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (dyadicTime_mono n h) ht
  have he (n : ℕ) := eVariationOn.image_range_of_monotone D (hmono n) (2 ^ n)
  have hsub (n : ℕ) : scaledDyadicTime t n '' Iic (2 ^ n) ⊆ Icc 0 t := by
    rintro _ ⟨j, hj, rfl⟩
    exact scaledDyadicTime_mem ht hj
  apply le_antisymm _ (iSup_le fun n => (he n).symm.trans_le (eVariationOn.mono _ (hsub n)))
  rcases ht.eq_or_lt with rfl | ht'
  · simp [Icc_self, scaledDyadicTime]
  unfold eVariationOn
  refine iSup_le ?_
  rintro ⟨k, p, hpmono, hpmem⟩
  let q (n j : ℕ) := dyadicLeft n (p j / t)
  have hq (n j : ℕ) : q n j ≤ 2 ^ n := dyadic_left_le
    ⟨div_nonneg (hpmem j).1 ht, (div_le_iff₀ ht').mpr (by simpa only [one_mul] using (hpmem j).2)⟩
  have hqmono (n : ℕ) : Monotone (q n) :=
    fun _ _ h => dyadicLeft_mono n (div_le_div_of_nonneg_right (hpmono h) ht)
  have hsample (j : ℕ) :
      Tendsto (fun n => D (scaledDyadicTime t n (q n j))) atTop (𝓝 (D (p j))) := by
    apply (hD (p j) (hpmem j)).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => scaledDyadicTime_mem ht (hq n j)⟩
    have he' : t * (p j / t) = p j := by rw [mul_comm, div_mul_cancel₀ _ ht'.ne']
    simpa only [scaledDyadicTime, he'] using
      (tendsto_const_nhds (x := t)).mul (dyadic_sample_tendsto (div_nonneg (hpmem j).1 ht))
  have hs : Tendsto
      (fun n => ∑ j ∈ Finset.range k,
        edist (D (scaledDyadicTime t n (q n (j + 1)))) (D (scaledDyadicTime t n (q n j))))
      atTop (𝓝 (∑ j ∈ Finset.range k, edist (D (p (j + 1))) (D (p j)))) :=
    tendsto_finsetSum _ fun j _ => (hsample (j + 1)).edist (hsample j)
  apply le_of_tendsto' hs
  intro n
  have hSn := eVariationOn.sum_le (f := D) (n := k) (s := scaledDyadicTime t n '' Iic (2 ^ n))
    ((hmono n).comp (hqmono n)) (fun j => ⟨q n j, hq n j, rfl⟩)
  refine (hSn.trans_eq (he n)).trans ?_
  exact le_iSup (fun m : ℕ => ∑ j ∈ Finset.range (2 ^ m),
    edist (D (scaledDyadicTime t m j)) (D (scaledDyadicTime t m (j + 1)))) n

/-- Cumulative variation extended constantly by zero on negative times. -/
noncomputable def variationClock (D : ℝ → H) (t : ℝ) : ℝ :=
  (eVariationOn D (Icc 0 (max t 0))).toReal

omit [InnerProductSpace ℝ H] in
theorem variationClock_measurable {P : Type*} [MeasurableSpace P] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {D : P → ℝ → H}
    (hm : Measurable (fun p : P × ℝ => D p.1 p.2))
    (hc : ∀ p, ContinuousOn (D p) (Ici 0)) :
    Measurable (fun p : P × ℝ => variationClock (D p.1) p.2) := by
  simp only [variationClock]
  have he (p : P × ℝ) := eVariationOn_eq_iSup_dyadic (le_max_right p.2 0)
    ((hc p.1).mono Icc_subset_Ici_self)
  simp_rw [he]
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iSup
  intro n
  apply Finset.measurable_fun_sum
  intro j _
  have ht (i : ℕ) : Measurable fun p : P × ℝ => scaledDyadicTime (max p.2 0) n i :=
    (measurable_snd.max measurable_const).mul_const _
  exact (hm.comp (measurable_fst.prodMk (ht j))).edist
    (hm.comp (measurable_fst.prodMk (ht (j + 1))))

omit [InnerProductSpace ℝ H] in
theorem variationClock_congr {D E : ℝ → H} {t : ℝ}
    (h : EqOn D E (Icc 0 (max t 0))) : variationClock D t = variationClock E t := by
  unfold variationClock
  rw [eVariationOn.eq_of_eqOn h]

omit [InnerProductSpace ℝ H] in
theorem variationClock_mono {D : ℝ → H}
    (hD : ∀ T ≥ 0, BoundedVariationOn D (Icc 0 T)) : Monotone (variationClock D) := by
  intro a b hab
  exact ENNReal.toReal_mono (hD _ (le_max_right b 0)) <|
    eVariationOn.mono D (Icc_subset_Icc_right (max_le_max_right _ hab))

omit [InnerProductSpace ℝ H] in
theorem variationClock_zero (D : ℝ → H) : variationClock D 0 = 0 := by
  simp [variationClock, Icc_self]

omit [InnerProductSpace ℝ H] in
private theorem clippedPath_bv {D : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hD : BoundedVariationOn D (Icc 0 T)) :
    BoundedVariationOn (fun t => D (projIcc 0 T hT t).val) univ := by
  let clip (t : ℝ) := (projIcc 0 T hT t).val
  have hm : Monotone clip := fun _ _ hst => monotone_projIcc hT hst
  have hclip : MapsTo clip univ (Icc 0 T) := fun t _ => (projIcc 0 T hT t).property
  simpa only [sub_zero] using boundedVariation_comp_sub hD (hm.monotoneOn univ) hclip 0

omit [InnerProductSpace ℝ H] in
private theorem clippedPath_continuous {D : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hD : ContinuousOn D (Icc 0 T)) :
    Continuous (fun t => D (projIcc 0 T hT t).val) :=
  (continuousOn_iff_continuous_domRestrict.mp hD).comp continuous_projIcc

omit [InnerProductSpace ℝ H] in
private theorem variationClock_eq_clipped {D : ℝ → H} {T t : ℝ} (hT : 0 ≤ T) (ht : t ≤ T) :
    variationClock D t =
      variationOnFromTo (fun u => D (projIcc 0 T hT u).val) univ 0 t := by
  by_cases ht₀ : 0 ≤ t
  · rw [variationClock, max_eq_left ht₀, variationOnFromTo.eq_of_le _ _ ht₀, univ_inter]
    congr 1
    exact eVariationOn.eq_of_eqOn fun u hu =>
      congrArg D (congrArg Subtype.val (projIcc_of_mem hT ⟨hu.1, hu.2.trans ht⟩)).symm
  · rw [variationClock, max_eq_right (le_of_not_ge ht₀), Icc_self,
      variationOnFromTo.eq_of_ge _ _ (le_of_not_ge ht₀), univ_inter]
    have hzero : eVariationOn (fun u => D (projIcc 0 T hT u).val) (Icc t 0) = 0 := by
      rw [eVariationOn.eq_zero_iff]
      intro x hx y hy
      simp only [projIcc_of_le_left hT hx.2, projIcc_of_le_left hT hy.2, edist_self]
    simp [hzero]

omit [InnerProductSpace ℝ H] in
theorem variationClock_continuous {D : ℝ → H}
    (hD : ContinuousOn D (Ici 0))
    (hb : ∀ T ≥ 0, BoundedVariationOn D (Icc 0 T)) : Continuous (variationClock D) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := max t 0 + 1
  have hT : 0 ≤ T := add_nonneg (le_max_right _ _) zero_le_one
  have ht : t < T := (le_max_left _ _).trans_lt (lt_add_one _)
  have hF := clippedPath_bv hT (hb T hT)
  have hc := clippedPath_continuous hT (hD.mono Icc_subset_Ici_self)
  have h := (hF.continuousAt_variationOnFromTo_iff 0 t).mpr hc.continuousAt
  apply h.congr_of_eventuallyEq
  filter_upwards [Iic_mem_nhds ht] with u hu
  exact variationClock_eq_clipped hT hu

omit [InnerProductSpace ℝ H] in
theorem variationClock_sub {D : ℝ → H}
    (hb : ∀ T ≥ 0, BoundedVariationOn D (Icc 0 T)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    variationClock D t - variationClock D s = (eVariationOn D (Icc s t)).toReal := by
  have ht := hs.trans hst
  have h₁ : BoundedVariationOn D (Icc 0 s) := hb s hs
  have h₂ : BoundedVariationOn D (Icc s t) := (hb t ht).mono (Icc_subset_Icc_left hs)
  have h := eVariationOn.Icc_add_Icc D (s := univ) hs hst trivial
  simp only [univ_inter] at h
  rw [variationClock, variationClock, max_eq_left ht, max_eq_left hs, ← h,
    ENNReal.toReal_add h₁ h₂, add_sub_cancel_left]

omit [InnerProductSpace ℝ H] in
/-- The cumulative variation as a continuous Stieltjes function. -/
noncomputable def stieltjesClock (D : ℝ → H) (hD : ContinuousOn D (Ici 0))
    (hb : ∀ T ≥ 0, BoundedVariationOn D (Icc 0 T)) : StieltjesFunction ℝ :=
  ⟨variationClock D, variationClock_mono hb, fun _ =>
    (variationClock_continuous hD hb).continuousAt.continuousWithinAt⟩

omit [InnerProductSpace ℝ H] in
theorem stieltjesClock_measure_Ioc {D : ℝ → H} (hD : ContinuousOn D (Ici 0))
    (hb : ∀ T ≥ 0, BoundedVariationOn D (Icc 0 T)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (stieltjesClock D hD hb).measure (Ioc s t) = eVariationOn D (Icc s t) := by
  have ht := hs.trans hst
  rw [StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (variationClock D t - variationClock D s) = _
  rw [variationClock_sub hb hs hst, ENNReal.ofReal_toReal ((hb t ht).mono (Icc_subset_Icc_left hs))]

omit [InnerProductSpace ℝ H] in
/-- The variation of the correction measure on a finite horizon agrees
with the Stieltjes clock on subintervals of that horizon. -/
theorem local_clock_vectorMeasure [CompleteSpace H] {D : ℝ → H} (hD : ContinuousOn D (Ici 0))
    (hb : ∀ T ≥ 0, BoundedVariationOn D (Icc 0 T)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ μ : VectorMeasure ℝ H, IsFiniteMeasure μ.variation ∧
      (∀ t, μ.variation {t} = 0) ∧
      (∀ s t, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → μ (Ioc s t) = D t - D s) ∧
      ∀ s t, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
        μ.variation (Ioc s t) = (stieltjesClock D hD hb).measure (Ioc s t) := by
  let F (u : ℝ) := D (projIcc 0 T hT u).val
  have hv : BoundedVariationOn F univ := clippedPath_bv hT (hb T hT)
  have hc : Continuous F := clippedPath_continuous hT (hD.mono Icc_subset_Ici_self)
  have he : EqOn F D (Icc 0 T) := fun u hu => by simp only [F, projIcc_of_mem hT hu]
  have hright : F.rightLim = F := funext fun t => hc.continuousAt.continuousWithinAt.rightLim_eq
  refine ⟨hv.vectorMeasure, inferInstance, ?_, ?_, ?_⟩
  · intro t
    rw [hv.variation_vectorMeasure_singleton, hright,
      hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self, eNorm_zero]
  · intro s t hs ht hst
    rw [hv.vectorMeasure_Ioc hst, hright, he hs, he ht]
  · intro s t hs ht hst
    rw [hv.variation_vectorMeasure_Ioc, hright,
      eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt hc.continuousAt.continuousWithinAt,
      eVariationOn.eq_of_eqOn (he.mono (Icc_subset_Icc hs.1 ht.2)),
      stieltjesClock_measure_Ioc hD hb hs.1 hst]

/-- A global measurable path map with its canonical continuous variation clock. -/
structure GlobalNormalMap (K : Set H) [MeasurableSpace H] where
  path : K × C(ℝ, H) → C(ℝ, H × H)
  clock : K × C(ℝ, H) → StieltjesFunction ℝ
  measurable_path : Measurable path
  measurable_clock : Measurable fun p : (K × C(ℝ, H)) × ℝ => clock p.1 p.2
  normal : ∀ (x : K) (w : C(ℝ, H)) T, 0 ≤ T →
    IsNormalSolution K x.val w (fun t => (path (x, w) t).2) T
  position_eq : ∀ (x : K) (w : C(ℝ, H)) t, 0 ≤ t →
    (path (x, w) t).1 = position x.val w (fun u => (path (x, w) u).2) t
  clock_eq : ∀ p t, clock p t = variationClock (fun u => (path p u).2) t
  continuous_clock : ∀ p, Continuous (clock p)
  causal : ∀ (x : K) (w w' : C(ℝ, H)) t, 0 ≤ t →
    EqOn (w : ℝ → H) w' (Icc 0 t) → path (x, w) t = path (x, w') t ∧
    clock (x, w) t = clock (x, w') t

/-- The jointly measurable clock is obtained from the patched correction path,
and it is causal because variation at time `t` uses only its restriction to `[0,t]`. -/
theorem ExistsGlobalCausalNormalMap.with_clock {K : Set H} [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (h : ExistsGlobalCausalNormalMap K) :
    Nonempty (GlobalNormalMap K) := by
  obtain ⟨S, hmeas, hsol, hcausal⟩ := h
  let D (p : K × C(ℝ, H)) (t : ℝ) := (S p t).2
  have hc (p : K × C(ℝ, H)) : Continuous (D p) := (S p).continuous.snd
  have hb (p : K × C(ℝ, H)) (T : ℝ) (hT : 0 ≤ T) :
      BoundedVariationOn (D p) (Icc 0 T) := (hsol p.1 p.2).1 T hT |>.2.1
  have hm : Measurable (fun p : (K × C(ℝ, H)) × ℝ => D p.1 p.2) :=
    measurable_snd.comp (continuous_eval.measurable.comp ((hmeas.comp measurable_fst).prodMk
      measurable_snd))
  let C (p : K × C(ℝ, H)) := stieltjesClock (D p) (hc p).continuousOn (hb p)
  refine ⟨⟨S, C, hmeas, variationClock_measurable hm (fun p => (hc p).continuousOn),
    fun x w => (hsol x w).1, ?_, fun _ _ => rfl,
    fun p => variationClock_continuous (hc p).continuousOn (hb p), ?_⟩⟩
  · intro x w t ht
    exact congrArg Prod.fst ((hsol x w).2 t) |>.trans (by rw [max_eq_left ht])
  · intro x w w' t ht hw
    refine ⟨hcausal x w w' t ht hw, ?_⟩
    apply variationClock_congr
    rw [max_eq_left ht]
    intro u hu
    exact congrArg Prod.snd (hcausal x w w' u hu.1 (hw.mono (Icc_subset_Icc_right hu.2)))

/-- The shifted input used to restart the map. -/
noncomputable def shiftDriver (w : C(ℝ, H)) (u : ℝ) : C(ℝ, H) :=
  ⟨fun t => w (u + t) - w u,
    (w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

theorem GlobalNormalMap.inside {K : Set H} [MeasurableSpace H] (S : GlobalNormalMap K)
    (x : K) (w : C(ℝ, H)) {t : ℝ} (ht : 0 ≤ t) : (S.path (x, w) t).1 ∈ K := by
  rw [S.position_eq x w t ht]
  exact (S.normal x w t ht).2.2.2.1 ⟨ht, le_rfl⟩

/-- Restart preserves the reflected position and subtracts the clock's
accumulated value at the time of restart. -/
theorem GlobalNormalMap.restart {K : Set H} [MeasurableSpace H] (S : GlobalNormalMap K)
    (x : K) (w : C(ℝ, H)) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    let y : K := ⟨(S.path (x, w) u).1, S.inside x w hu⟩
    (S.path (y, shiftDriver w u) t).1 = (S.path (x, w) (u + t)).1 ∧
      S.clock (y, shiftDriver w u) t = S.clock (x, w) (u + t) - S.clock (x, w) u := by
  let y : K := ⟨(S.path (x, w) u).1, S.inside x w hu⟩
  let D (s : ℝ) := (S.path (x, w) s).2
  let E (s : ℝ) := (S.path (y, shiftDriver w u) s).2
  have hstart : y.val = position x.val w D u := S.position_eq x w u hu
  have hD := S.normal x w (u + t) (add_nonneg hu ht)
  have hshift : IsNormalSolution K y.val (shiftDriver w u) (fun s => D (u + s) - D u) t := by
    rw [hstart]
    exact hD.restart hu le_rfl
  have he : EqOn E (fun s => D (u + s) - D u) (Icc 0 t) := by
    simpa only [min_self] using (S.normal y (shiftDriver w u) t ht).eqOn hshift
  constructor
  · rw [S.position_eq y _ t ht, S.position_eq x _ _ (add_nonneg hu ht)]
    change position y.val (shiftDriver w u) E t = position x.val w D (u + t)
    rw [hstart, position, he ⟨ht, le_rfl⟩]
    simp only [shiftDriver, ContinuousMap.coe_mk, add_zero, position]
    abel
  · rw [S.clock_eq, S.clock_eq, S.clock_eq,
      variationClock_sub (fun T hT => (S.normal x w T hT).2.1) hu (le_add_of_nonneg_right ht)]
    change variationClock E t = _
    rw [variationClock, max_eq_left ht, eVariationOn.eq_of_eqOn he]
    congr 1
    have hφ : MonotoneOn (fun s : ℝ => u + s) (Icc 0 t) :=
      fun _ _ _ _ h => add_le_add le_rfl h
    have himage : (fun s : ℝ => u + s) '' Icc 0 t = Icc u (u + t) := by
      ext z
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨le_add_of_nonneg_right hs.1, add_le_add le_rfl hs.2⟩
      · intro hz
        refine ⟨z - u, ⟨sub_nonneg.mpr hz.1, ?_⟩, by ring⟩
        linarith only [hz.2]
    change eVariationOn (fun s => D (u + s) - D u) (Icc 0 t) = _
    have htrans : eVariationOn (fun s => D (u + s) - D u) (Icc 0 t) =
        eVariationOn (D ∘ fun s : ℝ => u + s) (Icc 0 t) := by
      unfold eVariationOn
      congr 1 with p
      exact Finset.sum_congr rfl (fun _ _ => by
        simp only [edist_dist, dist_eq_norm, Function.comp_apply, sub_sub_sub_cancel_right])
    rw [htrans, eVariationOn.comp_eq_of_monotoneOn _ _ hφ, himage]

theorem globalNormalMap_relativeBody {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    Nonempty (GlobalNormalMap (relativeBody k a)) :=
  (existsCausalNormalMap_relativeBody hk ha).global.with_clock

private theorem restrict_clockMeasure_eq {μ ν : Measure ℝ} {T : ℝ}
    [IsFiniteMeasure μ] (h : ∀ s t, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
      μ (Ioc s t) = ν (Ioc s t)) :
    μ.restrict (Ioc 0 T) = ν.restrict (Ioc 0 T) := by
  apply Measure.ext_of_Iic
  intro t
  simp only [Measure.restrict_apply measurableSet_Iic]
  have he : Iic t ∩ Ioc (0 : ℝ) T = Ioc 0 (min t T) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [he]
  by_cases hh : 0 ≤ min t T
  · exact h _ _ ⟨le_rfl, hh.trans (min_le_right _ _)⟩ ⟨hh, min_le_right _ _⟩ hh
  · simp only [Ioc_eq_empty (fun h => hh h.le), measure_empty]

/-- Finite-horizon inward density data measured by the global clock. -/
theorem GlobalNormalMap.local_density [CompleteSpace H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] {K : Set H} (hK : IsCompact K) (S : GlobalNormalMap K)
    (x : K) (w : C(ℝ, H)) {T : ℝ} (hT : 0 ≤ T) :
    let D := fun t => (S.path (x, w) t).2
    let C := S.clock (x, w)
    ∃ v : ℝ → H, Integrable v (C.measure.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc 0 T, (∫ s, v s ∂C.measure.restrict (Ioc 0 t)) = D t) ∧
      ∀ᵐ t ∂C.measure.restrict (Ioc 0 T),
        ‖v t‖ = 1 ∧ Inward K (position x.val w D t) (v t) := by
  let D (t : ℝ) := (S.path (x, w) t).2
  let C := S.clock (x, w)
  have hD : ContinuousOn D (Ici 0) := (S.path (x, w)).continuous.snd.continuousOn
  have hb (t : ℝ) (ht : 0 ≤ t) : BoundedVariationOn D (Icc 0 t) :=
    (S.normal x w t ht).2.1
  have hC : stieltjesClock D hD hb = C := by
    ext t
    exact (S.clock_eq (x, w) t).symm
  obtain ⟨μ, hfin, hatom, hμ, hvar⟩ := local_clock_vectorMeasure hD hb hT
  rw [hC] at hvar
  let : IsFiniteMeasure μ.variation := hfin
  have hmeasure := restrict_clockMeasure_eq hvar
  obtain ⟨v, hv, _, hprim, hnorm, hinward⟩ :=
    (S.normal x w T hT).inward_density_for_measure hK hT w.continuous.continuousOn μ hatom hμ
  have hv' : Integrable v (C.measure.restrict (Ioc 0 T)) := hmeasure ▸ hv.integrableOn
  refine ⟨v, hv', ?_, ?_⟩
  · intro t ht
    have he : μ.variation.restrict (Ioc 0 t) = C.measure.restrict (Ioc 0 t) :=
      restrict_clockMeasure_eq (fun s u hs hu hsu =>
        hvar s u (Icc_subset_Icc_right ht.2 hs) (Icc_subset_Icc_right ht.2 hu) hsu)
    rw [← he]
    exact hprim t ht
  · rw [← hmeasure]
    filter_upwards [ae_restrict_of_ae hnorm,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hinward] with t hn hi
    exact ⟨hn, hi⟩

/-- The X1 construction supplies the global matrix interface used by the
reflection and cell-push module. -/
theorem reflectionNormalMap {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    Nonempty (Reflection.NormalMap k a) := by
  obtain ⟨S⟩ := globalNormalMap_relativeBody hk ha
  suffices hex : ∃ R : Reflection.NormalMap k a,
      ∀ (x : relativeBody k a) (w : Reflection.Driver k) (t : ℝ≥0),
        R.X (x.val, w) t = (S.path (x, Reflection.projectedDriver w) t).1 by
    obtain ⟨R, _⟩ := hex
    exact ⟨R⟩
  refine Reflection.normalMap_of_projected_paths hk ha S.path S.measurable_path
    (fun x w w' t ht he => (S.causal x w w' t ht he).1) ?_
  intro x w Y hY
  let W := Reflection.projectedDriver w
  let D (t : ℝ) : V k := (S.path (x, W) t).2
  let C := S.clock (x, W)
  have hY' (t : ℝ) (ht : 0 ≤ t) : Y t.toNNReal = (S.path (x, W) t).1 := by
    simpa only [Real.coe_toNNReal _ ht, W] using hY t.toNNReal
  have hinside (t : ℝ≥0) : Y t ∈ relativeBody k a := by
    rw [hY t]
    exact S.inside x W t.property
  have hinit : Y 0 = x.val := by
    have h := (S.normal x W 1 zero_le_one).2.2.1
    rw [hY 0]
    change (S.path (x, W) 0).1 = x.val
    rw [S.position_eq x W 0 le_rfl]
    simp only [position, sub_self, add_zero, h]
  have hcor (t : ℝ) (ht : 0 ≤ t) :
      Reflection.correction (x.val, w) Y t = (D t).val := by
    rw [Reflection.correction, hY' t ht, S.position_eq x W t ht]
    change (position x.val W D t).val - x.val.val - «Π» k (w t.toNNReal - w 0) = _
    simp only [position, Submodule.coe_add, Submodule.coe_sub, map_sub, W,
      Reflection.projectedDriver, ContinuousMap.coe_mk, Real.toNNReal_zero]
    abel
  have hC₀ (t : ℝ) (ht : t ≤ 0) : C t = C 0 := by
    rw [show C t = variationClock D t from S.clock_eq _ _,
      show C 0 = variationClock D 0 from S.clock_eq _ _]
    simp only [variationClock, max_eq_right ht, max_self]
  refine ⟨C, Reflection.NormalPath.of_local hinit hinside (S.continuous_clock _) hC₀ ?_, ?_⟩
  · intro T hT
    obtain ⟨v, hv, hp, hn⟩ := S.local_density (compact_relativeBody k a) x W hT
    refine ⟨v, hv, ?_, ?_⟩
    · intro t ht
      change (∫ s, v s ∂C.measure.restrict (Ioc 0 t)).val = Reflection.correction (x.val, w) Y t
      rw [hcor t ht.1, hp t ht]
    · filter_upwards [hn, ae_restrict_mem (μ := C.measure) (s := Ioc 0 T) measurableSet_Ioc]
        with t ht htmem
      refine ⟨ht.1, ?_⟩
      rw [hY' t htmem.1.le, S.position_eq x W t htmem.1.le]
      exact ht.2
  · intro t
    rw [show C t = variationClock D t from S.clock_eq _ _]
    by_cases ht : 0 ≤ t
    · have he : eVariationOn (Reflection.correction (x.val, w) Y) (Icc 0 t) =
          eVariationOn D (Icc 0 t) := by
        unfold eVariationOn
        congr 1 with p
        apply Finset.sum_congr rfl
        intro j _
        rw [hcor _ (p.2.property.2 (j + 1)).1, hcor _ (p.2.property.2 j).1]
        rfl
      rw [he, variationClock, max_eq_left ht]
    · simp [variationClock, max_eq_right (le_of_not_ge ht), Icc_eq_empty ht, Icc_self]

end BirkhoffMix.Skorokhod
