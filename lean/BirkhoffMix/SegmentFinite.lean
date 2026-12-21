module
public import BirkhoffMix.Walk
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
namespace BirkhoffMix.SegmentFinite
open Real Filter Finset
open scoped Classical Topology
variable {n : ℕ}

def pos (x : Table 2 n) := x.entry 0 0

theorem bounds (x : Table 2 n) : 0 ≤ pos x ∧ pos x ≤ n :=
  ⟨x.nonneg 0 0, x.le 0 0⟩

theorem entry (x : Table 2 n) (i j : Fin 2) :
    x.entry i j = if i = j then pos x else (n:ℤ) - pos x := by
  have r := x.row 0
  have s := x.row 1
  have c := x.col 0
  simp only [Fin.sum_univ_two] at r s c
  unfold pos
  fin_cases i <;> fin_cases j <;> simp <;> omega

def table (i : Fin (n+1)) : Table 2 n where
  entry a b := if a = b then i.val else (n:ℤ) - i.val
  nonneg a b := by split <;> omega
  row a := by fin_cases a <;> simp [Fin.sum_univ_two]
  col b := by fin_cases b <;> simp [Fin.sum_univ_two]

@[simp] theorem pos_table (i : Fin (n+1)) : pos (table i) = i.val := rfl

theorem pos_injective : Function.Injective (pos (n := n)) := by
  intro x y h
  ext i j
  rw [entry x, entry y, h]

def index : Table 2 n ≃ Fin (n+1) where
  toFun x := ⟨(pos x).toNat, by have := bounds x; omega⟩
  invFun := table
  left_inv x := pos_injective (by rw [pos_table]; exact Int.toNat_of_nonneg (bounds x).1)
  right_inv i := by ext; simp

theorem adjacent (x y : Table 2 n) :
    Move x y ↔ pos y = pos x + 1 ∨ pos y = pos x - 1 := by
  constructor
  · intro h
    rcases move_two h with h | h <;> simp [pos, h, rect, line, sub_eq_add_neg]
  · rintro (h|h)
    · apply move_rect (i := 0) (j := 1) (l := 0) (m := 1) (by decide) (by decide)
      funext a b
      simp only [Pi.add_apply, entry y, entry x, h]
      fin_cases a <;> fin_cases b <;> simp [rect,line] <;> omega
    · apply move_rect (i := 0) (j := 1) (l := 1) (m := 0) (by decide) (by decide)
      funext a b
      simp only [Pi.add_apply, entry y, entry x, h]
      fin_cases a <;> fin_cases b <;> simp [rect,line] <;> omega

private theorem one_step (x : Table 2 n) (g : ℤ → ℝ) (z : ℤ)
    (h : z < 0 ∨ (n:ℤ) < z → g z = g (pos x)) :
    (∑ y : Table 2 n, if pos y = z then (g (pos y) - g (pos x))/4 else 0) =
      (g z - g (pos x))/4 := by
  by_cases hz : z < 0 ∨ (n:ℤ) < z
  · have hn (y : Table 2 n) : pos y ≠ z := by have := bounds y; omega
    simp [hn, h hz]
  let i : Fin (n+1) := ⟨z.toNat, by omega⟩
  have hi : pos (table i) = z := Int.toNat_of_nonneg (by omega)
  rw [sum_eq_single (table i)]
  · simp [hi]
  · intro y _ hy
    exact ite_eq_right (fun he => hy (pos_injective (he.trans hi.symm)))
  · simp

/-- Hold the endpoint value at either missing neighbor. -/
theorem apply_K (g : ℤ → ℝ) (hl : g (-1) = g 0) (hr : g (n+1) = g n)
    (x : Table 2 n) :
    (K 2 n).mulVec (fun y => g (pos y)) x =
      (g (pos x - 1) + 2 * g (pos x) + g (pos x + 1)) / 4 := by
  have hb := bounds x
  have hp := one_step x g (pos x + 1) (by
    intro h; rw [show pos x = n by omega]; exact hr)
  have hm := one_step x g (pos x - 1) (by
    intro h; rw [show pos x = 0 by omega]; exact hl)
  have he (y : Table 2 n) : K 2 n x y * g (pos y) =
      K 2 n x y * g (pos x) +
      (if pos y = pos x + 1 then (g (pos y) - g (pos x))/4 else 0) +
      (if pos y = pos x - 1 then (g (pos y) - g (pos x))/4 else 0) := by
    by_cases h : Move x y
    · rw [K_move h, p_formula]
      rcases (adjacent x y).mp h with a|a
      · have b : pos y ≠ pos x - 1 := by omega
        rw [ite_eq_left a, ite_eq_right b]
        norm_num
        ring
      · have b : pos y ≠ pos x + 1 := by omega
        rw [ite_eq_left a, ite_eq_right b]
        norm_num
        ring
    · have a := mt (adjacent x y).mpr h
      push Not at a
      simp only [ite_eq_right a.1, ite_eq_right a.2, add_zero]
      by_cases hxy : x = y
      · subst y; rfl
      · simp [K, hxy, h]
  simp only [Matrix.mulVec, dotProduct, he, sum_add_distrib, ← sum_mul, K_sum, hp, hm]
  ring

def angle (j : Fin (n+1)) : ℝ := j.val * π / (2 * ((n:ℝ)+1))
def value (j : Fin (n+1)) : ℝ := cos (angle j) ^ 2
def mode (j : Fin (n+1)) (z : ℤ) := cos ((2 * (z:ℝ) + 1) * angle j)
def vector (j : Fin (n+1)) (x : Table 2 n) := mode j (pos x)

theorem angle_bounds (j : Fin (n+1)) : 0 ≤ angle j ∧ angle j < π / 2 := by
  unfold angle
  have hj : (j.val : ℝ) < (n:ℝ)+1 := by exact_mod_cast j.isLt
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hj pi_pos]

theorem cos_pos (j : Fin (n+1)) : 0 < cos (angle j) :=
  cos_pos_of_mem_Ioo ⟨by linarith [(angle_bounds j).1, pi_pos], (angle_bounds j).2⟩

theorem decreasing : StrictAnti (value (n := n)) := by
  intro i j hij
  have h : angle i < angle j := by
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show i.val < j.val from hij)) pi_pos
  have hmem (l : Fin (n+1)) : angle l ∈ Set.Icc 0 π :=
    ⟨(angle_bounds l).1, by linarith [(angle_bounds l).2, pi_pos]⟩
  have hlt := strictAntiOn_cos (hmem i) (hmem j) h
  unfold value
  nlinarith [cos_pos j]

theorem left (j : Fin (n+1)) : mode j (-1) = mode j 0 := by norm_num [mode]

theorem right (j : Fin (n+1)) : mode j (n+1) = mode j n := by
  have h : 2 * ((n:ℝ)+1) * angle j = j.val * π := by
    unfold angle
    field_simp
  unfold mode
  push_cast
  rw [show (2 * ((n:ℝ)+1) + 1) * angle j = j.val * π + angle j by rw [← h]; ring,
    show (2 * (n:ℝ) + 1) * angle j = j.val * π - angle j by rw [← h]; ring,
    cos_add, cos_sub, sin_nat_mul_pi]
  ring

theorem recurrence (j : Fin (n+1)) (z : ℤ) :
    (mode j (z-1) + 2 * mode j z + mode j (z+1)) / 4 = value j * mode j z := by
  unfold mode value
  push_cast
  rw [show (2*((z:ℝ)-1)+1)*angle j = (2*(z:ℝ)+1)*angle j - 2*angle j by ring,
    show (2*((z:ℝ)+1)+1)*angle j = (2*(z:ℝ)+1)*angle j + 2*angle j by ring,
    cos_sub, cos_add, cos_two_mul]
  ring

theorem vector_ne (j : Fin (n+1)) : vector j ≠ 0 := by
  intro h
  have he := congrFun h (table 0)
  exact (cos_pos j).ne' (by simpa [vector, mode] using he)

theorem eigenvector (j : Fin (n+1)) :
    Module.End.HasEigenvector (K 2 n).toLin' (value j) (vector j) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, vector_ne j⟩
  ext x
  rw [Matrix.toLin'_apply]
  exact (apply_K (mode j) (left j) (right j) x).trans (recurrence j (pos x))

theorem independent (n : ℕ) : LinearIndependent ℝ (vector (n := n)) :=
  Module.End.eigenvectors_linearIndependent' _ _ decreasing.injective _ eigenvector

theorem complete (n : ℕ) :
    Submodule.span ℝ (Set.range (vector (n := n))) = ⊤ := by
  apply (independent n).span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_pi, Fintype.card_congr (index (n := n))]

def finiteCosSq (n : ℕ) := Set.range (value (n := n))

theorem spectrum_K (n : ℕ) : spectrum ℝ (K 2 n) = finiteCosSq n := by
  ext μ
  rw [← AlgEquiv.spectrum_eq Matrix.toLinAlgEquiv' (K 2 n)]
  change μ ∈ spectrum ℝ (K 2 n).toLin' ↔ μ ∈ finiteCosSq n
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro he
    by_contra hn
    have hs : ⨆ v ∈ finiteCosSq n, Module.End.eigenspace (K 2 n).toLin' v = ⊤ := by
      rw [eq_top_iff, ← complete n, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact Submodule.mem_iSup_of_mem (value j)
        (Submodule.mem_iSup_of_mem (show value j ∈ finiteCosSq n from ⟨j,rfl⟩) (eigenvector j).1)
    have h := (Module.End.eigenspaces_iSupIndep (K 2 n).toLin').disjoint_biSup hn
    rw [hs, disjoint_top] at h
    exact he h
  · rintro ⟨j,rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (eigenvector j)

@[simp] theorem value_zero (n : ℕ) : value (0 : Fin (n+1)) = 1 := by
  simp [value, angle]

def firstAngle (n : ℕ) := π / (2 * ((n:ℝ)+1))

/-- For positive margins this is the least nonzero spectral gap. -/
def gap (n : ℕ) := 1 - cos (firstAngle n)^2

theorem gap_least (hn : 0 < n) :
    IsLeast {d : ℝ | ∃ μ ∈ spectrum ℝ (K 2 n), μ ≠ 1 ∧ d = 1 - μ} (gap n) := by
  rw [spectrum_K]
  let j : Fin (n+1) := ⟨1, by omega⟩
  have hj : (0 : Fin (n+1)) < j := by change (0:ℕ) < 1; decide
  have hval : value j = cos (firstAngle n)^2 := by simp [j, value, angle, firstAngle]
  have hlt := decreasing hj
  rw [value_zero] at hlt
  refine ⟨⟨value j, ⟨j,rfl⟩, hlt.ne, by rw [hval]; rfl⟩, ?_⟩
  rintro d ⟨_,⟨i,rfl⟩,hi,rfl⟩
  have hne : i ≠ 0 := fun h => hi (h ▸ value_zero n)
  have hji : j ≤ i := by
    change 1 ≤ i.val
    exact Nat.one_le_iff_ne_zero.mpr (fun hi => hne (Fin.ext hi))
  unfold gap
  rw [← hval]
  exact sub_le_sub_left (decreasing.antitone hji) _

theorem gap_sin (n : ℕ) : gap n = sin (firstAngle n)^2 := by
  unfold gap
  linarith [sin_sq_add_cos_sq (firstAngle n)]

theorem gap_pos (hn : 0 < n) : 0 < gap n := by
  let j : Fin (n+1) := ⟨1, by omega⟩
  have h := decreasing (show (0 : Fin (n+1)) < j by change (0:ℕ) < 1; decide)
  rw [value_zero] at h
  simpa [gap, firstAngle, value, angle, j] using sub_pos.mpr h

theorem scaled_sin :
    Tendsto (fun n : ℕ => (n:ℝ) * sin (firstAngle n)) atTop (𝓝 (π/2)) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto firstAngle atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · convert h.const_mul (π/2) using 1
      · funext n; unfold firstAngle; field_simp
      · simp
    · exact ne_of_gt (by unfold firstAngle; positivity)
  have hb : Tendsto (fun n : ℕ => (n:ℝ) * firstAngle n) atTop (𝓝 (π/2)) := by
    convert (tendsto_const_nhds (x := (1:ℝ)) |>.sub h).const_mul (π/2) using 1
    · funext n
      unfold firstAngle
      field_simp
      ring
    · simp
  have hc := hb.mul (Real.tendsto_sin_div_nhdsNE_zero.comp ha)
  rw [mul_one] at hc
  refine hc.congr' (Eventually.of_forall fun n => ?_)
  have hn : 0 < firstAngle n := by unfold firstAngle; positivity
  change (n:ℝ) * firstAngle n * (sin (firstAngle n) / firstAngle n) = _
  field_simp

theorem inverse_gap_limit :
    Tendsto (fun n : ℕ => (gap n)⁻¹ / (n:ℝ)^2) atTop (𝓝 (4/π^2)) := by
  have h := (scaled_sin.pow 2).inv₀ (by positivity)
  rw [show ((π/2)^2)⁻¹ = 4/π^2 by field_simp; ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [gap_sin, mul_pow, mul_inv, div_eq_mul_inv, mul_comm]

end BirkhoffMix.SegmentFinite
