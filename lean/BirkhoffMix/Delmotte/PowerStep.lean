module
public import BirkhoffMix.Delmotte.Moser
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph
variable {V : Type*} {G : DelmotteGraph V}

/-- Both ranges of exponents have a supporting tangent at positive values. -/
theorem power_tangent {p x y : ℝ} (hp : p ≤ 0 ∨ 1 ≤ p) (hx : 0 < x) (hy : 0 < y) :
    p * x^(p-1) * (y-x) ≤ y^p - x^p := by
  have h : 1 + p * (y/x - 1) ≤ (y/x)^p := by
    rcases hp with h | h
    · have ht := Real.log_le_sub_one_of_pos (show 0 < y/x by positivity)
      rw [Real.rpow_def_of_pos (by positivity : 0 < y/x)]
      linarith only [mul_le_mul_of_nonpos_left ht h, Real.add_one_le_exp (Real.log (y/x) * p)]
    · simpa using one_add_mul_self_le_rpow_one_add
        (show -1 ≤ y/x - 1 by linarith [show 0 ≤ y/x by positivity]) h
  rw [Real.div_rpow hy.le hx.le, le_div_iff₀ (Real.rpow_pos_of_pos hx p)] at h
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp at h ⊢
  linarith

theorem ContinuousLocalSolution.power_subsolution {c : V} {r a b p : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution c r a b u)
    (hm : ∀ x ∈ G.ball c r, 0 < G.mass x)
    (hpos : ∀ t ∈ Set.Icc a b, ∀ x ∈ G.ball c (r+1), 0 < u t x)
    (hp : p ≤ 0 ∨ 1 ≤ p) :
    G.HeatSubsolution c r a b (fun t x ↦ (u t x)^p) := by
  intro t ht x hx
  have hx' := hpos t ht x (G.ball_mono (by linarith : r ≤ r+1) hx)
  refine ⟨(Real.rpow_pos_of_pos hx' p).le, _,
    (hu.2 t ht x hx).rpow_const (Or.inl hx'.ne'), ?_⟩
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (hm x hx).ne',
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have h := power_tangent hp hx' (hpos t ht y (G.neighbor_mem_ball_add_one hx hy))
  linarith only [mul_le_mul_of_nonneg_left h (G.weight_nonneg x y)]

/-- Forward Moser step for powers of a strictly positive solution.
Negative exponents apply the same estimate to inverse powers. -/
theorem power_moser {D P q R a b e L p : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) {o : V} (hR : 0 < R) (hab : a < b) (hbe : b ≤ e)
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R a e u)
    (hpos : ∀ t ∈ Set.Icc a e, ∀ x ∈ G.ball o (R+1), 0 < u t x)
    (hexp : p ≤ 0 ∨ 1 ≤ p) (φ : V → ℝ)
    (hφ : ∀ x, φ x ≠ 0 → x ∈ G.ball o R ∧ G.neighbors x ⊆ G.ball o R)
    (hbound : ∀ x ∈ G.ball o R, φ x ^ 2 ≤ 1)
    (hL : ∀ x ∈ G.ball o R, ∀ y ∈ G.ball o R, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    let A := ((b-a)⁻¹ + L^2) * ∫ z in a..e, ∑ x ∈ G.ball o R, G.mass x * (u z x ^ p)^2
    (∫ t in b..e, ∑ x ∈ G.ball o R, G.mass x * ((φ x * u t x ^ p)^2)^(1+q)) ≤
      (4*D*A / G.volume o R)^q * ((e-b) + 32*P*D^6*R^2) * A :=
  G.subsolution_moser h hD hp hP hl hq hd hR hab hbe
    (hu.power_subsolution (fun x _ ↦ G.mass_pos (hl x)) hpos hexp) φ hφ hbound hL

end BirkhoffMix.DelmotteGraph
