module
public import BirkhoffMix.Delmotte.Sobolev
public import BirkhoffMix.Delmotte.Contracts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

/-- Finite summation by parts. Only vertices with nonzero test function
need their entire row inside S. Edges are counted in both orientations. -/
theorem local_green (S : Finset V) (u f : V → ℝ)
    (hf : ∀ x ∈ S, f x ≠ 0 → G.neighbors x ⊆ S) :
    2 * (∑ x ∈ S, f x * ∑ y ∈ G.neighbors x, G.weight x y * (u y - u x)) =
      ∑ x ∈ S, ∑ y ∈ S, G.weight x y * ((u y - u x) * (f x - f y)) := by
  let A (x y : V) := f x * (G.weight x y * (u y - u x))
  have hrow (x : V) (hx : x ∈ S) :
      f x * (∑ y ∈ G.neighbors x, G.weight x y * (u y - u x)) = ∑ y ∈ S, A x y := by
    by_cases hz : f x = 0
    · simp [A, hz]
    rw [Finset.mul_sum]
    apply Finset.sum_subset (hf x hx hz)
    intro y _ hy
    have hw := le_antisymm (not_lt.mp (mt G.mem_neighbors.mpr hy)) (G.weight_nonneg x y)
    simp [hw]
  rw [Finset.sum_congr rfl hrow, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  unfold A
  rw [G.weight_symm y x]
  ring

/-- Exact spatial energy balance for the quadratic test. -/
theorem quadratic_balance (S : Finset V) (u φ : V → ℝ)
    (hφ : ∀ x ∈ S, φ x ≠ 0 → G.neighbors x ⊆ S) :
    2 * (∑ x ∈ S, (φ x ^ 2 * u x) * ∑ y ∈ G.neighbors x, G.weight x y * (u y - u x)) =
      ∑ x ∈ S, ∑ y ∈ S, G.weight x y *
        ((φ y - φ x)^2 * u x * u y - (φ y * u y - φ x * u x)^2) := by
  rw [G.local_green S u (fun x ↦ φ x ^ 2 * u x)
    (fun x hx hn ↦ hφ x hx fun hz ↦ hn (by simp [hz]))]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Local quadratic energy, including one-sided time endpoints. -/
theorem quadratic_deriv {c : V} {r s e t : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution c r s e u) (ht : t ∈ Set.Icc s e)
    (hm : ∀ x ∈ G.ball c r, 0 < G.mass x) (φ : V → ℝ)
    (hφ : ∀ x ∈ G.ball c r, φ x ≠ 0 → G.neighbors x ⊆ G.ball c r) :
    HasDerivWithinAt (fun b ↦ ∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u b x ^ 2)
      (∑ x ∈ G.ball c r, ∑ y ∈ G.ball c r, G.weight x y *
        ((φ y - φ x)^2 * u t x * u t y - (φ y * u t y - φ x * u t x)^2))
      (Set.Icc s e) t := by
  rw [← G.quadratic_balance _ _ _ hφ, Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro x hx
  have hd := ((hu.2 t ht x hx).pow 2).const_mul (G.mass x * φ x ^ 2)
  convert hd using 1
  have hp := (hm x hx).ne'
  norm_num
  field_simp

/-- The cutoff error costs one squared edge Lipschitz constant. -/
theorem cutoff_error (S : Finset V) (u φ : V → ℝ) {L : ℝ}
    (hL : ∀ x ∈ S, ∀ y ∈ S, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    (∑ x ∈ S, ∑ y ∈ S, G.weight x y * ((φ y - φ x)^2 * u x * u y)) ≤
      L^2 * ∑ x ∈ S, G.mass x * u x ^ 2 := by
  classical
  let A (x y : V) := G.weight x y * (L^2 * u x ^ 2)
  have ha : (∑ x ∈ S, ∑ y ∈ S, A x y) ≤ L^2 * ∑ x ∈ S, G.mass x * u x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have he : (∑ y ∈ S ∪ G.neighbors x, G.weight x y) = G.mass x := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro y _ hy
      exact le_antisymm (not_lt.mp (mt G.mem_neighbors.mpr hy)) (G.weight_nonneg x y)
    unfold A
    rw [← Finset.sum_mul, mul_left_comm (L^2)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun y _ _ ↦ G.weight_nonneg x y)
  have hb : (∑ x ∈ S, ∑ y ∈ S, A y x) ≤ L^2 * ∑ x ∈ S, G.mass x * u x ^ 2 := by
    rw [Finset.sum_comm]; exact ha
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul (L^2 * _)]
  apply le_trans _ (add_le_add ha hb)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
  unfold A
  rw [G.weight_symm y x]
  by_cases hw : 0 < G.weight x y
  · have hd := pow_le_pow_left₀ (abs_nonneg _) (hL x hx y hy hw) 2
    rw [sq_abs] at hd
    have he := mul_le_mul_of_nonneg_right hd (add_nonneg (sq_nonneg (u x)) (sq_nonneg (u y)))
    linarith only [mul_le_mul_of_nonneg_left he hw.le,
      mul_nonneg hw.le (mul_nonneg (sq_nonneg (φ y - φ x)) (sq_nonneg (u x - u y)))]
  · rw [le_antisymm (not_lt.mp hw) (G.weight_nonneg x y)]
    simp

theorem quadratic_caccioppoli {c : V} {r s e t L : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution c r s e u) (ht : t ∈ Set.Icc s e)
    (hm : ∀ x ∈ G.ball c r, 0 < G.mass x) (φ : V → ℝ)
    (hφ : ∀ x ∈ G.ball c r, φ x ≠ 0 → G.neighbors x ⊆ G.ball c r)
    (hL : ∀ x ∈ G.ball c r, ∀ y ∈ G.ball c r, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    ∃ d : ℝ, HasDerivWithinAt
      (fun b ↦ ∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u b x ^ 2) d (Set.Icc s e) t ∧
      d + G.energy (G.ball c r) (fun x ↦ φ x * u t x) ≤
        L^2 * ∑ x ∈ G.ball c r, G.mass x * u t x ^ 2 := by
  refine ⟨_, G.quadratic_deriv hu ht hm φ hφ, ?_⟩
  simp only [energy, mul_sub, Finset.sum_sub_distrib, sub_add_cancel]
  exact G.cutoff_error _ _ _ hL

open MeasureTheory

/-- Integrate a differential energy inequality without assuming that
the derivative is continuous. -/
theorem integrate_dissipation {a b K : ℝ} (hab : a ≤ b) {F E U : ℝ → ℝ}
    (hE : ContinuousOn E (Set.Icc a b)) (hU : ContinuousOn U (Set.Icc a b))
    (hd : ∀ t ∈ Set.Icc a b, ∃ d : ℝ, HasDerivWithinAt F d (Set.Icc a b) t ∧
      d + E t ≤ K * U t) :
    F b + (∫ t in a..b, E t) ≤ F a + K * ∫ t in a..b, U t := by
  choose! d hder hle using hd
  have hF : ContinuousOn F (Set.Icc a b) := fun t ht ↦ (hder t ht).continuousWithinAt
  have hK : ContinuousOn (fun t ↦ K * U t) (Set.Icc a b) := continuousOn_const.mul hU
  have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := d) (φ := fun t ↦ K * U t - E t) hab hF
    (fun t ht ↦ ((hder t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    ((hK.sub hE).integrableOn_Icc)
    (fun t ht ↦ le_sub_iff_add_le.mpr (hle t (Set.Ioo_subset_Icc_self ht)))
  rw [intervalIntegral.integral_sub (hK.intervalIntegrable_of_Icc hab)
    (hE.intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul] at hh
  linarith

/-- Nonnegative subsolutions, with the mass kept on the derivative side. -/
def HeatSubsolution (c : V) (r a b : ℝ) (v : ℝ → V → ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ x ∈ G.ball c r, 0 ≤ v t x ∧
    ∃ d : ℝ, HasDerivWithinAt (fun z ↦ v z x) d (Set.Icc a b) t ∧
      G.mass x * d ≤ ∑ y ∈ G.neighbors x, G.weight x y * (v t y - v t x)

theorem ContinuousLocalSolution.subsolution {G : DelmotteGraph V}
    {c : V} {r a b : ℝ} {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution c r a b u)
    (hm : ∀ x ∈ G.ball c r, 0 < G.mass x) : G.HeatSubsolution c r a b u := by
  intro t ht x hx
  exact ⟨hu.1 t ht x (G.ball_mono (by linarith : r ≤ r+1) hx), _, hu.2 t ht x hx,
    (mul_div_cancel₀ _ (hm x hx).ne').le⟩

theorem HeatSubsolution.cont {G : DelmotteGraph V} {c : V} {r a b : ℝ}
    {u : ℝ → V → ℝ} (hu : G.HeatSubsolution c r a b u) (x : V) (hx : x ∈ G.ball c r) :
    ContinuousOn (fun t ↦ u t x) (Set.Icc a b) :=
  fun t ht ↦ (hu t ht x hx).2.choose_spec.1.continuousWithinAt

theorem subsolution_caccioppoli {c : V} {r s e t L : ℝ} {u : ℝ → V → ℝ}
    (hu : G.HeatSubsolution c r s e u) (ht : t ∈ Set.Icc s e) (φ : V → ℝ)
    (hφ : ∀ x ∈ G.ball c r, φ x ≠ 0 → G.neighbors x ⊆ G.ball c r)
    (hL : ∀ x ∈ G.ball c r, ∀ y ∈ G.ball c r, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    ∃ d : ℝ, HasDerivWithinAt
      (fun b ↦ ∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u b x ^ 2) d (Set.Icc s e) t ∧
      d + G.energy (G.ball c r) (fun x ↦ φ x * u t x) ≤
        L^2 * ∑ x ∈ G.ball c r, G.mass x * u t x ^ 2 := by
  choose! d hd he using fun x hx ↦ (hu t ht x hx).2
  refine ⟨∑ x ∈ G.ball c r, 2 * (φ x ^ 2 * u t x) * (G.mass x * d x), ?_, ?_⟩
  · apply HasDerivWithinAt.fun_sum
    intro x hx
    convert ((hd x hx).pow 2).const_mul (G.mass x * φ x ^ 2) using 1
    norm_num
    ring
  · have hh := G.quadratic_balance _ (u t) φ hφ
    apply add_le_of_le_sub_right
    have hc := G.cutoff_error _ (u t) φ hL
    apply le_trans (b := 2 * (∑ x ∈ G.ball c r, (φ x ^ 2 * u t x) *
      ∑ y ∈ G.neighbors x, G.weight x y * (u t y - u t x)))
    swap
    · rw [hh]
      simp only [energy, mul_sub, Finset.sum_sub_distrib]
      gcongr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [mul_assoc (2:ℝ) _ (G.mass x * d x)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (he x hx)
      (mul_nonneg (sq_nonneg _) (hu t ht x hx).1)

theorem subsolution_integrated {c : V} {r s e a b L : ℝ} {u : ℝ → V → ℝ}
    (hu : G.HeatSubsolution c r s e u) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ e)
    (φ : V → ℝ)
    (hφ : ∀ x ∈ G.ball c r, φ x ≠ 0 → G.neighbors x ⊆ G.ball c r)
    (hL : ∀ x ∈ G.ball c r, ∀ y ∈ G.ball c r, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    (∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u b x ^ 2) +
      (∫ t in a..b, G.energy (G.ball c r) (fun x ↦ φ x * u t x)) ≤
    (∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u a x ^ 2) +
      L^2 * ∫ t in a..b, ∑ x ∈ G.ball c r, G.mass x * u t x ^ 2 := by
  have hs := Set.Icc_subset_Icc ha hb
  have hc (x : V) (hx : x ∈ G.ball c r) :
      ContinuousOn (fun t ↦ u t x) (Set.Icc a b) :=
    fun t ht ↦ (hu.cont x hx).mono hs t ht
  apply integrate_dissipation (F := fun t ↦ ∑ x ∈ G.ball c r,
    (G.mass x * φ x ^ 2) * u t x ^ 2) hab
  · unfold energy
    exact continuousOn_finsetSum _ fun x hx ↦ continuousOn_finsetSum _ fun y hy ↦
      continuousOn_const.mul (((continuousOn_const.mul (hc y hy)).sub
        (continuousOn_const.mul (hc x hx))).pow 2)
  · exact continuousOn_finsetSum _ fun x hx ↦ continuousOn_const.mul ((hc x hx).pow 2)
  · intro t ht
    obtain ⟨d, hd, he⟩ := G.subsolution_caccioppoli hu (hs ht) φ hφ hL
    exact ⟨d, hd.mono hs, he⟩

theorem quadratic_integrated {c : V} {r s e a b L : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution c r s e u) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ e)
    (hm : ∀ x ∈ G.ball c r, 0 < G.mass x) (φ : V → ℝ)
    (hφ : ∀ x ∈ G.ball c r, φ x ≠ 0 → G.neighbors x ⊆ G.ball c r)
    (hL : ∀ x ∈ G.ball c r, ∀ y ∈ G.ball c r, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    (∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u b x ^ 2) +
      (∫ t in a..b, G.energy (G.ball c r) (fun x ↦ φ x * u t x)) ≤
    (∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u a x ^ 2) +
      L^2 * ∫ t in a..b, ∑ x ∈ G.ball c r, G.mass x * u t x ^ 2 :=
  G.subsolution_integrated (hu.subsolution hm) ha hab hb φ hφ hL

/-- Averaging the starting time over [a,b] removes the initial trace.
The resulting bound is uniform in the terminal time t. -/
theorem time_cutoff {a b e K : ℝ} {F E U : ℝ → ℝ} (hab : a < b)
    (hK : 0 ≤ K) (hE : ContinuousOn E (Set.Icc a e)) (hU : ContinuousOn U (Set.Icc a e))
    (hn : ∀ t, 0 ≤ E t) (hu : ∀ t, 0 ≤ U t)
    (hF : ∀ t ∈ Set.Icc a b, F t ≤ U t)
    (hd : ∀ p t, a ≤ p → p ≤ t → t ≤ e →
      F t + (∫ z in p..t, E z) ≤ F p + K * ∫ z in p..t, U z)
    {t : ℝ} (ht : b ≤ t) (hte : t ≤ e) :
    F t + (∫ z in b..t, E z) ≤ ((b-a)⁻¹ + K) * ∫ z in a..e, U z := by
  have hae := hab.le.trans (ht.trans hte)
  let I := ∫ z in a..e, U z
  let C := F t + (∫ z in b..t, E z) - K * I
  have hC (p : ℝ) (hp : p ∈ Set.Icc a b) : C ≤ U p := by
    have h₁ := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) hp.2 ht (le_refl t)
      (Filter.Eventually.of_forall (fun z ↦ hn z))
      ((hE.mono (Set.Icc_subset_Icc hp.1 hte)).intervalIntegrable_of_Icc (hp.2.trans ht))
    have h₂ := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) hp.1 (hp.2.trans ht) hte
      (Filter.Eventually.of_forall (fun z ↦ hu z)) (hU.intervalIntegrable_of_Icc hae)
    unfold C I
    linarith only [hd p t hp.1 (hp.2.trans ht) hte, h₁, hF p hp,
      mul_le_mul_of_nonneg_left h₂ hK]
  have hh := (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le intervalIntegrable_const
    ((hU.mono (Set.Icc_subset_Icc le_rfl (ht.trans hte))).intervalIntegrable_of_Icc hab.le)
    hC).trans (intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) le_rfl hab.le (ht.trans hte)
      (Filter.Eventually.of_forall (fun z ↦ hu z)) (hU.intervalIntegrable_of_Icc hae))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  have hb : C ≤ (b-a)⁻¹ * I := (le_inv_mul_iff₀ (sub_pos.mpr hab)).mpr hh
  unfold C I at hb
  linarith

/-- The quadratic cylinder estimate with an explicit time gap. -/
theorem subsolution_cylinder {c : V} {r a b e t L : ℝ} {u : ℝ → V → ℝ}
    (hu : G.HeatSubsolution c r a e u) (hab : a < b) (ht : b ≤ t) (hte : t ≤ e)
    (φ : V → ℝ)
    (hφ : ∀ x ∈ G.ball c r, φ x ≠ 0 → G.neighbors x ⊆ G.ball c r)
    (hbound : ∀ x ∈ G.ball c r, φ x ^ 2 ≤ 1)
    (hL : ∀ x ∈ G.ball c r, ∀ y ∈ G.ball c r, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    (∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u t x ^ 2) +
      (∫ z in b..t, G.energy (G.ball c r) (fun x ↦ φ x * u z x)) ≤
    ((b-a)⁻¹ + L^2) * ∫ z in a..e, ∑ x ∈ G.ball c r, G.mass x * u z x ^ 2 := by
  have hc (x : V) (hx : x ∈ G.ball c r) :
      ContinuousOn (fun z ↦ u z x) (Set.Icc a e) :=
    fun z hz ↦ hu.cont x hx z hz
  refine time_cutoff (F := fun z ↦ ∑ x ∈ G.ball c r,
    (G.mass x * φ x ^ 2) * u z x ^ 2) hab (sq_nonneg L) ?_ ?_ ?_ ?_ ?_ ?_ ht hte
  · unfold energy
    exact continuousOn_finsetSum _ fun x hx ↦ continuousOn_finsetSum _ fun y hy ↦
      continuousOn_const.mul (((continuousOn_const.mul (hc y hy)).sub
        (continuousOn_const.mul (hc x hx))).pow 2)
  · exact continuousOn_finsetSum _ fun x hx ↦ continuousOn_const.mul ((hc x hx).pow 2)
  · exact fun _ ↦ Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (G.weight_nonneg x y) (sq_nonneg _)
  · exact fun _ ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (G.mass_nonneg x) (sq_nonneg _)
  · exact fun _ _ ↦ Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (G.mass_nonneg x) (hbound x hx)) (sq_nonneg _)
  · exact fun _ _ hp hpt hz ↦ G.subsolution_integrated hu hp hpt hz φ hφ hL

theorem quadratic_cylinder {c : V} {r a b e t L : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution c r a e u) (hab : a < b) (ht : b ≤ t) (hte : t ≤ e)
    (hm : ∀ x ∈ G.ball c r, 0 < G.mass x) (φ : V → ℝ)
    (hφ : ∀ x ∈ G.ball c r, φ x ≠ 0 → G.neighbors x ⊆ G.ball c r)
    (hbound : ∀ x ∈ G.ball c r, φ x ^ 2 ≤ 1)
    (hL : ∀ x ∈ G.ball c r, ∀ y ∈ G.ball c r, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    (∑ x ∈ G.ball c r, (G.mass x * φ x ^ 2) * u t x ^ 2) +
      (∫ z in b..t, G.energy (G.ball c r) (fun x ↦ φ x * u z x)) ≤
    ((b-a)⁻¹ + L^2) * ∫ z in a..e, ∑ x ∈ G.ball c r, G.mass x * u z x ^ 2 :=
  G.subsolution_cylinder (hu.subsolution hm) hab ht hte φ hφ hbound hL

/-- Space-time Sobolev step. A single bound A controls the terminal
mass and accumulated energy at every intermediate time. -/
theorem parabolic_sobolev {D P q R b e A : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) (o : V) (hR : 0 < R) (hbe : b ≤ e)
    (v : ℝ → V → ℝ)
    (hc : ∀ x ∈ G.ball o R, ContinuousOn (fun t ↦ v t x) (Set.Icc b e))
    (hs : ∀ t ∈ Set.Icc b e, ∀ x, v t x ≠ 0 → x ∈ G.ball o R ∧ G.neighbors x ⊆ G.ball o R)
    (ha : ∀ t ∈ Set.Icc b e, (∑ x ∈ G.ball o R, G.mass x * (v t x)^2) +
      (∫ z in b..t, G.energy (G.ball o R) (v z)) ≤ A) :
    (∫ t in b..e, ∑ x ∈ G.ball o R, G.mass x * ((v t x)^2)^(1+q)) ≤
      (4*D*A / G.volume o R)^q * ((e-b) + 32*P*D^6*R^2) * A := by
  let M (t : ℝ) := ∑ x ∈ G.ball o R, G.mass x * (v t x)^2
  let E (t : ℝ) := G.energy (G.ball o R) (v t)
  let K := 32*P*D^6*R^2
  let H := (4*D*A / G.volume o R)^q
  have hv := G.volume_pos hR.le (hl o)
  have hk : 0 ≤ K := by unfold K; positivity
  have hm (t : ℝ) : 0 ≤ M t := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (G.mass_nonneg x) (sq_nonneg _)
  have hn (t : ℝ) : 0 ≤ E t := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (G.weight_nonneg x y) (sq_nonneg _)
  have ht (t : ℝ) (hu : t ∈ Set.Icc b e) : M t ≤ A :=
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hu.1
      (fun z _ ↦ hn z))).trans (ha t hu)
  have hA := (hm b).trans (ht b ⟨le_rfl, hbe⟩)
  have hh : 0 ≤ H := by unfold H; positivity
  have he : (∫ t in b..e, E t) ≤ A :=
    (le_add_of_nonneg_left (hm e)).trans (ha e ⟨hbe, le_rfl⟩)
  have hce : ContinuousOn E (Set.Icc b e) :=
    continuousOn_finsetSum _ fun x hx ↦ continuousOn_finsetSum _ fun y hy ↦
      continuousOn_const.mul (((hc y hy).sub (hc x hx)).pow 2)
  have hcf : ContinuousOn (fun t ↦ ∑ x ∈ G.ball o R, G.mass x * ((v t x)^2)^(1+q))
      (Set.Icc b e) := continuousOn_finsetSum _ fun x hx ↦ continuousOn_const.mul
        (((hc x hx).pow 2).rpow_const (fun _ _ ↦ Or.inr (by positivity)))
  have hck : ContinuousOn (fun t ↦ K * E t) (Set.Icc b e) := continuousOn_const.mul hce
  have hcg : ContinuousOn (fun t ↦ H * (A + K * E t)) (Set.Icc b e) :=
    continuousOn_const.mul (continuousOn_const.add hck)
  apply le_trans (b := ∫ t in b..e, H * (A + K * E t))
  · refine intervalIntegral.integral_mono_on hbe (hcf.intervalIntegrable_of_Icc hbe)
      (hcg.intervalIntegrable_of_Icc hbe) fun t hu ↦ ?_
    have hsob := h.sobolev_moser hD hp hP hl hq hd o hR (v t) (hs t hu)
    dsimp only at hsob
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hv] at hsob
    apply hsob.trans
    have hb : 0 ≤ 4*D*M t / G.volume o R := div_nonneg
      (mul_nonneg (by positivity) (hm t)) hv.le
    have hu' := Real.rpow_le_rpow hb (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ht t hu) (by positivity)) hv.le) hq.le
    apply mul_le_mul hu' _ _ hh
    · exact add_le_add (ht t hu) (le_of_eq (by unfold K E; ring))
    · exact add_nonneg (hm t) (mul_nonneg (mul_nonneg (by positivity) (hn t)) (sq_nonneg R))
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (hck.intervalIntegrable_of_Icc hbe),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    rw [mul_assoc H, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left he hk)) hh

/-- First Moser step for a local solution and an interior spatial cutoff. -/
theorem subsolution_moser {D P q R a b e L : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) {o : V} (hR : 0 < R) (hab : a < b) (hbe : b ≤ e)
    {u : ℝ → V → ℝ} (hu : G.HeatSubsolution o R a e u) (φ : V → ℝ)
    (hφ : ∀ x, φ x ≠ 0 → x ∈ G.ball o R ∧ G.neighbors x ⊆ G.ball o R)
    (hbound : ∀ x ∈ G.ball o R, φ x ^ 2 ≤ 1)
    (hL : ∀ x ∈ G.ball o R, ∀ y ∈ G.ball o R, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    let A := ((b-a)⁻¹ + L^2) * ∫ z in a..e, ∑ x ∈ G.ball o R, G.mass x * u z x ^ 2
    (∫ t in b..e, ∑ x ∈ G.ball o R, G.mass x * ((φ x * u t x)^2)^(1+q)) ≤
      (4*D*A / G.volume o R)^q * ((e-b) + 32*P*D^6*R^2) * A := by
  intro A
  refine G.parabolic_sobolev h hD hp hP hl hq hd o hR hbe (fun t x ↦ φ x * u t x)
    ?_ ?_ ?_
  · intro x hx
    apply ContinuousOn.mul continuousOn_const
    have hs := Set.Icc_subset_Icc hab.le (le_refl e)
    exact fun t ht ↦ (hu.cont x hx).mono hs t ht
  · exact fun _ _ x hx ↦ hφ x (left_ne_zero_of_mul hx)
  · intro t ht
    have hh := G.subsolution_cylinder hu hab ht.1 ht.2 φ
      (fun x _ hx ↦ (hφ x hx).2) hbound hL
    simpa only [mul_pow, mul_assoc, A] using hh

theorem quadratic_moser {D P q R a b e L : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) {o : V} (hR : 0 < R) (hab : a < b) (hbe : b ≤ e)
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R a e u) (φ : V → ℝ)
    (hφ : ∀ x, φ x ≠ 0 → x ∈ G.ball o R ∧ G.neighbors x ⊆ G.ball o R)
    (hbound : ∀ x ∈ G.ball o R, φ x ^ 2 ≤ 1)
    (hL : ∀ x ∈ G.ball o R, ∀ y ∈ G.ball o R, 0 < G.weight x y → |φ y - φ x| ≤ L) :
    let A := ((b-a)⁻¹ + L^2) * ∫ z in a..e, ∑ x ∈ G.ball o R, G.mass x * u z x ^ 2
    (∫ t in b..e, ∑ x ∈ G.ball o R, G.mass x * ((φ x * u t x)^2)^(1+q)) ≤
      (4*D*A / G.volume o R)^q * ((e-b) + 32*P*D^6*R^2) * A :=
  G.subsolution_moser h hD hp hP hl hq hd hR hab hbe (hu.subsolution (fun x _ ↦ G.mass_pos (hl x))) φ hφ hbound hL

end BirkhoffMix.DelmotteGraph
