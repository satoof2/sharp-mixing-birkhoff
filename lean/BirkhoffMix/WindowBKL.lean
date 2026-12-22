module
public import BirkhoffMix.Window
public import BirkhoffMix.Gap
public import Mathlib.Analysis.Calculus.Gradient.Basic
import BirkhoffMix.Harnack
import FunctionalInequalities.KLS.BKL.Poincare

/-!
# A sharper window under the dimension-free isotropic Poincaré inequality

This separate supplement to Chapter 19 shares the covariance estimate
and the window inequality with the standard proof. `windowBKL` takes the
dimension-free isotropic Poincaré estimate explicitly. The final section
derives it from Bizeul–Klartag–Lehec and proves `windowBKL_unconditional`
for the maximum and `windowBKL_start_unconditional` for each start.

The public interface is exercised in scripts/WindowChecks.lean.
The all-module audit additionally uses legacy imports to see private proof
dependencies. The local Compat modules disambiguate the Doob inequalities.
-/

@[expose] public section
noncomputable section
namespace BirkhoffMix

open Set MeasureTheory ProbabilityTheory Filter Asymptotics Real
open scoped Topology NNReal ENNReal

variable {k : ℕ} {K : (k : ℕ) → HeatKernel k} {a D : ℝ}

/-- A common variance bound for isotropic log-concave laws. The constant
is chosen before the space, the probability law and the test function.
Dimension one is treated separately for the segment. -/
def IsotropicPIBound (D : ℝ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [IsProbabilityMeasure μ],
    (∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) →
    IsIsotropicLaw μ → 2 ≤ Module.finrank ℝ F →
    ∀ f : F → ℝ, LocallyLipschitz f → MemLp f 2 μ → MemLp (gradient f) 2 μ →
      (∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ) ≤ D * ∫ x, ‖gradient f x‖^2 ∂μ

/-- Dimension-free isotropic Poincaré input in the variance convention. -/
def DimensionFreeIsotropicPI : Prop := ∃ D : ℝ, 0 < D ∧ IsotropicPIBound D

section Covariance

private theorem bkl_memLp {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {μ : Measure (V k)} [IsFiniteMeasure μ] {s : Set (V k)}
    (hs : IsCompact s) (hm : ∀ᵐ x ∂μ, x ∈ s) {g : V k → E} (hg : Continuous g) :
    MemLp g 2 μ := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M (hm.mono hM)

/-- Restrict the ambient gradient inequality to the smooth core used by
the Neumann generator. Compact support supplies both required moments. -/
theorem IsotropicPIBound.gapPI (hD : IsotropicPIBound D) {μ : Measure (V k)}
    [IsProbabilityMeasure μ] {s : Set (V k)} (hs : IsCompact s) (hm : ∀ᵐ x ∂μ, x ∈ s)
    (hlc : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ)
    (hi : IsIsotropicLaw μ) (hd : 2 ≤ d k) : GapPI μ D := by
  intro f g hf
  have he : fderiv ℝ f = fun x => innerSL ℝ (g x) := funext fun x => (hf.2 x).fderiv
  have hc : ContDiff ℝ 1 f := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hf.2 x).differentiableAt, ?_⟩
    rw [he]
    exact (innerSL ℝ).continuous.comp hf.1
  have hg : gradient f = g := funext fun x =>
    (show HasGradientAt f (g x) x from hasGradientAt_iff_hasFDerivAt.mpr (hf.2 x)).gradient
  have h := hD (V k) μ hlc hi (by rwa [finrank_V]) f hc.locallyLipschitz
    (bkl_memLp hs hm hc.continuous)
  rw [hg] at h
  exact h (bkl_memLp hs hm hf.1)

private theorem bkl_ae_body (k : ℕ) : ∀ᵐ x ∂relativeUniform k k, x ∈ relativeBody k k :=
  Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k k).measurableSet) _

/-- Undo isotropic scaling on the dilated body. The common bound on its
covariance eigenvalue is four, including the row and column constraints. -/
theorem IsotropicPIBound.scaled_gap (hD : IsotropicPIBound D) (hpos : 0 < D)
    (hk : 3 ≤ k) : GapPI (relativeUniform k k) (4 * D) := by
  have hp : 0 < k := by omega
  have ha : 0 < (k : ℝ) := by positivity
  have := relativeUniform_prob hp ha
  obtain ⟨v, _, _, hv, hc, hu⟩ :=
    scaled_covariance (show 2 ≤ k by omega) (bodySurvivalLogConcave hp)
  let c := (k : ℝ)^2 * v / d k
  let T := isotropicScale k c
  have hs := (compact_relativeBody k k).image T.continuous
  have hm : ∀ᵐ x ∂(relativeUniform k k).map T, x ∈ T '' relativeBody k k := by
    apply (ae_map_iff T.continuous.aemeasurable hs.measurableSet).mpr
    exact (bkl_ae_body k).mono fun x hx => ⟨x, hx, rfl⟩
  have hd : 2 ≤ d k := by
    unfold d
    nlinarith [show 2 ≤ k - 1 by omega]
  have hpi := hD.gapPI hs hm (fun _ h₀ h₁ =>
    (relativeUniform_hasPrekopaLeindler h₀ h₁).map T
      ⟨T.continuous.measurable, rfl⟩ (fun x y => by simp)) (hv.isotropic hp hc) hd
  exact (GapPI.from_isotropic hc hpi).mono
    ((mul_le_mul_of_nonneg_left hu hpos.le).trans_eq (mul_comm D 4))

/-- The segment has intrinsic dimension one. Its diameter supplies an
absolute, deliberately coarse Poincaré constant without the BKL input. -/
theorem bkl_segment_gap : GapPI (relativeUniform 2 2) 1024 := by
  have hk : 0 < (2 : ℕ) := by decide
  have hpos : (0 : ℝ) < (2 : ℕ) := by norm_num
  have := relativeUniform_prob hk hpos
  have h := inverseCheeger_gapPI (compact_relativeBody 2 2) (bkl_ae_body 2)
    (by positivity) (relativeUniform_inverseCheeger hk hpos)
  norm_num [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 16)] at h
  exact h

/-- One bound works simultaneously on both bodies for every valid index.
The extra factor k⁻² comes from rescaling space by k⁻¹. -/
theorem DimensionFreeIsotropicPI.gap_bounds (h : DimensionFreeIsotropicPI) :
    ∃ B : ℝ, 0 < B ∧ ∀ k ≥ 2, GapPI (relativeUniform k k) B ∧
      GapPI (relativeUniform k 1) (B / (k : ℝ)^2) := by
  obtain ⟨D, hpos, hD⟩ := h
  refine ⟨max 1024 (4 * D), by positivity, fun k hk => ?_⟩
  have hpi : GapPI (relativeUniform k k) (max 1024 (4 * D)) := by
    rcases hk.eq_or_lt with rfl | hk
    · exact bkl_segment_gap.mono (le_max_left _ _)
    · exact (hD.scaled_gap hpos hk).mono (le_max_right _ _)
  exact ⟨hpi, hpi.unit (by omega)⟩

end Covariance

section TimeBound

open Upper

/- The logarithmic Cheeger input to the usual location theorem is not
needed here. Use its three-interval estimate with the gap just proved.
A single observation time is enough to bound the window. -/

private theorem bkl_stationary_le {Q : HeatKernel k} (hk : 0 < k)
    (hQ : NeumannSpec k k Q) (s : ℝ≥0) {E : Set (V k)} (hE : MeasurableSet E)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x ∈ relativeBody k k, (Q s x).real E ≤ δ) :
    (relativeUniform k k).real E ≤ δ := by
  have hk' : 0 < (k : ℝ) := by positivity
  have := relativeUniform_prob hk hk'
  have := hQ.markov s
  apply ENNReal.toReal_le_of_le_ofReal hδ
  rw [← hQ.stationary hk hk' s, Measure.bind_apply hE (Q s).aemeasurable]
  exact lintegral_le_const ((bkl_ae_body k).mono fun x hx =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mpr (h x hx))

private theorem bkl_entropy_allowance {A x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) :
    2 * (2 * (A * log x) * x^2 / (4 * (1/8 * x))) + log 4 + 1 ≤
      (8 * A + (log 4 + 1)) * x * log x := by
  have hp : 0 < x := by linarith
  have he : 2 * (2 * (A * log x) * x^2 / (4 * (1/8 * x))) = 8 * A * x * log x := by
    field_simp
    ring
  rw [he]
  have hc := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hx hl)
    (show 0 ≤ log 4 + 1 by positivity)
  linarith

/-- The dilated clock is k. Start the three intervals at 5k/8 and give
each length k/8. A uniform spectral constant D is also bounded by D log k
for large k, so the two error estimates of Chapter 19 apply unchanged. -/
private theorem bkl_dilated (Q : (k : ℕ) → HeatKernel k)
    (hQ : ∀ k ≥ 2, NeumannSpec k k (Q k)) (hD : 0 < D)
    (hgap : ∀ᶠ k : ℕ in atTop, GapPI (relativeUniform k k) D) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ relativeBody k k, heatTV (Q k) k (k : ℝ≥0) x ≤ η := by
  obtain ⟨A, hA, hs⟩ := late_small Q hQ
  let C := 8 * A + (log 4 + 1)
  let δ := min (η / 6) (1 / 4)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (0 : ℝ) < 1 / 8 := by norm_num
  have err := (entropyError_zero C he).add (gapError_zero hD he)
  rw [zero_add] at err
  filter_upwards [eventually_ge_atTop 2, hgap, hs _ he _ hδ,
    err.eventually (gt_mem_nhds (half_pos hη)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max A 1))] with k hk hg hsmall herr hl x hx
  have hk₀ : 0 < k := by omega
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk' : 0 < (k : ℝ) := by positivity
  have hl₁ : 1 ≤ log k := (le_max_right _ _).trans hl
  have hl₀ : 0 < log k := zero_lt_one.trans_le hl₁
  let u := (1 / 8 * k : ℝ).toNNReal
  let s := 5 * u
  have eu : (u : ℝ) = 1 / 8 * k := Real.coe_toNNReal _ (by positivity)
  have es : (s : ℝ) = 5 * (1 / 8 * k) := by simp [s, eu]
  have hu : 0 < u := Real.toNNReal_pos.mpr (by positivity)
  have ls : s ∈ Small.late (1/8) k := by
    change (1/2 + 1/8) * (k : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * k
    rw [es]
    constructor <;> linarith
  have lu : s + u ∈ Small.late (1/8) k := by
    change (1/2 + 1/8) * (k : ℝ) ≤ ((s + u : ℝ≥0) : ℝ) ∧ ((s + u : ℝ≥0) : ℝ) ≤ 2 * k
    rw [NNReal.coe_add, es, eu]
    constructor <;> linarith
  have hp := hQ k hk
  have := hp.markov s
  have := hp.markov (s + u)
  have := relativeUniform_prob hk₀ hk'
  have small := fun y hy => hsmall y hy s ls
  have hm := bkl_stationary_le hk₀ hp s (measurable_box k _).compl hδ.le small
  have hsub : (box k ((log k)^2))ᶜ ⊆ (box k (A * log k))ᶜ := by
    apply compl_subset_compl.mpr
    intro z hz
    exact ⟨hz.1, fun p => (hz.2 p).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hl) hl₀.le)⟩
  have sem (v : ℝ≥0) : Q k (v+u) x = Q k u ∘ₘ Q k v x := hp.semigroup v u x hx
  have hnext := (measureReal_mono hsub (μ := Q k (s+u) x)).trans (hsmall x hx _ lu)
  rw [sem] at hnext
  have hC : 2 * (2 * (A * log k) * (k : ℝ)^2 / (4 * u)) + log 4 + 1 ≤ C * k * log k := by
    rw [eu]
    exact bkl_entropy_allowance hk₁ hl₁
  have hpi := hg.mono (le_mul_of_one_le_right hD.le hl₁)
  obtain ⟨μ, hμ, hB⟩ := exists_rawBM_driver k
  have hX := Harnack.of_stationaryNormalLaw hk₀ hk' hp hB (hp.stationaryNormalLaw hk₀ hk' hB)
  have bound := three_intervals hk hl₁ hp hX hu (by positivity) (min_le_right _ _)
    (small x hx) hnext hm ((measureReal_mono hsub).trans hm) (hp.stationary hk₀ hk' u)
    hC (rpow_pos_of_pos hk' (3/4)) (event_decay hk₀ hk' hpi (by positivity) hp hu)
  have clock : (k : ℝ≥0) = s + u + u + u := by
    apply NNReal.eq
    simp only [NNReal.coe_natCast, NNReal.coe_add, es, eu]
    ring
  rw [heatTV, clock, sem, sem, sem]
  apply bound.trans
  rw [eu]
  change entropyError C (1/8) k + exp ((k : ℝ)^(3/4 : ℝ)) *
    exp (-(1/8*k)/(D*log k)) < η / 2 at herr
  unfold entropyError at herr
  linarith [show δ ≤ η/6 from min_le_left _ _]

/-- One fixed time suffices at every positive level. Rescale k to 1/k
before taking the supremum over the closed unit body. -/
theorem bkl_worst_hit_eventually (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k))
    (hD : 0 < D) (hgap : ∀ᶠ k : ℕ in atTop, GapPI (relativeUniform k k) D)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, hit (worstTV (K k)) η ≤ 1 / k := by
  have ex (k : ℕ) : ∃ Q : HeatKernel k, 2 ≤ k → NeumannSpec k k Q := by
    by_cases hk : 2 ≤ k
    · obtain ⟨Q, hQ⟩ := exists_neumannSpec (by omega : 0 < k) (by positivity : 0 < (k : ℝ))
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨K k, fun h => (hk h).elim⟩
  choose Q hQ using ex
  filter_upwards [eventually_ge_atTop 2, bkl_dilated Q hQ hD hgap hη] with k hk h
  have hp : 0 < k := by omega
  have hk' : 0 < (k : ℝ) := by positivity
  refine hit_le (by positivity) ((worstTV_le_iff hp (hP k hk)).mpr fun x hx => ?_)
  apply (rescale_le hk (hP k hk) (hQ k hk) hx _).trans
  have clock : ((k : ℝ)^2 * (Real.toNNReal (1 / k) : ℝ)).toNNReal = (k : ℝ≥0) := by
    rw [Real.coe_toNNReal _ (by positivity), show (k : ℝ)^2 * (1 / k) = k by field_simp]
    simp
  rw [clock]
  apply h
  apply (mem_relativeBody _).mpr
  intro p
  change 0 ≤ (k : ℝ) / k + k * x.val p
  simpa only [mul_add, ← mul_div_assoc, mul_one] using
    mul_nonneg hk'.le ((mem_relativeBody _).mp hx p)

end TimeBound

section Window

/-- The scale k⁻³ᐟ², with the usual real-valued convention at zero. -/
def invThreeHalves (k : ℕ) : ℝ := 1 / ((k : ℝ) * sqrt k)

theorem invThreeHalves_eq (k : ℕ) :
    invThreeHalves k = 1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
  rw [invThreeHalves, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem bkl_inv_sq_le (hk : 1 ≤ k) : 1 / (k : ℝ)^2 ≤ invThreeHalves k := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := zero_lt_one.trans_le hk'
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩) hp.le

/-- Keep the two terms in the Salez estimate separate. The first has
order k⁻² and the second has order k⁻³ᐟ². -/
theorem bkl_window_le (hk : 2 ≤ k) (hP : NeumannSpec k 1 (K k))
    (ha : a ∈ Ioo (0 : ℝ) (1/2)) (hD : 0 < D)
    (hpi : GapPI (relativeUniform k 1) (D / (k : ℝ)^2))
    (ht : hit (worstTV (K k)) (1-a) ≤ 1 / k) :
    maxWindow K a k ≤ (3 * D / a^3) * (1 / (k : ℝ)^2) +
      3 * sqrt (D / a^3) * invThreeHalves k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ha' := ha.1
  refine (maxWindow_le hk hP ha (by positivity) hpi).trans (add_le_add ?_ ?_)
  · exact le_of_eq (by ring)
  · have hs : invThreeHalves k = sqrt (1 / (k : ℝ)^3) := by
      rw [invThreeHalves, sqrt_div zero_le_one, sqrt_one, show (k : ℝ)^3 = (k : ℝ)^2 * k by ring,
        sqrt_mul (sq_nonneg _), sqrt_sq hp.le]
    rw [hs, mul_assoc, ← sqrt_mul (by positivity : 0 ≤ D / a^3)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sqrt_le_sqrt
    calc
      _ ≤ D / (k : ℝ)^2 * (1 / k) / a^3 := by gcongr
      _ = _ := by ring

/-- An explicit implied constant, uniform over dimensions and starts. -/
theorem windowBKL_of_gap (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k))
    (hD : 0 < D) (hgap : ∀ᶠ k : ℕ in atTop, GapPI (relativeUniform k k) D)
    (ha : a ∈ Ioo (0 : ℝ) (1/2)) :
    IsBigOWith (3 * D / a^3 + 3 * sqrt (D / a^3)) atTop (maxWindow K a) invThreeHalves := by
  have ha' := ha.1
  have ht := bkl_worst_hit_eventually hP hD hgap (show 0 < 1 - a by linarith [ha.2])
  apply isBigOWith_iff.mpr
  filter_upwards [eventually_ge_atTop 2, hgap, ht] with k hk hg h
  have hn : 0 ≤ maxWindow K a k :=
    le_max_of_le_left (mixWindow_nonneg hk (hP k hk) ha .worst)
  have hs : 0 ≤ invThreeHalves k := by unfold invThreeHalves; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn, Real.norm_eq_abs, abs_of_nonneg hs, add_mul]
  exact (bkl_window_le hk (hP k hk) ha hD (hg.unit (by omega)) h).trans
    (add_le_add (mul_le_mul_of_nonneg_left (bkl_inv_sq_le (by omega)) (by positivity)) le_rfl)

/-- Retain the exact factor four from covariance in the asymptotic bound.
The segment estimate is only needed for the all-dimensions gap theorem. -/
theorem IsotropicPIBound.window (h : IsotropicPIBound D) (hD : 0 < D)
    (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (ha : a ∈ Ioo (0 : ℝ) (1/2)) :
    IsBigOWith (3 * (4 * D) / a^3 + 3 * sqrt (4 * D / a^3)) atTop
      (maxWindow K a) invThreeHalves := by
  refine windowBKL_of_gap hP (by positivity : 0 < 4 * D) ?_ ha
  filter_upwards [eventually_ge_atTop 3] with k hk
  exact h.scaled_gap hD hk

/-- Sharper maximum window for any family of unit-margin Neumann kernels. -/
theorem windowBKL_family (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k))
    (hB : DimensionFreeIsotropicPI) (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1/2)) :
    maxWindow K a =O[atTop] invThreeHalves := by
  obtain ⟨D, hD, h⟩ := hB
  exact (h.window hD hP ha).isBigO

/-- The same bound holds individually for the identity vertex and the
supremum over all starting positions. -/
theorem windowBKL_start (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k))
    (hB : DimensionFreeIsotropicPI) (σ : MixStart) (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1/2)) :
    mixWindow K σ a =O[atTop] invThreeHalves := by
  obtain ⟨C, hC⟩ := (windowBKL_family hP hB a ha).bound
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2, hC] with k hk hc
  apply le_trans _ hc
  rw [Real.norm_eq_abs, abs_of_nonneg (mixWindow_nonneg hk (hP k hk) ha σ), Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  cases σ with
  | vertex => exact le_max_right _ _
  | worst => exact le_max_left _ _

/-- The conditional supplement at the end of Chapter 19, specialized to
the canonical family. The only premise is the isotropic Poincaré bound. -/
theorem windowBKL (hB : DimensionFreeIsotropicPI) :
    ∀ a ∈ Ioo (0 : ℝ) (1/2), maxWindow unitHeatKernel a =O[atTop] invThreeHalves :=
  windowBKL_family unitHeatKernel_spec hB

end Window

section BKL

open FunctionalInequalities FunctionalInequalities.KLS

/-- The Bizeul–Klartag–Lehec inequality in the variance convention.
Full affine support identifies the intrinsic constant with the infimum
of admissible ambient constants. Finite gradient energy lets us take
that infimum without enlarging the dimension-free bound. -/
theorem dimensionFreeIsotropicPI : DimensionFreeIsotropicPI := by
  obtain ⟨C, hC, h⟩ := BKL.Localization.exists_isotropicBound.{0}
  refine ⟨(C : ℝ), hC, ?_⟩
  intro F _ _ _ _ _ μ _ hlc hi _ f hf hf₂ hg₂
  let ν : ProbabilityMeasure F := ⟨μ, inferInstance⟩
  have hν : LogConcave ν := compact_interpolation_le hlc
  have hiso : Isotropic ν :=
    isotropic_of_moments ν hi.memLp_id hi.mean_zero hi.integral_inner_mul_inner
  have hac := hν.absolutelyContinuous_of_interior_support_nonempty Measure.addHaar
    (hν.interior_support_nonempty_of_affineSupport_eq_top hiso.affineSupport_eq_top)
  have hb := h F ν hν hiso
  rw [← hν.smoothTest_constant_eq_localSlope,
    Poincare.SmoothTest.constant_eq_localSlope_infimum ν _ hac] at hb
  have hg := (memLp_two_iff_integrable_sq_norm hg₂.aestronglyMeasurable).mp hg₂
  have hE := integral_nonneg (μ := μ) (fun x => sq_nonneg ‖gradient f x‖)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C) hE)).mp
  rw [← variance_eq_integral hf₂.aestronglyMeasurable.aemeasurable,
    ofReal_variance hf₂, ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ (mul_le_mul_left hb _)
  rw [ENNReal.iInf_mul' (fun he => (ENNReal.ofReal_ne_top he).elim)
    (fun _ => ⟨(iInf_lt_iff.mp (hb.trans_lt ENNReal.coe_lt_top)).choose⟩)]
  apply le_iInf
  intro b
  rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x => sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  exact (Poincare.LocalSlope.holds_iff_memLp_gradient ν _ hac b.1).mp b.2 f hf hf₂ hg₂

/-- Choose D before the dimension, level, starting profile and realization.
For each fixed level the same lower bound on k works for all families K.
Only the kth kernel needs to satisfy the Neumann specification. -/
theorem windowBKL_bounds :
    ∃ D : ℝ, 0 < D ∧
      (∀ k ≥ 3, GapPI (relativeUniform k 1) (4 * D / (k : ℝ)^2)) ∧
      ∀ a ∈ Ioo (0 : ℝ) (1/2), ∀ᶠ k : ℕ in atTop,
        ∀ K : (n : ℕ) → HeatKernel n, NeumannSpec k 1 (K k) →
          maxWindow K a k ≤ (3 * (4 * D) / a^3) * (1 / (k : ℝ)^2) +
            3 * sqrt (4 * D / a^3) * invThreeHalves k := by
  obtain ⟨D, hD, h⟩ := dimensionFreeIsotropicPI
  have hu (k : ℕ) (hk : 3 ≤ k) : GapPI (relativeUniform k 1) (4 * D / (k : ℝ)^2) :=
    (h.scaled_gap hD hk).unit (by omega)
  refine ⟨D, hD, hu, fun a ha => ?_⟩
  have hd : 0 < 4 * D := by positivity
  have hg : ∀ᶠ k : ℕ in atTop, GapPI (relativeUniform k k) (4 * D) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    exact h.scaled_gap hD hk
  have ht := bkl_worst_hit_eventually unitHeatKernel_spec hd hg
    (show 0 < 1 - a by linarith [ha.2])
  filter_upwards [eventually_ge_atTop 3, ht] with k hk ht K hP
  have he : worstTV (K k) = worstTV (unitHeatKernel k) :=
    Fσ_eq_of_neumannSpec (by omega) hP (unitHeatKernel_spec k (by omega)) .worst
  apply bkl_window_le (by omega) hP ha hd (hu k hk)
  rwa [he]

/-- The maximum of the two windows with the isotropic Poincaré input
supplied by the formalized BKL theorem. -/
theorem windowBKL_unconditional :
    ∀ a ∈ Ioo (0 : ℝ) (1/2), maxWindow unitHeatKernel a =O[atTop] invThreeHalves :=
  windowBKL dimensionFreeIsotropicPI

/-- The BKL window for the identity vertex and the worst starting point. -/
theorem windowBKL_start_unconditional :
    ∀ σ, ∀ a ∈ Ioo (0 : ℝ) (1/2), mixWindow unitHeatKernel σ a =O[atTop] invThreeHalves :=
  windowBKL_start unitHeatKernel_spec dimensionFreeIsotropicPI

end BKL

end BirkhoffMix
