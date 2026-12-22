module

public import BirkhoffMix.Concavity.ImprovedBochner
public import FunctionalInequalities.KLS.LogConcave.HeatSemigroup.SpectralGap.Curvature
public import FunctionalInequalities.KLS.LogConcave.Translation

/-! Covariance-sensitive curvature on the full generator domain. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace FunctionalInequalities
open FunctionalInequalities.Analysis.Semigroup FunctionalInequalities.Analysis.BakryEmery
open FunctionalInequalities.KLS.LogConcave
open scoped ContDiff RealInnerProductSpace

namespace BirkhoffMix.Localization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
  {ν : ProbabilityMeasure E} (m : Measure E) [m.IsAddHaarMeasure] (hν : KLS.LogConcave ν)
  (hi : (interior (ν : Measure E).support).Nonempty) {U : E → ℝ}
  (hνU : (ν : Measure E) = m.tilted (-U)) (hU : ContDiff ℝ 2 U)
  (hId : MemLp id 2 (ν : Measure E)) {P ρ : ℝ}
  (hP : Poincare.SmoothTest.Holds (ν : Measure E) P)
  (hH : ∀ x v, ρ * ‖v‖ ^ 2 ≤ bilinearIteratedFDerivTwo ℝ U x v v)

include hId hP hH in
/-- The improved Bochner bound for the operator class of a compact smooth test. -/
theorem improved_bochner_toLp {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (1 + ρ * P) * ‖hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi
        ⟨_, hν.toLp_mem_closedWeightedOperator_domain m hi hf hfc⟩‖ ^ 2 ≤
      (P + ‖Covariance.operator (ν : Measure E)‖) *
      ‖adjointComp (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi)
        ⟨_, hν.toLp_mem_adjointComp_domain m hi hνU hU.of_succ hf hfc⟩‖ ^ 2 := by
  rw [hν.closedWeightedOperator_toLp_eq m hi hf hfc,
    hν.adjointComp_toLp_eq m hi hνU hU.of_succ hf hfc]
  have hneg :
      ‖(memLp_neg_weightedLaplacian (ν := ν) hU.of_succ hf hfc).toLp
          (fun x => -weightedLaplacian U f x)‖ ^ 2 =
        ∫ x, weightedLaplacian U f x ^ 2 ∂(ν : Measure E) := by
    let hL := memLp_neg_weightedLaplacian (ν := ν) hU.of_succ hf hfc
    change ‖hL.toLp (fun x => -weightedLaplacian U f x)‖ ^ 2 =
      ∫ x, weightedLaplacian U f x ^ 2 ∂(ν : Measure E)
    calc
      ‖hL.toLp (fun x => -weightedLaplacian U f x)‖ ^ 2 =
          ⟪hL.toLp (fun x => -weightedLaplacian U f x),
            hL.toLp (fun x => -weightedLaplacian U f x)⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq]
      _ = ∫ x, ⟪-weightedLaplacian U f x,
            -weightedLaplacian U f x⟫_ℝ ∂(ν : Measure E) := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp hL] with x hx
        rw [hx]
      _ = ∫ x, weightedLaplacian U f x ^ 2 ∂(ν : Measure E) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [real_inner_self_eq_norm_sq, norm_neg, Real.norm_eq_abs,
          sq_abs]

  rw [norm_toLp_gradient_sq (ν := ν) hf hfc, hneg]
  simp_rw [gamma_self]
  exact compact_improved_bochner m hνU hU hf hfc hId hP hH

include hνU hU hId hP hH in
/-- Smooth operator-core approximation extends the improved bound to every
member of the generator domain; no eigenfunction existence is assumed. -/
theorem improved_bochner_domain
    (F : (adjointComp (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi)).domain) :
    (1 + ρ * P) * ‖hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi ⟨F, F.2.2⟩‖ ^ 2 ≤
      (P + ‖Covariance.operator (ν : Measure E)‖) *
      ‖adjointComp (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi) F‖ ^ 2 := by
  let T := hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi

  have hinner
      (x : (adjointComp T).domain) :
      ‖T ⟨x, x.2.2⟩‖ ^ 2 = ⟪adjointComp T x, x⟫_ℝ := by
    symm
    exact inner_adjointComp_self_eq m (ContinuousLinearMap.id ℝ E) hν hi x

  obtain ⟨fn, hfn, hfnc, h1, h2⟩ :=
    hν.exists_seq_smooth_tendsto_adjointComp m hi hνU hU.of_succ F

  let Fn : ℕ → (adjointComp T).domain := fun n =>
    ⟨(Energy.WeightedGradient.memLp_of_contDiff_hasCompactSupport (ν := ν) (hfn n)
        (hfnc n)).toLp (fn n),
      hν.toLp_mem_adjointComp_domain m hi hνU hU.of_succ
        (hfn n) (hfnc n)⟩

  have hle : ∀ n,
      (1 + ρ * P) * ⟪adjointComp T (Fn n), Fn n⟫_ℝ ≤
        (P + ‖Covariance.operator (ν : Measure E)‖) * ‖adjointComp T (Fn n)‖ ^ 2 := by
    intro n
    rw [← hinner (Fn n)]
    exact
      improved_bochner_toLp m hν hi hνU hU hId hP hH
        (hfn n) (hfnc n)

  have hFn :
      Tendsto
        (fun n =>
          ((Fn n : (adjointComp T).domain) : Lp ℝ 2 (ν : Measure E)))
        atTop
        (𝓝 ((F : (adjointComp T).domain) : Lp ℝ 2 (ν : Measure E))) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa [Fn, T] using h1

  have hAF :
      Tendsto
        (fun n => adjointComp T (Fn n))
        atTop
        (𝓝 (adjointComp T F)) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa [Fn, T] using h2

  have hleft :
      Tendsto
        (fun n =>
          (1 + ρ * P) * ⟪adjointComp T (Fn n),
            ((Fn n : (adjointComp T).domain) :
              Lp ℝ 2 (ν : Measure E))⟫_ℝ)
        atTop
        (𝓝
          ((1 + ρ * P) * ⟪adjointComp T F,
            ((F : (adjointComp T).domain) :
              Lp ℝ 2 (ν : Measure E))⟫_ℝ)) := by
    simpa using
      (tendsto_const_nhds.mul (hAF.inner hFn))

  have hright :
      Tendsto
        (fun n => (P + ‖Covariance.operator (ν : Measure E)‖) * ‖adjointComp T (Fn n)‖ ^ 2)
        atTop
        (𝓝 ((P + ‖Covariance.operator (ν : Measure E)‖) * ‖adjointComp T F‖ ^ 2)) := by
    simpa using tendsto_const_nhds.mul (hAF.norm.pow 2)

  have hlim :
      (1 + ρ * P) * ⟪adjointComp T F,
        ((F : (adjointComp T).domain) :
          Lp ℝ 2 (ν : Measure E))⟫_ℝ ≤
        (P + ‖Covariance.operator (ν : Measure E)‖) * ‖adjointComp T F‖ ^ 2 :=
    le_of_tendsto_of_tendsto' hleft hright hle

  change
    (1 + ρ * P) * ‖T ⟨F, F.2.2⟩‖ ^ 2 ≤
      (P + ‖Covariance.operator (ν : Measure E)‖) * ‖adjointComp T F‖ ^ 2

  calc
    (1 + ρ * P) * ‖T ⟨F, F.2.2⟩‖ ^ 2 =
        (1 + ρ * P) * ⟪adjointComp T F,
          ((F : (adjointComp T).domain) :
            Lp ℝ 2 (ν : Measure E))⟫_ℝ := by
      rw [hinner F]
    _ ≤ (P + ‖Covariance.operator (ν : Measure E)‖) * ‖adjointComp T F‖ ^ 2 := hlim

/-- Integrated generator curvature gives the finite-time variance bound. -/
theorem norm_center_sq_sub_le_of_generator_curvature {ρ : ℝ} (hρ : 0 < ρ)
    (hcurvature : ∀ y : (adjointComp
      (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi)).domain,
      ρ * ‖hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi ⟨y, y.2.2⟩‖ ^ 2 ≤
        ‖adjointComp (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi) y‖ ^ 2)
    (u : (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi).domain) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖L2.center ν (u : Lp ℝ 2 (ν : Measure E))‖ ^ 2 -
        ‖L2.center ν
          (HeatSemigroup.operator m (ContinuousLinearMap.id ℝ E) hν hi ht u)‖ ^ 2 ≤
      (1 - Real.exp (-2 * ρ * t)) / ρ *
        ‖hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi u‖ ^ 2 := by
  let T := hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi
  let hT := hν.closedWeightedOperator_isClosed m (ContinuousLinearMap.id ℝ E) hi
  let hd := hν.dense_domain_closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi

  let c : T.domain :=
    ⟨L2.center ν (u : Lp ℝ 2 (ν : Measure E)),
      center_mem_closedWeightedOperator_domain m hν hi u⟩

  have hcurv :
      ∀ y : (adjointComp T).domain,
        ρ * ‖T ⟨y, y.2.2⟩‖ ^ 2 ≤ ‖adjointComp T y‖ ^ 2 := by
    intro y
    exact hcurvature y

  have hkey :=
    Generated.norm_sq_sub_norm_apply_sq_le T hT hd hρ hcurv c ht

  have hcenter :
      L2.center ν
          (HeatSemigroup.operator m (ContinuousLinearMap.id ℝ E) hν hi ht
            (u : Lp ℝ 2 (ν : Measure E))) =
        HeatSemigroup.operator m (ContinuousLinearMap.id ℝ E) hν hi ht
          (L2.center ν (u : Lp ℝ 2 (ν : Measure E))) := by
    exact HeatSemigroup.center_operator m (ContinuousLinearMap.id ℝ E) hν hi ht
      (u : Lp ℝ 2 (ν : Measure E))

  rw [hcenter]

  change
    ‖(c : Lp ℝ 2 (ν : Measure E))‖ ^ 2 -
        ‖Generated.apply T hT hd t c‖ ^ 2 ≤
      (1 - Real.exp (-2 * ρ * t)) / ρ *
        ‖T u‖ ^ 2

  have hTc :
      T c = T u := by
    simpa [c, T] using
      (closedWeightedOperator_center m hν hi u)

  rw [hTc] at hkey
  exact hkey

include hνU hU in
/-- Ergodicity turns integrated generator curvature into a form-domain gap. -/
theorem norm_center_sq_le_inv_of_generator_curvature {ρ : ℝ} (hρ : 0 < ρ)
    (hcurvature : ∀ y : (adjointComp
      (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi)).domain,
      ρ * ‖hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi ⟨y, y.2.2⟩‖ ^ 2 ≤
        ‖adjointComp (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi) y‖ ^ 2)
    (u : (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi).domain) :
    ‖L2.center ν (u : Lp ℝ 2 (ν : Measure E))‖ ^ 2 ≤
      ρ⁻¹ * ‖hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi u‖ ^ 2 := by
  let T := hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi
  let hT := hν.closedWeightedOperator_isClosed m (ContinuousLinearMap.id ℝ E) hi
  let hd := hν.dense_domain_closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi

  let a : ℝ :=
    ‖L2.center ν (u : Lp ℝ 2 (ν : Measure E))‖ ^ 2
  let b : ℝ → ℝ := fun t =>
    ‖L2.center ν (Generated.apply T hT hd t u)‖ ^ 2
  let d : ℝ := ‖T u‖ ^ 2

  have hpointwise : ∀ t : ℝ, 0 ≤ t → a ≤ ρ⁻¹ * d + b t := by
    intro t ht
    have hmain := norm_center_sq_sub_le_of_generator_curvature m hν hi hρ hcurvature u ht
    change
      ‖L2.center ν (u : Lp ℝ 2 (ν : Measure E))‖ ^ 2 -
          ‖L2.center ν (Generated.apply T hT hd t u)‖ ^ 2 ≤
        (1 - Real.exp (-2 * ρ * t)) / ρ * ‖T u‖ ^ 2 at hmain

    have hnum : 1 - Real.exp (-2 * ρ * t) ≤ (1 : ℝ) := by
      linarith [Real.exp_nonneg (-2 * ρ * t)]

    have hcoef :
        (1 - Real.exp (-2 * ρ * t)) / ρ ≤ ρ⁻¹ := by
      calc
        (1 - Real.exp (-2 * ρ * t)) / ρ ≤ 1 / ρ :=
          div_le_div_of_nonneg_right hnum hρ.le
        _ = ρ⁻¹ := by rw [one_div]

    have hmul :
        (1 - Real.exp (-2 * ρ * t)) / ρ * ‖T u‖ ^ 2 ≤
          ρ⁻¹ * ‖T u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

    dsimp [a, b, d]
    linarith

  have hb :
      Tendsto (fun t : ℝ => b t) atTop (𝓝 0) := by
    have hnorm :=
      tendsto_norm_center_apply m hν hi hνU hU
        (u : Lp ℝ 2 (ν : Measure E))
    have hnorm' :
        Tendsto
          (fun t : ℝ =>
            ‖L2.center ν (Generated.apply T hT hd t u)‖ ^ 2)
          atTop (𝓝 0) := by
      simpa [T, hT, hd] using hnorm.pow 2
    simpa [b] using hnorm'

  have hsum :
      Tendsto (fun t : ℝ => ρ⁻¹ * d + b t)
        atTop (𝓝 (ρ⁻¹ * d)) := by
    simpa using tendsto_const_nhds.add hb

  have hsum_nat :
      Tendsto (fun n : ℕ => ρ⁻¹ * d + b (n : ℝ))
        atTop (𝓝 (ρ⁻¹ * d)) := by
    exact hsum.comp tendsto_natCast_atTop_atTop

  have hev :
      ∀ᶠ n : ℕ in atTop, a ≤ ρ⁻¹ * d + b (n : ℝ) := by
    filter_upwards [] with n
    exact hpointwise (n : ℝ) (by positivity)

  have hlim : a ≤ ρ⁻¹ * d :=
    ge_of_tendsto hsum_nat hev

  change a ≤ ρ⁻¹ * d
  exact hlim

include hνU hU in
/-- Integrated curvature yields a smooth-test Poincaré inequality, using proved
heat-flow ergodicity and the closed-gradient comparison. -/
theorem smoothTest_holds_of_generator_curvature {r : ℝ} (hr : 0 < r)
    (hcurvature : ∀ y : (adjointComp
      (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi)).domain,
      r * ‖hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi ⟨y, y.2.2⟩‖ ^ 2 ≤
        ‖adjointComp (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi) y‖ ^ 2) :
    Poincare.SmoothTest.Holds (ν : Measure E) r⁻¹ := by
  let C : NNReal := ⟨r⁻¹, (inv_pos.mpr hr).le⟩
  have hbound : Poincare.LocalSlope.Intrinsic.constant ν ≤ (C : ENNReal) :=
    literatureConstant_le_of_gap m hν hi C
      (norm_center_sq_le_inv_of_generator_curvature m hν hi hνU hU hr hcurvature)
  apply (Poincare.SmoothTest.holds_iff_ambient ν C).2
  apply (Poincare.SmoothGradient.Ambient.holds_iff_constant_le ν C).2
  rw [← Poincare.SmoothTest.constant_eq_ambient, smoothTest_constant_eq_localSlope hν]
  exact hbound

include hν hi hνU hU hP hH in
/-- A valid positive Poincaré constant improves by the covariance-sensitive
fraction `(P + ‖Cov ν‖) / (1 + ρP)`. -/
theorem improved_poincare_step (hρ : 0 < ρ) (hPpos : 0 < P) :
    Poincare.SmoothTest.Holds (ν : Measure E)
      ((P + ‖Covariance.operator (ν : Measure E)‖) / (1 + ρ * P)) := by
  have hnum : 0 < 1 + ρ * P := by positivity
  have hden : 0 < P + ‖Covariance.operator (ν : Measure E)‖ :=
    add_pos_of_pos_of_nonneg hPpos (norm_nonneg _)
  have hcurv : ∀ y : (adjointComp
      (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi)).domain,
      ((1 + ρ * P) / (P + ‖Covariance.operator (ν : Measure E)‖)) *
        ‖hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi ⟨y, y.2.2⟩‖ ^ 2 ≤
      ‖adjointComp (hν.closedWeightedOperator m (ContinuousLinearMap.id ℝ E) hi) y‖ ^ 2 := by
    intro y
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    simpa only [mul_comm] using
      improved_bochner_domain m hν hi hνU hU hν.memLp_id_two hP hH y
  have h := smoothTest_holds_of_generator_curvature m hν hi hνU hU
    (div_pos hnum hden) hcurv
  simpa only [inv_div] using h

/-- Improved Lichnerowicz bound for a smooth strongly log-concave density.
The initial Poincaré bound and the second moment are derived, and the optimal
constant is eliminated from the conclusion. -/
theorem improved_smoothTest_holds_sqrt_of_eq_tilted {W : E → ℝ}
    (hνW : (ν : Measure E) = (volume : Measure E).tilted (-W))
    (hW : ContDiff ℝ 2 W) {r : ℝ} (hr : 0 < r)
    (hHess : ∀ x v, r * ‖v‖ ^ 2 ≤ bilinearIteratedFDerivTwo ℝ W x v v) :
    Poincare.SmoothTest.Holds (ν : Measure E)
      (Real.sqrt (‖Covariance.operator (ν : Measure E)‖ / r)) := by
  have hlc : KLS.LogConcave ν := logConcave_of_eq_tilted hνW hW.continuous
    (convexOn_of_hessian_ge hW hr.le hHess)
  have hint : (interior (ν : Measure E).support).Nonempty :=
    interior_support_nonempty_of_eq_tilted (volume : Measure E) hνW
  have hstd := smoothTest_holds_inv_of_eq_tilted hνW hW hr hHess
  let S := Poincare.SmoothGradient.Ambient.constant ν
  have hfinite : S ≠ ⊤ := by
    change Poincare.SmoothGradient.Ambient.constant ν ≠ ⊤
    rw [← Poincare.SmoothTest.constant_eq_ambient]
    exact Poincare.SmoothTest.constant_ne_top_of_holds
      (C := ⟨r⁻¹, (inv_pos.mpr hr).le⟩) hstd
  let P : NNReal := S.toNNReal
  have hPeq : (P : ENNReal) = S := ENNReal.coe_toNNReal hfinite
  have hopt : Poincare.SmoothTest.Holds (ν : Measure E) (P : ℝ) :=
    (Poincare.SmoothTest.holds_iff_ambient ν P).2
      ((Poincare.SmoothGradient.Ambient.holds_iff_constant_le ν P).2 hPeq.ge)
  apply hopt.mono
  by_cases hp : (P : ℝ) = 0
  · rw [hp]
    exact Real.sqrt_nonneg _
  have hpp : 0 < (P : ℝ) := lt_of_le_of_ne P.coe_nonneg (Ne.symm hp)
  have hstep := improved_poincare_step (volume : Measure E) hlc hint hνW hW
    hopt hHess hr hpp
  let Q : NNReal := ⟨_, hstep.constant_nonneg⟩
  have hPQ : (P : ℝ) ≤ (Q : ℝ) := by
    have hle : (P : ENNReal) ≤ (Q : ENNReal) := by
      rw [hPeq]
      exact (Poincare.SmoothGradient.Ambient.holds_iff_constant_le ν Q).1
        ((Poincare.SmoothTest.holds_iff_ambient ν Q).1 hstep)
    exact_mod_cast hle
  change (P : ℝ) ≤ ((P : ℝ) + ‖Covariance.operator (ν : Measure E)‖) /
    (1 + r * (P : ℝ)) at hPQ
  have hnum : 0 < 1 + r * (P : ℝ) := by positivity
  have hmul := (le_div_iff₀ hnum).1 hPQ
  have hsq : (P : ℝ) ^ 2 ≤ ‖Covariance.operator (ν : Measure E)‖ / r := by
    apply (le_div_iff₀ hr).2
    nlinarith
  have hcov : 0 ≤ ‖Covariance.operator (ν : Measure E)‖ / r := by positivity
  have hsqrt := Real.sq_sqrt hcov
  have hsqrt0 := Real.sqrt_nonneg (‖Covariance.operator (ν : Measure E)‖ / r)
  nlinarith

end BirkhoffMix.Localization
