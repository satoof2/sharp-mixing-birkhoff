module
public import BirkhoffMix.Salez
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
@[expose] public section
noncomputable section
namespace BirkhoffMix.Salez
open MeasureTheory Filter Set Reflection
open scoped NNReal Topology
variable {k : ℕ} {b : ℝ} {P : HeatKernel k} {μ : Measure (Driver k)} [IsProbabilityMeasure μ]

private theorem interior_ae :
    ∀ᵐ x ∂relativeUniform k b, relativeBody k b ∈ 𝓝 x := by
  have support : ∀ᵐ x ∂relativeUniform k b, x ∈ relativeBody k b :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k b).measurableSet) _
  have outside : ∀ᵐ x ∂relativeUniform k b, x ∉ frontier (relativeBody k b) := by
    rw [ae_iff]
    simpa using relativeUniform_frontier k b
  filter_upwards [support,outside] with x hx hn
  exact mem_interior_iff_mem_nhds.mp (by
    by_contra h
    exact hn ⟨subset_closure hx,h⟩)

private theorem slope_limit {f : V k → ℝ} {x : V k} {Y : V k → V k}
    (hc : ContinuousAt Y x) (hd : DifferentiableAt ℝ f (Y x))
    (hs : ∀ᶠ y in 𝓝 x, dist (Y y) (Y x) ≤ dist y x) :
    Tendsto (fun y => max (‖f (Y y) - f (Y x)‖ / ‖y-x‖) ‖fderiv ℝ f (Y x)‖)
      (𝓝 x) (𝓝 ‖fderiv ℝ f (Y x)‖) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hs,hc.eventually (hd.hasFDerivAt.isLittleO.def (half_pos he))] with y hy h
  rw [dist_eq_norm,dist_eq_norm] at hy
  let D := fderiv ℝ f (Y x)
  have bound : ‖f (Y y) - f (Y x)‖ ≤ (ε/2 + ‖D‖) * ‖y-x‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity))
    rw [add_mul]
    exact (norm_le_norm_sub_add (f (Y y) - f (Y x)) (D (Y y - Y x))).trans
      (add_le_add h (D.le_opNorm _))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _)),sub_lt_iff_lt_add]
  apply max_lt
  · by_cases e : y = x
    · subst y
      simp only [sub_self,norm_zero,zero_div]
      positivity
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))).mpr bound |>.trans_lt
      (add_lt_add_left (half_lt_self he) _)
  · exact lt_add_of_pos_left _ he

set_option maxHeartbeats 500000 in
/-- Synchronous reflection bounds the derivative of the average by the
average derivative norm, even for tests specified only on the body. -/
theorem gradientBound_lipschitz (hk : 0 < k) (hb : 0 < b)
    (spec : NeumannSpec k b P) (har : DimensionFreeHarnack b P)
    (hs : StationaryNormalLaw b P μ) {f : V k → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (relativeBody k b)) (r : ℝ≥0) (hr : 0 < r)
    {x : V k} (hx : relativeBody k b ∈ 𝓝 x) :
    ‖fderiv ℝ (salezApply P r f) x‖^2 ≤ salezApply P r (fun z => ‖fderiv ℝ f z‖^2) x := by
  obtain ⟨S⟩ := Skorokhod.reflectionNormalMap hk hb
  let Y (y : V k) (w : Driver k) := S.X (y,w) r
  have meas (y) : Measurable (Y y) :=
    (continuous_eval_const r).measurable.comp (S.measurable.comp
      (measurable_const.prodMk measurable_id))
  have law (y) (hy : y ∈ relativeBody k b) : μ.map (Y y) = P r y :=
    S.marginal hk hb spec hs hy r
  have inside (y) (hy : y ∈ relativeBody k b) (w) : Y y w ∈ relativeBody k b :=
    (S.normal (y,w) hy).inside r
  have integ (y) (hy : y ∈ relativeBody k b) : Integrable f (μ.map (Y y)) := by
    rw [law y hy]
    have := spec.markov r
    have h := hf.continuousOn.integrableOn_compact (μ := P r y) (compact_relativeBody k b)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂P r y, z ∈ relativeBody k b from spec.supported r y hy)] at h
  have avg (y) (hy : y ∈ relativeBody k b) :
      salezApply P r f y = ∫ w, f (Y y w) ∂μ := by
    rw [salezApply,← law y hy,integral_map (meas y).aemeasurable (integ y hy).1]
  have int (y) (hy : y ∈ relativeBody k b) : Integrable (fun w => f (Y y w)) μ :=
    (integrable_map_measure (integ y hy).1 (meas y).aemeasurable).mp (integ y hy)
  have h0 := mem_of_mem_nhds hx
  obtain ⟨q,_,_,eq,_⟩ := SalezOrbit.positiveDensity hk hb spec har h0
    (show 0 < (r : ℝ) from hr)
  rw [Real.toNNReal_coe] at eq
  have ac : μ.map (Y x) ≪ relativeUniform k b := by
    rw [law x h0,eq]
    exact withDensity_absolutelyContinuous _ _
  have diff : ∀ᵐ z ∂relativeUniform k b, DifferentiableAt ℝ f z := by
    have rad : ∀ᵐ z ∂relativeUniform k b, z ∈ relativeBody k b →
        DifferentiableWithinAt ℝ f (relativeBody k b) z :=
      Measure.ae_smul_measure (ae_restrict_of_ae hf.ae_differentiableWithinAt_of_mem) _
    filter_upwards [rad,interior_ae (k := k) (b := b)] with z hz hi
    exact (hz (mem_of_mem_nhds hi)).differentiableAt hi
  let G (w : Driver k) := ‖fderiv ℝ f (Y x w)‖
  have gn (w) : 0 ≤ G w := norm_nonneg (fderiv ℝ f (Y x w))
  have gm : Measurable G := ((measurable_fderiv ℝ f).comp (meas x)).norm
  have gb : ∀ᵐ w ∂μ, G w ≤ K := by
    filter_upwards [ae_of_ae_map (meas x).aemeasurable
      (ac.ae_le (interior_ae (k := k) (b := b)))] with w hw
    exact norm_fderiv_le_of_lipschitzOn ℝ hw hf
  have gi : Integrable G μ := (integrable_const (K : ℝ)).mono' gm.aestronglyMeasurable
    (gb.mono fun w hw => by rwa [Real.norm_of_nonneg (gn w)])
  -- The maximum converges even when the directions of reflected increments do not.
  let F (y : V k) (w : Driver k) :=
    max (‖f (Y y w) - f (Y x w)‖ / ‖y-x‖) (G w)
  have fi (y) (hy : y ∈ relativeBody k b) : Integrable (F y) μ :=
    (((int y hy).sub (int x h0)).norm.div_const ‖y-x‖).sup gi
  have lim : Tendsto (fun y => ∫ w, F y w ∂μ) (𝓝 x) (𝓝 (∫ w, G w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ))
      (Eventually.mono hx fun y hy => (fi y hy).1) ?_ (integrable_const _) ?_
    · filter_upwards [hx] with y hy
      filter_upwards [gb] with w hw
      rw [Real.norm_of_nonneg (show 0 ≤ F y w from le_max_of_le_right (gn w))]
      refine max_le ?_ hw
      have bound := (hf.dist_le_mul _ (inside y hy w) _ (inside x h0 w)).trans
        (mul_le_mul_of_nonneg_left (S.synchronous hy h0 w r) K.coe_nonneg)
      rw [dist_eq_norm,dist_eq_norm] at bound
      by_cases e : y = x
      · subst y
        rw [sub_self,norm_zero,zero_div]
        exact K.coe_nonneg
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))).mpr bound
    · filter_upwards [ae_of_ae_map (meas x).aemeasurable (ac.ae_le diff)] with w hw
      exact slope_limit (Y := fun y => Y y w)
        ((S.continuous_start w r).continuousAt hx) hw
        (Eventually.mono hx fun _ hy => S.synchronous hy h0 w r)
  have first : ‖fderiv ℝ (salezApply P r f) x‖ ≤ ∫ w, G w ∂μ := by
    apply le_of_forall_pos_le_add
    intro ε he
    apply norm_fderiv_le_of_lip' ℝ (add_nonneg (integral_nonneg gn) he.le)
    filter_upwards [hx,lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with y hy h
    rw [avg y hy,avg x h0,← integral_sub (int y hy) (int x h0)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
    rw [← integral_mul_const]
    apply integral_mono ((int y hy).sub (int x h0)).norm ((fi y hy).mul_const _)
    intro w
    by_cases e : y = x
    · subst y
      simp
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))).mp (le_max_left _ _)
  have sq : Integrable (fun w => G w ^ 2) μ := by
    apply (integrable_const ((K : ℝ)^2)).mono' (gm.pow_const 2).aestronglyMeasurable
    filter_upwards [gb] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (gn w) hw 2
  rw [salezApply,← law x h0,integral_map (meas x).aemeasurable
    ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable]
  exact (pow_le_pow_left₀ (norm_nonneg (fderiv ℝ (salezApply P r f) x)) first 2).trans
    ((convexOn_pow 2).map_integral_le (f := G) (μ := μ) (continuousOn_pow 2) isClosed_Ici
      (Eventually.of_forall gn) gi sq)

/-- Gradient contraction with constant one for all positive times. -/
theorem gradientBound (hk : 0 < k) (hb : 0 < b) (spec : NeumannSpec k b P)
    (h : RawBM μ (fun t w => w t)) (hs : StationaryNormalLaw b P μ) :
    GradientBound hk hb P := by
  have har := Harnack.of_stationaryNormalLaw hk hb spec h hs
  intro f hf r hr
  obtain ⟨K,hK⟩ := hf.1
  exact (interior_ae (k := k) (b := b)).mono fun _ hx =>
    gradientBound_lipschitz hk hb spec har hs hK r hr hx

end BirkhoffMix.Salez
