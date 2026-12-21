module
public import BirkhoffMix.Reflect
public import BirkhoffMix.Stochastic
import all BirkhoffMix.Uniform
import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.BoundedVariation
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Algebra.BigOperators.Fin
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.QuadraticVariation

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability TauCeti.Finance
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {k : ℕ}

/-- Energy in the physical coordinates of the table with margins k. -/
def energyQ (y : E k) : ℝ := ‖y‖ ^ 2 / (k : ℝ) ^ 2

def energyGamma (k : ℕ) : ℝ := (d k : ℝ) / (k : ℝ) ^ 2

def meanPush (l : E k) : ℝ := (∑ p, l p) / (k : ℝ) ^ 2

theorem energyQ_nonneg (y : E k) : 0 ≤ energyQ y := by unfold energyQ; positivity

theorem energyQ_le (hk : 0 < k) {y : E k} (hy : y ∈ Body k k) :
    energyQ y ≤ k :=
  (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mpr (body_norm_sq_le hy)

theorem energyGamma_le (hk : 0 < k) : energyGamma k ≤ 1 := by
  rw [energyGamma, div_le_iff₀ (by positivity), one_mul]
  unfold d
  exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le k 1) 2

theorem proj_body_apply (hk : 0 < k) {y : E k} (hy : y ∈ Body k k) (p : Cell k) :
    «Π» k y p = y p - 1 := by
  obtain ⟨i,j⟩ := p
  have ht : total y = (k : ℝ)^2 := by simp [total, hy.2.1, sq]
  rw [proj_apply, hy.2.1, hy.2.2, ht, div_self (by positivity), div_self (by positivity)]
  ring

section Boundary
variable {Z : ℝ → E k} {v : Cell k → StieltjesFunction ℝ}
  (hsupp : ∀ p, (v p).measure.support ⊆ {t | Z t p = 0})
include hsupp

theorem boundary_zero (p : Cell k) (s t : ℝ) :
    ∫ r in Ioc s t, Z r p ∂(v p).measure = 0 := by
  have he : (fun r => Z r p) =ᵐ[(v p).measure] fun _ => 0 :=
    by filter_upwards [Measure.support_mem_ae] with r hr using hsupp p hr
  rw [integral_congr_ae (ae_restrict_of_ae he), integral_zero]

theorem boundary_work (hk : 0 < k) (hy : ∀ r, Z r ∈ Body k k) {s t : ℝ} (hst : s ≤ t) :
    (∑ p, ∫ r in Ioc s t, «Π» k (Z r) p ∂(v p).measure) =
      -(k : ℝ)^2 * (meanPush (WithLp.toLp 2 fun p => v p t) -
        meanPush (WithLp.toLp 2 fun p => v p s)) := by
  have he (p : Cell k) : ∫ r in Ioc s t, «Π» k (Z r) p ∂(v p).measure =
      -(v p t - v p s) := by
    have ha : (fun r => «Π» k (Z r) p) =ᵐ[(v p).measure] fun _ => (-1 : ℝ) := by
      filter_upwards [Measure.support_mem_ae] with r hr
      have hz : Z r p = 0 := hsupp p hr
      rw [proj_body_apply hk (hy r), hz, zero_sub]
    rw [integral_congr_ae (ae_restrict_of_ae ha), setIntegral_const, smul_eq_mul,
      Measure.real_def, StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr
        ((v p).mono hst))]
    ring
  simp_rw [he]
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, meanPush, meanPush]
  simp only
  field_simp

end Boundary

section Energy
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Cell k → ℝ≥0 → Ω → ℝ}
  {Y : ℝ≥0 → Ω → E k}

/-- Integrand against the independent variance-two entries, after moving the
orthogonal projection from the noise to the state. -/
def energyIntegrand (Y : ℝ≥0 → Ω → E k) (p : Cell k) (t : ℝ≥0) (ω : Ω) : ℝ :=
  2 / (k : ℝ)^2 * «Π» k (Y t ω) p

theorem energyIntegrand_sq_le (hk : 0 < k) (hy : ∀ t ω, Y t ω ∈ Body k k)
    (t : ℝ≥0) (ω : Ω) :
    ∑ p, energyIntegrand Y p t ω ^ 2 ≤ 4 / (k : ℝ) := by
  simp only [energyIntegrand, mul_pow, ← Finset.mul_sum, ← norm_sq]
  have hn : ‖«Π» k (Y t ω)‖ ≤ ‖Y t ω‖ := (V k).norm_starProjection_apply_le _
  have hb := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (body_norm_sq_le (hy t ω))
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp
  ring

theorem energy_quadVar_le (hk : 0 < k) (hy : ∀ t ω, Y t ω ∈ Body k k)
    (hc : ∀ ω, Continuous (Y · ω)) (T : ℝ≥0) (ω : Ω) :
    multiItoQuadVar (energyIntegrand Y) T ω ≤ T * (4 / (k : ℝ)) := by
  have hi (p : Cell k) : IntegrableOn (fun s => energyIntegrand Y p s ω ^ 2)
      (Ioc 0 T) nnvolume := by
    have hm : Continuous (fun s => energyIntegrand Y p s ω ^ 2) := by
      unfold energyIntegrand
      fun_prop
    exact (hm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp only [multiItoQuadVar_apply, itoQuadVar_apply]
  rw [← integral_finsetSum _ fun p _ => hi p]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  refine (integral_mono (integrable_finsetSum _ fun p _ => hi p)
    (integrable_const (4 / (k : ℝ))) (fun s => energyIntegrand_sq_le hk hy s ω)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]

def energySup (N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun t => |N t ω|) '' Icc 0 T)

theorem energy_doob (hk : 0 < k) (hy : ∀ t ω, Y t ω ∈ Body k k)
    (hc : ∀ ω, Continuous (Y · ω))
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hw : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω))
    (hi : ∀ i, BrownianIntegrable ℱ P (energyIntegrand Y i)) :
    Integrable (fun ω => energySup (rateTwoIto hW (energyIntegrand Y)) (3 * k) ω ^ 2) P ∧
    ∫ ω, energySup (rateTwoIto hW (energyIntegrand Y)) (3 * k) ω ^ 2 ∂P ≤ 96 := by
  have := hW.isProbabilityMeasure
  let T : ℝ≥0 := 3 * k
  obtain ⟨hm, hm', _⟩ := rateTwoIto_properties hW hw hi
  constructor
  · have hl : MemLp (rateTwoIto hW (energyIntegrand Y) T) 2 P :=
      hW.memLp_indepMultiIto hw (fun i => (hi i).const_mul (Real.sqrt 2)) T
    have hs := hm.memLp_sSup_Icc_norm
      (hm'.mono fun _ hω t _ => hω.continuousWithinAt)
      (show (1 : ℝ) < 2 by norm_num) (T := T) (by simpa using hl)
    norm_num only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] at hs
    exact hs.integrable_sq
  · refine (rateTwoIto_maximal_square hW hw hi T).trans ?_
    have hb := integral_mono (hW.integrable_multiItoQuadVar hw hi T)
      (integrable_const (T * (4 / (k : ℝ)) : ℝ)) (energy_quadVar_le hk hy hc T)
    rw [integral_const, probReal_univ, one_smul] at hb
    unfold T at hb
    push_cast at hb
    have h : 3 * (k : ℝ) * (4 / k) = 12 := by field_simp; ring
    rw [h] at hb
    linarith

theorem energyIntegrand_brownianIntegrable [IsProbabilityMeasure P]
    (hk : 0 < k) (hy : ∀ t ω, Y t ω ∈ Body k k)
    (hc : ∀ ω, Continuous (Y · ω)) (ha : StronglyAdapted ℱ Y) (p : Cell k) :
    BrownianIntegrable ℱ P (energyIntegrand Y p) := by
  have hm : StronglyAdapted ℱ (energyIntegrand Y p) := by
    intro t
    have hfun : Continuous (fun y : E k => 2 / (k : ℝ)^2 * «Π» k y p) := by fun_prop
    exact hfun.comp_stronglyMeasurable (ha t)
  have hp := hm.isStronglyPredictable_of_continuous (by
    intro ω
    unfold energyIntegrand
    fun_prop)
  have hone : BrownianIntegrable ℱ P (fun _ _ => (1 : ℝ)) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  have hb (t : ℝ≥0) (ω : Ω) : ‖energyIntegrand Y p t ω‖ ≤ Real.sqrt (4 / (k : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact (Finset.single_le_sum (f := fun q => energyIntegrand Y q t ω ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)).trans (energyIntegrand_sq_le hk hy t ω)
  simpa only [one_mul] using hone.mul_of_bound hp _ hb

/-- Continuous martingale version of the energy noise, with the dimension-free Doob bound. -/
theorem energy_martingale (hk : 0 < k) (hy : ∀ t ω, Y t ω ∈ Body k k)
    (hc : ∀ ω, Continuous (Y · ω)) (ha : StronglyAdapted ℱ Y)
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hw : ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω)) :
    let N := rateTwoIto hW (energyIntegrand Y)
    Martingale N ℱ P ∧ (∀ᵐ ω ∂P, Continuous (N · ω)) ∧ N 0 =ᵐ[P] 0 ∧
    Integrable (fun ω => energySup N (3 * k) ω ^ 2) P ∧
    ∫ ω, energySup N (3 * k) ω ^ 2 ∂P ≤ 96 := by
  have := hW.isProbabilityMeasure
  have hi := energyIntegrand_brownianIntegrable (P := P) hk hy hc ha
  obtain ⟨hm, hcont, hz⟩ := rateTwoIto_properties hW hw hi
  exact ⟨hm, hcont, hz, energy_doob hk hy hc hW hw hi⟩

end Energy


/-- Simultaneous increment identity, in the time variable of the variance-two driver. -/
def EnergyIdentity {Ω : Type*} (Y L : ℝ≥0 → Ω → E k) (N : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ u v : ℝ≥0, u ≤ v →
    energyQ (Y v ω) - energyQ (Y u ω) =
      2 * energyGamma k * ((v : ℝ) - u) -
        2 * (meanPush (L v ω) - meanPush (L u ω)) + N v ω - N u ω

theorem meanPush_le_of_energy {Ω : Type*} {Y L : ℝ≥0 → Ω → E k} {N : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hk : 0 < k) (hy : Y 0 ω ∈ Body k k) (hl : L 0 ω = 0) (hn : N 0 ω = 0)
    (hc : Continuous (N · ω)) (he : EnergyIdentity Y L N ω)
    (hb : |energySup N (3 * k) ω| ≤ 3 * (k : ℝ)) :
    meanPush (L (3 * k) ω) ≤ 5 * (k : ℝ) := by
  let T : ℝ≥0 := 3 * k
  have hs : |N T ω| ≤ energySup N T ω :=
    le_csSup (isCompact_Icc.image hc.abs).bddAbove ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩
  have hN : N T ω ≤ 3 * (k : ℝ) := (le_abs_self _).trans (hs.trans ((le_abs_self _).trans hb))
  have h := he 0 T (zero_le)
  rw [hn, hl, show meanPush (0 : E k) = 0 by simp [meanPush],
    NNReal.coe_zero, show (T : ℝ) = 3 * k by simp [T]] at h
  have hg := mul_le_mul_of_nonneg_right (energyGamma_le hk) (Nat.cast_nonneg (α := ℝ) k)
  linarith [energyQ_le hk hy, energyQ_nonneg (Y T ω)]

section Uniform
variable {Start Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : (k : ℕ) → Start k → Measure (Ω k)} [∀ k x, IsProbabilityMeasure (P k x)]
  {N : (k : ℕ) → Start k → ℝ≥0 → Ω k → ℝ}

theorem energySup_uniformOp
    (h : ∀ k, 0 < k → ∀ x,
      Integrable (fun ω => energySup (N k x) (3 * k) ω ^ 2) (P k x) ∧
      ∫ ω, energySup (N k x) (3 * k) ω ^ 2 ∂P k x ≤ 96) :
    UniformOp P (fun k x => energySup (N k x) (3 * k)) (fun _ => 1) := by
  intro ε hε
  by_cases ht : ε = ∞
  · exact ⟨0, le_rfl, Eventually.of_forall fun k x => ht ▸ le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' ht
  let C := Real.sqrt (96 / ε.toReal)
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  intro x
  obtain ⟨hi, hb⟩ := h k hk x
  have hm := (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg _) hi (C ^ 2)).trans hb
  rw [show C ^ 2 = 96 / ε.toReal from Real.sq_sqrt (by positivity)] at hm
  refine (measure_mono (show {ω | C * 1 < |energySup (N k x) (3 * k) ω|} ⊆
    {ω | C ^ 2 ≤ energySup (N k x) (3 * k) ω ^ 2} from ?_)).trans ?_
  · intro ω hω
    simp only [mem_ofPred, mul_one] at hω
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hω.le 2).trans_eq (sq_abs _)
  · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mp
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hm
    unfold Measure.real at hm
    rw [show C ^ 2 = 96 / ε.toReal from Real.sq_sqrt (by positivity)]
    linarith

omit [∀ k x, IsProbabilityMeasure (P k x)] in
theorem meanPush_highProb
    {Y L : (k : ℕ) → Start k → ℝ≥0 → Ω k → E k}
    (ht : UniformOp P (fun k x => energySup (N k x) (3 * k)) (fun _ => 1))
    (he : ∀ k, 0 < k → ∀ x, ∀ᵐ ω ∂P k x,
      Y k x 0 ω ∈ Body k k ∧ L k x 0 ω = 0 ∧ N k x 0 ω = 0 ∧
      Continuous (N k x · ω) ∧ EnergyIdentity (Y k x) (L k x) (N k x) ω) :
    HighProb P (fun k x => {ω | meanPush (L k x (3 * k) ω) ≤ 5 * (k : ℝ)}) := by
  intro ε hε
  obtain ⟨C, _, hC⟩ := ht ε hε
  filter_upwards [hC, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C)] with k h hk hck
  intro x
  refine (measure_mono_ae ?_).trans (h x)
  filter_upwards [he k hk x] with ω hω
  obtain ⟨hy, hl, hn, hc, hid⟩ := hω
  intro hbad
  by_contra! hsmall
  apply hbad
  apply meanPush_le_of_energy hk hy hl hn hc hid
  linarith [Nat.cast_nonneg (α := ℝ) k]

end Uniform

/-- The diagonal sum of the projection, before the variance-rate factor two. -/
theorem energy_projection_trace (hk : 0 < k) :
    (∑ p : Cell k, «Π» k (cellUnit p.1 p.2) p) = (d k : ℝ) := by
  have he (p : Cell k) : «Π» k (cellUnit p.1 p.2) p = (1 - 1 / (k : ℝ)) ^ 2 := by
    obtain ⟨i,j⟩ := p
    simp [proj_cellUnit]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Cell,
    Fintype.card_prod, Fintype.card_fin, d, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hk, Nat.cast_one]
  field_simp

section Partition
variable {Y A L : ℝ≥0 → E k}

/-- Left sums before normalization by the number of cells. -/
def energyLeftSum (Y F : ℝ≥0 → E k) (τ : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ⟪«Π» k (Y (τ i)), F (τ (i + 1)) - F (τ i)⟫

def energySquareSum (Y : ℝ≥0 → E k) (τ : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ‖Y (τ (i + 1)) - Y (τ i)‖ ^ 2

/-- Pathwise telescoping, with no exceptional set depending on partition times. -/
theorem energy_partition
    (he : ∀ s t, Y t - Y s = «Π» k (A t - A s) + «Π» k (L t - L s))
    (τ : ℕ → ℝ≥0) (n : ℕ) :
    ‖Y (τ n)‖ ^ 2 - ‖Y (τ 0)‖ ^ 2 =
      2 * energyLeftSum Y A τ n + 2 * energyLeftSum Y L τ n + energySquareSum Y τ n := by
  rw [← Finset.sum_range_sub (fun i => ‖Y (τ i)‖ ^ 2) n]
  unfold energyLeftSum energySquareSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let s := τ i
  let t := τ (i + 1)
  have h := norm_add_sq_real (Y s) (Y t - Y s)
  rw [add_sub_cancel, he s t, inner_add_right, ← proj_symmetric, ← proj_symmetric] at h
  rw [he]
  change ‖Y t‖ ^ 2 - ‖Y s‖ ^ 2 = _
  dsimp [s, t] at *
  linarith

/-- Pass to a common converging subsequence of the noise, push and quadratic sums. -/
theorem energy_increment_of_limits (hk : 0 < k)
    (he : ∀ s t, Y t - Y s = «Π» k (A t - A s) + «Π» k (L t - L s))
    {s t : ℝ≥0} {τ : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hs : ∀ j, τ j 0 = s) (ht : ∀ j, τ j (n j) = t)
    {m : ℝ}
    (ha : Tendsto (fun j => 2 / (k : ℝ)^2 * energyLeftSum Y A (τ j) (n j)) atTop (𝓝 m))
    (hl : Tendsto (fun j => energyLeftSum Y L (τ j) (n j)) atTop
      (𝓝 (-(k : ℝ)^2 * (meanPush (L t) - meanPush (L s)))))
    (hq : Tendsto (fun j => energySquareSum Y (τ j) (n j)) atTop
      (𝓝 (2 * (d k : ℝ) * ((t : ℝ) - s)))) :
    energyQ (Y t) - energyQ (Y s) =
      2 * energyGamma k * ((t : ℝ) - s) - 2 * (meanPush (L t) - meanPush (L s)) + m := by
  have hlim := (ha.add (hl.const_mul (2 / (k : ℝ)^2))).add (hq.div_const ((k : ℝ)^2))
  have hval : energyQ (Y t) - energyQ (Y s) =
      m + 2 / (k : ℝ)^2 * (-(k : ℝ)^2 * (meanPush (L t) - meanPush (L s))) +
        2 * (d k : ℝ) * ((t : ℝ) - s) / (k : ℝ)^2 := by
    apply tendsto_nhds_unique _ hlim
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    have h := energy_partition he (τ j) (n j)
    rw [ht, hs] at h
    unfold energyQ
    rw [← sub_div, h]
    ring
  rw [hval, energyGamma]
  field_simp
  ring

end Partition

open Reflection

def driverVector (k : ℕ) (t : ℝ≥0) (w : Driver k) (i : Cell k) : ℝ :=
  standardDriver (fun s (b : Driver k) => b s) i t w

theorem driverVector_measurable (k : ℕ) (t : ℝ≥0) : StronglyMeasurable (driverVector k t) := by
  apply Continuous.stronglyMeasurable
  unfold driverVector standardDriver
  fun_prop

def driverFiltration (k : ℕ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Driver k)) :=
  Filtration.natural (driverVector k) (driverVector_measurable k)

def freezeDriver (t : ℝ≥0) (w : Driver k) : Driver k :=
  ⟨fun s => w (min s t), by fun_prop⟩

theorem freezeDriver_measurable (k : ℕ) (t : ℝ≥0) :
    Measurable[driverFiltration k t] (freezeDriver (k := k) t) := by
  have aux {Ω : Type} {m : MeasurableSpace Ω} (f : Ω → Driver k)
      (hf : ∀ s, Measurable[m] fun w => f w s) : Measurable[m] f :=
    ContinuousMap.measurable_iff_eval.mpr hf
  refine aux (m := driverFiltration k t) _ ?_
  intro s
  have ha : StronglyAdapted (driverFiltration k) (driverVector k) :=
    Filtration.stronglyAdapted_natural (driverVector_measurable k)
  have hm : Measurable[driverFiltration k t] (driverVector k (min s t)) :=
    ((ha _).mono ((driverFiltration k).mono (min_le_right s t))).measurable
  have he : (fun w : Driver k => freezeDriver t w s) =
      (fun w => Real.sqrt 2 • (WithLp.toLp 2 (driverVector k (min s t) w) : E k)) := by
    funext w
    ext p
    change w (min s t) p = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * w (min s t) p)
    rw [mul_inv_cancel_left₀ (by positivity)]
  rw [he]
  have hc : Continuous (fun x : Cell k → ℝ => Real.sqrt 2 • (WithLp.toLp 2 x : E k)) :=
    (continuous_const (y := Real.sqrt 2)).smul (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ))
  exact hc.measurable.comp hm

namespace ReflectedRealization
variable {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k} {Z L : Driver k → ℝ → E k}
  (h : ReflectedRealization k P μ z Z L)
include h

theorem stronglyAdapted :
    StronglyAdapted (driverFiltration k) (fun t w => Z w (t : ℝ)) := by
  intro t
  have he : (fun w => Z w (t : ℝ)) = (fun w => Z w (t : ℝ)) ∘ freezeDriver t := by
    funext w
    exact (h.causal w (freezeDriver t w) t fun s hs => by
      change w s = w (min s t)
      rw [min_eq_left hs.2]).1
  change StronglyMeasurable[driverFiltration k t] (fun w => Z w (t : ℝ))
  rw [he]
  exact ((h.measurable t).fst.comp (freezeDriver_measurable k t)).stronglyMeasurable

theorem energy_boundary_work (hk : 0 < k) (w : Driver k) {s t : ℝ≥0} (hst : s ≤ t) :
    (∑ p, ∫ r in Ioc (s : ℝ) (t : ℝ), «Π» k (Z w r) p ∂((h.pushes w).stieltjes p).measure) =
      -(k : ℝ)^2 * (meanPush (L w t) - meanPush (L w s)) := by
  have he (u : ℝ≥0) : (WithLp.toLp 2 (fun p => (h.pushes w).stieltjes p u) : E k) = L w u := by
    ext p
    change L w (max 0 (u : ℝ)) p = L w u p
    rw [max_eq_right (show (0 : ℝ) ≤ (u : ℝ) from u.2)]
  rw [boundary_work (h.support w) hk (h.inside w) (show (s : ℝ) ≤ t from hst), he, he]

theorem energy_partition_ae :
    ∀ᵐ w ∂μ, ∀ (τ : ℕ → ℝ≥0) (n : ℕ),
      ‖Z w (τ n)‖ ^ 2 - ‖Z w (τ 0)‖ ^ 2 =
        2 * energyLeftSum (fun t => Z w t) w τ n +
        2 * energyLeftSum (fun t => Z w t) (fun t => L w t) τ n +
        energySquareSum (fun t => Z w t) τ n := by
  filter_upwards [h.equation] with w hw
  intro τ n
  refine energy_partition (Y := fun t => Z w t) (A := w) (L := fun t => L w t) ?_ τ n
  intro s t
  rw [hw, hw, map_sub, map_sub]
  abel


/-- Canonical energy martingale driven by the standardised raw coordinates. -/
def energyNoise : ℝ≥0 → Driver k → ℝ :=
  rateTwoIto (h.noise.standardDriver_filtered_natural (driverVector_measurable k))
    (energyIntegrand (fun t w => Z w t))

theorem energyNoise_properties (hk : 0 < k) :
    Martingale h.energyNoise (driverFiltration k) μ ∧
    (∀ᵐ w ∂μ, Continuous (h.energyNoise · w)) ∧ h.energyNoise 0 =ᵐ[μ] 0 ∧
    Integrable (fun w => energySup h.energyNoise (3 * k) w ^ 2) μ ∧
    ∫ w, energySup h.energyNoise (3 * k) w ^ 2 ∂μ ≤ 96 := by
  refine energy_martingale hk (fun t w => h.inside w t)
    (fun w => (h.continuous w).comp NNReal.continuous_coe) h.stronglyAdapted
    (h.noise.standardDriver_filtered_natural (driverVector_measurable k)) ?_
  intro i
  exact Eventually.of_forall fun w =>
    continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp w.continuous)

end ReflectedRealization

/-- The dyadic grid extended past its final index for the range sums. -/
def energyGrid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := i * T / (2 : ℝ≥0) ^ n

theorem energyGrid_fin (T : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n + 1)) :
    energyGrid T n i = uniformNNRealGrid T n i := by
  rw [uniformNNRealGrid_apply, energyGrid]

theorem energyLeftSum_cells (Y F : ℝ≥0 → E k) (T : ℝ≥0) (n : ℕ) :
    energyLeftSum Y F (energyGrid T n) (2 ^ n) =
      ∑ p, leftItoSum (fun t => «Π» k (Y t) p) (fun t => F t p) (uniformNNRealGrid T n) := by
  rw [energyLeftSum, ← Fin.sum_univ_eq_sum_range]
  simp only [leftItoSum_def, PiLp.inner_apply, Real.inner_apply, uniformNNRealGrid_apply,
    energyGrid, Fin.val_castSucc, Fin.val_succ, PiLp.sub_apply]
  rw [Finset.sum_comm]

/-- If the regulator increases on a grid cell, the state hits zero there.
Uniform continuity then bounds the left endpoint by the modulus on the mesh. -/
theorem tendsto_push_left_zero {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Monotone g)
    (hflat : ∀ s t, s ≤ t → (∀ u ∈ Ioc s t, f u ≠ 0) → g t = g s) (T : ℝ≥0) :
    Tendsto (fun n => leftItoSum f g (uniformNNRealGrid T n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := g T - g 0
  have hb : 0 ≤ b := sub_nonneg.mpr (hg bot_le)
  let a := ε / (b + 1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hf.continuousOn) a ha
  have ht : Tendsto (fun n => (partitionMesh (uniformNNRealGrid T n) : ℝ)) atTop (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_partitionMesh_uniformNNRealGrid T)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  let τ := uniformNNRealGrid T n
  have hτ : IsGridPartition T τ := isGridPartition_uniformNNRealGrid T n
  rw [Real.dist_eq, sub_zero, leftItoSum_def]
  calc
    _ ≤ ∑ i : Fin (2 ^ n), a * (g (τ i.succ) - g (τ i.castSucc)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hi := hτ.monotone (Fin.castSucc_le_succ i)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hg hi))]
      by_cases he : g (τ i.succ) = g (τ i.castSucc)
      · change |f (τ i.castSucc)| * (g (τ i.succ) - g (τ i.castSucc)) ≤ _
        rw [he, sub_self, mul_zero, mul_zero]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hg hi))
      have hx := mt (hflat _ _ hi) he
      push Not at hx
      obtain ⟨u, hu, hz⟩ := hx
      have hd : dist (τ i.castSucc) u < δ := by
        rw [dist_comm, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1.le))]
        exact (sub_le_sub_right (NNReal.coe_le_coe.mpr hu.2) _).trans_lt
          ((coe_sub_coe_le_partitionMesh hτ.monotone i).trans_lt hn)
      have hm := hmod _ (hτ.mem_Icc i.castSucc) u ⟨bot_le, hu.2.trans (hτ.mem_Icc i.succ).2⟩ hd
      rw [Real.dist_eq, hz, sub_zero] at hm
      exact hm.le
    _ = a * b := by
      rw [← Finset.mul_sum, Fin.sum_univ_succ_sub_castSucc (fun i : Fin (2 ^ n + 1) => g (τ i)),
        hτ.last_eq, hτ.zero_eq]
    _ < ε := by
      have he : a * (b + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith

theorem tendsto_energy_noise_scalar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W μ) (hc : ∀ᵐ ω ∂μ, Continuous (W · ω))
    (hi : BrownianIntegrable ℱ μ H) (hh : ∀ ω, Continuous (H · ω)) (T : ℝ≥0) :
    TendstoInMeasure μ
      (fun n ω => leftItoSum (H · ω) (W · ω) (uniformNNRealGrid T n))
      atTop (hW.itoIntegral H T) := by
  have hone : LocallyBrownianIntegrable ℱ μ (fun _ _ => (1 : ℝ)) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hlim := hW.tendstoInMeasure_leftItoSum_localItoIntegral_of_isCadlag
    hc hi.isStronglyPredictable.stronglyAdapted (fun ω => (hh ω).isCadlag) hone
    (isGridPartition_uniformNNRealGrid T)
    (NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_partitionMesh_uniformNNRealGrid T))
  refine hlim.congr (fun n => ?_) ?_
  · filter_upwards [hW.localItoIntegral_one_indist hc] with ω hω
    have he (t : ℝ≥0) : hW.localItoIntegral (fun _ _ => 1) t ω = W t ω := hω t
    simp only [he]
  · have hleft : leftLimProcess H = H := by
      ext t ω
      exact (hh ω).continuousWithinAt.leftLim_eq
    simp only [hleft, mul_one]
    exact (hW.localItoIntegral_eq_itoIntegral_indist hc hi).ae_eq_eval T

namespace ReflectedRealization
variable {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k} {Z L : Driver k → ℝ → E k}
  (h : ReflectedRealization k P μ z Z L)
include h

theorem tendsto_push_sum (hk : 0 < k) (T : ℝ≥0) (w : Driver k) :
    Tendsto (fun n => energyLeftSum (fun t => Z w t) (fun t => L w t) (energyGrid T n) (2 ^ n))
      atTop (𝓝 (-(k : ℝ)^2 * (meanPush (L w T) - meanPush (L w 0)))) := by
  let g (p : Cell k) (t : ℝ≥0) := L w t p
  let f (p : Cell k) (t : ℝ≥0) := Z w t p
  have hlim (p : Cell k) := tendsto_push_left_zero (f := f p) (g := g p)
    ((PiLp.continuous_apply 2 _ p).comp ((h.continuous w).comp NNReal.continuous_coe))
    (fun s t hst => (h.pushes w).mono p s.2 t.2 hst)
    (by
      intro s t hst hu
      apply (h.pushes w).flat p _ _ s.2 hst
      intro r hr
      have hr0 := s.2.trans hr.1.le
      have hu' := hu ⟨r, hr0⟩ ⟨hr.1, hr.2⟩
      exact hu') T
  have hcell (p : Cell k) : Tendsto
      (fun n => leftItoSum (fun t : ℝ≥0 => «Π» k (Z w t) p) (g p) (uniformNNRealGrid T n))
      atTop (𝓝 (-(g p T - g p 0))) := by
    rw [← zero_sub]
    refine ((hlim p).sub_const (g p T - g p 0)).congr' (Eventually.of_forall fun n => ?_)
    have hq := isGridPartition_uniformNNRealGrid T n
    have he (t : ℝ≥0) : «Π» k (Z w t) p = f p t - 1 := proj_body_apply hk (h.inside w t) p
    simp only [leftItoSum_def, he, sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ_sub_castSucc (fun i : Fin (2 ^ n + 1) => g p (uniformNNRealGrid T n i)),
      hq.last_eq, hq.zero_eq]
  simp_rw [energyLeftSum_cells]
  have htot : -(k : ℝ)^2 * (meanPush (L w T) - meanPush (L w 0)) =
      ∑ p, -(g p T - g p 0) := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, meanPush, meanPush]
    simp only [g, NNReal.coe_zero]
    field_simp
  rw [htot]
  exact tendsto_finsetSum _ fun p _ => hcell p

theorem tendsto_noise_sum (hk : 0 < k) (T : ℝ≥0) :
    TendstoInMeasure μ
      (fun n w => 2 / (k : ℝ)^2 *
        energyLeftSum (fun t => Z w t) w (energyGrid T n) (2 ^ n))
      atTop (h.energyNoise T) := by
  let H := energyIntegrand (k := k) (fun t w => Z w t)
  let J := fun p t w => Real.sqrt 2 * H p t w
  let W := standardDriver (fun t (w : Driver k) => w t)
  have hW := h.noise.standardDriver_filtered_natural (driverVector_measurable k)
  have := hW.isProbabilityMeasure
  have hcont (w : Driver k) : Continuous (fun t : ℝ≥0 => Z w t) :=
    (h.continuous w).comp NNReal.continuous_coe
  have hint (p : Cell k) : BrownianIntegrable (driverFiltration k) μ (J p) :=
    (energyIntegrand_brownianIntegrable (P := μ) hk (fun t w => h.inside w t)
      hcont h.stronglyAdapted p).const_mul _
  have hc (p : Cell k) : ∀ᵐ w ∂μ, Continuous (W p · w) :=
    Eventually.of_forall fun w =>
      continuous_const.mul ((PiLp.continuous_apply 2 _ p).comp w.continuous)
  have hj (p : Cell k) (w : Driver k) : Continuous (J p · w) := by
    have h' := hcont w
    exact continuous_const.mul (continuous_const.mul
      ((PiLp.continuous_apply 2 _ p).comp ((«Π» k).continuous.comp h')))
  have hs := tendstoInMeasure_finset_sum_real Finset.univ (fun p _ =>
    tendsto_energy_noise_scalar (hW.coord_isFilteredPreBrownianReal p) (hc p) (hint p) (hj p) T)
  refine hs.congr (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
  · dsimp only
    rw [energyLeftSum_cells, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [leftItoSum_def, leftItoSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [J, H, energyIntegrand, standardDriver]
    field_simp
  · rw [energyNoise, rateTwoIto, indepMultiIto_apply]

end ReflectedRealization

/-- Along a unit tangent vector the normalized raw driver is standard Brownian. -/
theorem RawBM.tangentBrownian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ℝ≥0 → Ω → E k} (h : RawBM μ A) {b : V k} (hb : ‖b‖ = 1) :
    IsBrownianReal (fun t w => ⟪(Real.sqrt 2)⁻¹ • b.val, A t w⟫) μ := by
  let c := (Real.sqrt 2)⁻¹ • b.val
  refine ⟨(h.linear_isGaussianProcess c).isPreBrownianReal_of_covariance
    (h.linear_integral c) ?_, h.linear_continuous c⟩
  intro s t hst
  rw [h.linear_covariance, min_eq_left hst, real_inner_self_eq_norm_sq]
  have hn : ‖b.val‖ = 1 := hb
  simp only [c, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

namespace ReflectedRealization
variable {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k} {Z L : Driver k → ℝ → E k}
  (h : ReflectedRealization k P μ z Z L)
include h

theorem push_continuous (w : Driver k) : Continuous (fun t : ℝ≥0 => L w t) :=
  (h.pushes w).continuous.comp_continuous NNReal.continuous_coe (fun t => t.2)

theorem push_variation (T : ℝ≥0) (w : Driver k) (c : E k) :
    BoundedVariationOn (fun t : ℝ≥0 => ⟪c, z⟫ + ⟪c, L w t⟫) (Icc 0 T) := by
  have hconst (r : ℝ) : BoundedVariationOn (fun _ : ℝ≥0 => r) (Icc 0 T) :=
    (monotone_const.monotoneOn _).boundedVariationOn (C := |r|) (fun _ _ => le_rfl)
  have hv (p : Cell k) : BoundedVariationOn (fun t : ℝ≥0 => L w t p) (Icc 0 T) := by
    have hm : Monotone (fun t : ℝ≥0 => L w t p) :=
      fun s t hst => (h.pushes w).mono p s.2 t.2 hst
    simpa only [univ_inter] using (hm.monotoneOn univ).locallyBoundedVariationOn
      0 T (mem_univ _) (mem_univ _)
  have hsum (s : Finset (Cell k)) :
      BoundedVariationOn (fun t : ℝ≥0 => ∑ p ∈ s, c p * L w t p) (Icc 0 T) := by
    induction s using Finset.induction_on with
    | empty => simpa using hconst 0
    | @insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      exact ((hconst (c p)).mul (hv p)).add ih
  have he (t : ℝ≥0) : ⟪c, L w t⟫ = ∑ p, c p * L w t p := by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [he]
  exact (hconst _).add (hsum _)

/-- One normalized tangent coordinate, including its continuous finite-variation part. -/
theorem tangent_quadraticSum {b : V k} (hb : ‖b‖ = 1) (T : ℝ≥0) :
    TendstoInMeasure μ (fun n =>
      quadraticSum (fun t w => ⟪(Real.sqrt 2)⁻¹ • b.val, Z w t⟫) (uniformNNRealGrid T n))
      atTop (fun _ => (T : ℝ)) := by
  let c := (Real.sqrt 2)⁻¹ • b.val
  let D := fun (t : ℝ≥0) (w : Driver k) => ⟪c, z⟫ + ⟪c, L w t⟫
  have hq := isGridPartition_uniformNNRealGrid T
  have hm (t : ℝ≥0) : AEStronglyMeasurable (D t) μ :=
    (measurable_const.add ((continuous_const.inner continuous_id :
      Continuous (fun x : E k => ⟪c, x⟫)).measurable.comp (h.measurable t).snd)).aestronglyMeasurable
  have hd (w : Driver k) : ContinuousOn (D · w) (Icc 0 T) ∧
      BoundedVariationOn (D · w) (Icc 0 T) :=
    ⟨(continuous_const.add (continuous_const.inner (h.push_continuous w))).continuousOn,
      h.push_variation T w c⟩
  have hv := brownian_quadraticVariation_add_boundedVariation
    (D := D) (grid := uniformNNRealGrid T) (h.noise.tangentBrownian hb)
    (fun n => (hq n).monotone) (fun n => (hq n).zero_eq) (fun n => (hq n).last_eq)
    (δ := fun n => (partitionMesh (uniformNNRealGrid T n) : ℝ))
    (fun n i => by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (NNReal.coe_le_coe.mpr ((hq n).monotone (Fin.castSucc_le_succ i))))]
      exact coe_sub_coe_le_partitionMesh (hq n).monotone i)
    (NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_partitionMesh_uniformNNRealGrid T))
    (fun n i => hm _) (Eventually.of_forall hd)
  refine hv.congr (fun n => ?_) (Eventually.of_forall fun _ => by simp)
  filter_upwards [h.equation] with w hw
  have hp : «Π» k c = c :=
    Submodule.starProjection_eq_self_iff.mpr ((V k).smul_mem _ b.property)
  have he (t : ℝ≥0) : ⟪c, Z w t⟫ = ⟪c, w t⟫ + D t w := by
    rw [hw, inner_add_right, inner_add_right, ← proj_symmetric, ← proj_symmetric, hp]
    unfold D
    ring
  change quadraticSum (fun t w => ⟪c, w t⟫ + D t w) _ w =
    quadraticSum (fun t w => ⟪c, Z w t⟫) _ w
  simp only [quadraticSum_def, he]

/-- Parseval on the tangent space counts exactly d independent variance-two directions. -/
theorem half_square_sum (T : ℝ≥0) :
    TendstoInMeasure μ
      (fun n w => energySquareSum (fun t => Z w t) (energyGrid T n) (2 ^ n) / 2)
      atTop (fun _ => (d k : ℝ) * T) := by
  let b := stdOrthonormalBasis ℝ (V k)
  have hs := tendstoInMeasure_finset_sum_real Finset.univ
    (fun i _ => h.tangent_quadraticSum (b.norm_eq_one i) T)
  refine hs.congr (fun n => ?_) (Eventually.of_forall fun w => ?_)
  · filter_upwards [h.equation] with w hw
    have he (t s : ℝ≥0) : Z w t - Z w s ∈ V k := by
      rw [hw, hw, add_sub_add_comm, add_sub_add_left_eq_sub]
      exact (V k).add_mem ((V k).sub_mem (proj_mem _) (proj_mem _))
        ((V k).sub_mem (proj_mem _) (proj_mem _))
    have hp (t s : ℝ≥0) :
        (∑ i, (⟪(Real.sqrt 2)⁻¹ • (b i).val, Z w t⟫ -
          ⟪(Real.sqrt 2)⁻¹ • (b i).val, Z w s⟫)^2) = ‖Z w t - Z w s‖ ^ 2 / 2 := by
      simp only [← inner_sub_right]
      simp only [real_inner_smul_left, mul_pow, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum]
      have hb := b.sum_sq_inner_right (⟨_, he t s⟩ : V k)
      rw [div_eq_inv_mul]
      exact congrArg (fun x : ℝ => (2 : ℝ)⁻¹ * x) hb
    simp only [quadraticSum_def]
    rw [Finset.sum_comm, energySquareSum, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp]
    simp only [uniformNNRealGrid_apply, Fin.val_succ, Fin.val_castSucc, energyGrid]
  · simp [finrank_V]

theorem energy_at_time (hk : 0 < k) (T : ℝ≥0) :
    ∀ᵐ w ∂μ, energyQ (Z w T) - energyQ (Z w 0) =
      2 * energyGamma k * T - 2 * (meanPush (L w T) - meanPush (L w 0)) + h.energyNoise T w := by
  obtain ⟨a, ha, hA⟩ := (h.tendsto_noise_sum hk T).exists_seq_tendsto_ae
  obtain ⟨b, hb, hB⟩ := ((h.half_square_sum T).comp ha.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h.equation, hA, hB] with w hw h1 h2
  have he (s t : ℝ≥0) : Z w t - Z w s =
      «Π» k (w t - w s) + «Π» k (L w t - L w s) := by
    rw [hw, hw, map_sub, map_sub]
    abel
  let m := fun j => a (b j)
  have hm : Tendsto m atTop atTop := ha.tendsto_atTop.comp hb.tendsto_atTop
  have hq : Tendsto (fun j => energySquareSum (fun t => Z w t)
      (energyGrid T (m j)) (2 ^ m j)) atTop (𝓝 (2 * (d k : ℝ) * ((T : ℝ) - (0 : ℝ≥0)))) := by
    rw [NNReal.coe_zero, sub_zero, mul_assoc]
    refine (h2.const_mul 2).congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_apply, m, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  have he' := energy_increment_of_limits (Y := fun t => Z w t) (A := w)
    (L := fun t => L w t) hk he (s := 0) (t := T)
    (τ := fun j => energyGrid T (m j)) (n := fun j => 2 ^ m j)
    (fun j => by simp [energyGrid])
    (fun j => by simp [energyGrid, mul_comm])
    (h1.comp hb.tendsto_atTop) ((h.tendsto_push_sum hk T w).comp hm) hq
  simpa only [NNReal.coe_zero, sub_zero] using he'

/-- The energy identity holds outside a single null set, simultaneously for all intervals. -/
theorem energy_identity (hk : 0 < k) :
    ∀ᵐ w ∂μ, EnergyIdentity (fun t w => Z w t) (fun t w => L w t) h.energyNoise w := by
  let Q := fun (t : ℝ≥0) (w : Driver k) => energyQ (Z w t) - energyQ (Z w 0)
  let R := fun (t : ℝ≥0) (w : Driver k) => 2 * energyGamma k * t -
    2 * (meanPush (L w t) - meanPush (L w 0)) + h.energyNoise t w
  have hQ : ∀ᵐ w ∂μ, Continuous (Q · w) := by
    refine Eventually.of_forall fun w => ?_
    have hc := (h.continuous w).comp NNReal.continuous_coe
    exact (hc.norm.pow 2 |>.div_const _).sub continuous_const
  have hR : ∀ᵐ w ∂μ, Continuous (R · w) := by
    filter_upwards [(h.energyNoise_properties hk).2.1] with w hw
    have hp : Continuous (fun t : ℝ≥0 => meanPush (L w t)) :=
      (continuous_finsetSum _ fun p _ =>
        (PiLp.continuous_apply 2 _ p).comp (h.push_continuous w)).div_const _
    exact ((continuous_const.mul NNReal.continuous_coe).sub
      (continuous_const.mul (hp.sub continuous_const))).add hw
  have hi := (indist_iff_forall_ae_eq hQ hR).mpr (fun t => h.energy_at_time hk t)
  filter_upwards [hi] with w hw
  intro u v _
  have hu := hw u
  have hv := hw v
  dsimp only [Q, R] at hu hv
  dsimp only
  linarith

end ReflectedRealization

/-- Chapter 9, Lemma ito. The index of starting points can depend on the dimension.
For dimensions excluded by the model one may take an empty index type. -/
theorem ito_uniform {Start : ℕ → Type*}
    {P : (k : ℕ) → Start k → HeatKernel k}
    {μ : (k : ℕ) → Start k → Measure (Driver k)}
    {z : (k : ℕ) → Start k → E k}
    {Z L : (k : ℕ) → Start k → Driver k → ℝ → E k}
    (h : ∀ (k : ℕ) (x : Start k), ReflectedRealization k (P k x) (μ k x) (z k x) (Z k x) (L k x)) :
    ∃ N : (k : ℕ) → Start k → ℝ≥0 → Driver k → ℝ,
      (∀ k, 0 < k → ∀ x, Martingale (N k x) (driverFiltration k) (μ k x) ∧
        ∀ᵐ w ∂μ k x, Continuous (N k x · w) ∧ N k x 0 w = 0 ∧
          EnergyIdentity (fun t w => Z k x w t) (fun t w => L k x w t) (N k x) w) ∧
      UniformOp μ (fun k x => energySup (N k x) (3 * k)) (fun _ => 1) ∧
      HighProb μ (fun k x => {w | meanPush (L k x w ((3 * k : ℝ≥0) : ℝ)) ≤ 5 * (k : ℝ)}) := by
  let N := fun k x => (h k x).energyNoise
  have hprob (k : ℕ) (x : Start k) : IsProbabilityMeasure (μ k x) :=
    ((h k x).noise.standardDriver_filtered_natural (driverVector_measurable k)).isProbabilityMeasure
  have ht : UniformOp μ (fun k x => energySup (N k x) (3 * k)) (fun _ => 1) :=
    energySup_uniformOp (P := μ) (N := N) fun k hk x => ((h k x).energyNoise_properties hk).2.2.2
  refine ⟨N, ?_, ht, ?_⟩
  · intro k hk x
    obtain ⟨hm, hc, hz, _⟩ := (h k x).energyNoise_properties hk
    refine ⟨hm, ?_⟩
    filter_upwards [hc, hz, (h k x).energy_identity hk] with w hw hw' he
    exact ⟨hw, hw', he⟩
  · refine meanPush_highProb (P := μ) (N := N) (Y := fun k x t w => Z k x w t)
      (L := fun k x t w => L k x w t) ht ?_
    intro k hk x
    obtain ⟨_, hc, hz, _⟩ := (h k x).energyNoise_properties hk
    filter_upwards [hc, hz, (h k x).energy_identity hk] with w hw hw' he
    exact ⟨(h k x).inside w _, ((h k x).pushes w).zero, hw', hw, he⟩

end BirkhoffMix
