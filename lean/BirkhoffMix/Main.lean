module
public import BirkhoffMix.Threshold
public import BirkhoffMix.Early
public import BirkhoffMix.Upper
import all BirkhoffMix.Threshold
import BirkhoffMix.Harnack

/-!
# Location of mixing on the unit Birkhoff polytope

The profiles are evaluated at the physical time `c / k` for the generator Δ.
The supremum over the closed body is taken separately for each dimension and
time. The critical constant `c = 1/2` is excluded throughout the step limit.

`main` and `ratio` work for any family satisfying the unit-margin Neumann
specification from dimension two on. The logarithmic Cheeger input to
`upper` is kept explicit. The stationary normal laws for `early` come from
the same Neumann kernels. The final statement `mixing_cutoff` specializes
both results to the kernels supplied by Neumann existence.
-/

@[expose] public section
noncomputable section
namespace BirkhoffMix

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- The identity vertex or the supremum over all starting points. -/
inductive MixStart where
  | vertex
  | worst
  deriving DecidableEq

/-- Both distance curves use the normalization of `heatTV` and the real
time parameter of `hit`. Only nonnegative times enter the hitting set. -/
def Fσ (K : (k : ℕ) → HeatKernel k) (σ : MixStart) (k : ℕ) : ℝ → ℝ :=
  match σ with
  | .vertex => identityTV (K k)
  | .worst => worstTV (K k)

/-- The location of the threshold for a fixed level. -/
def HalfLimit (K : (k : ℕ) → HeatKernel k) (σ : MixStart) (α : ℝ) : Prop :=
  Tendsto (fun k : ℕ => (k : ℝ) * hit (Fσ K σ k) α) atTop (𝓝 (1 / 2))

variable {k : ℕ} {P : HeatKernel k} {K : (k : ℕ) → HeatKernel k}

@[simp] theorem Fσ_vertex (K : (k : ℕ) → HeatKernel k) (k : ℕ) :
    Fσ K .vertex k = identityTV (K k) := rfl

@[simp] theorem Fσ_worst (K : (k : ℕ) → HeatKernel k) (k : ℕ) :
    Fσ K .worst k = worstTV (K k) := rfl

section Profiles

private theorem heatTV_unit_le_one (hk : 0 < k) (hP : NeumannSpec k 1 P)
    (t : ℝ) (x : V k) : heatTV P 1 t.toNNReal x ≤ 1 := by
  have := relativeUniform_prob hk one_pos
  have := hP.markov t.toNNReal
  exact tv_le_one _ _

theorem heatTV_le_worstTV (hk : 0 < k) (hP : NeumannSpec k 1 P)
    {x : V k} (hx : x ∈ relativeBody k 1) (t : ℝ) :
    heatTV P 1 t.toNNReal x ≤ worstTV P t := by
  refine le_csSup ⟨1, ?_⟩ (mem_image_of_mem _ hx)
  rintro _ ⟨y, _, rfl⟩
  exact heatTV_unit_le_one hk hP t y

theorem identityTV_le_worstTV (hk : 0 < k) (hP : NeumannSpec k 1 P) (t : ℝ) :
    identityTV P t ≤ worstTV P t :=
  heatTV_le_worstTV hk hP (identityStart_mem k) t

/-- Uniform bounds over all starts are equivalent to bounds on the worst profile. -/
theorem worstTV_le_iff (hk : 0 < k) (hP : NeumannSpec k 1 P) {t b : ℝ} :
    worstTV P t ≤ b ↔ ∀ x ∈ relativeBody k 1, heatTV P 1 t.toNNReal x ≤ b := by
  refine ⟨fun h _ hx => (heatTV_le_worstTV hk hP hx t).trans h, fun h => ?_⟩
  refine csSup_le ⟨_, mem_image_of_mem _ (identityStart_mem k)⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem worstTV_le_one (hk : 0 < k) (hP : NeumannSpec k 1 P) (t : ℝ) :
    worstTV P t ≤ 1 :=
  (worstTV_le_iff hk hP).mpr fun x _ => heatTV_unit_le_one hk hP t x

theorem heatTV_antitone (hk : 0 < k) (hP : NeumannSpec k 1 P)
    {x : V k} (hx : x ∈ relativeBody k 1) :
    AntitoneOn (fun t : ℝ => heatTV P 1 t.toNNReal x) (Ici 0) :=
  fun _ _ _ _ hst => Upper.later hk hP hx (Real.toNNReal_mono hst)

theorem identityTV_antitone (hk : 0 < k) (hP : NeumannSpec k 1 P) :
    AntitoneOn (identityTV P) (Ici 0) :=
  heatTV_antitone hk hP (identityStart_mem k)

theorem worstTV_antitone (hk : 0 < k) (hP : NeumannSpec k 1 P) :
    AntitoneOn (worstTV P) (Ici 0) := by
  intro s hs t ht hst
  exact (worstTV_le_iff hk hP).mpr fun _ hx =>
    (heatTV_antitone hk hP hx hs ht hst).trans (heatTV_le_worstTV hk hP hx s)

/-- Pointwise sandwich in the same dimension and at the same time. -/
theorem Fσ_bounds (hk : 0 < k) (hP : NeumannSpec k 1 (K k)) (σ : MixStart) (t : ℝ) :
    identityTV (K k) t ≤ Fσ K σ k t ∧ Fσ K σ k t ≤ worstTV (K k) t := by
  cases σ with
  | vertex => exact ⟨le_rfl, identityTV_le_worstTV hk hP t⟩
  | worst => exact ⟨identityTV_le_worstTV hk hP t, le_rfl⟩

theorem Fσ_antitone_at (hk : 0 < k) (hP : NeumannSpec k 1 (K k)) (σ : MixStart) :
    AntitoneOn (Fσ K σ k) (Ici 0) := by
  cases σ with
  | vertex => exact identityTV_antitone hk hP
  | worst => exact worstTV_antitone hk hP

theorem Fσ_antitone (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (σ : MixStart)
    (k : ℕ) (hk : 2 ≤ k) : AntitoneOn (Fσ K σ k) (Ici 0) :=
  Fσ_antitone_at (by omega) (hP k hk) σ

theorem worstTV_eq_iSup (P : HeatKernel k) (t : ℝ) :
    worstTV P t = ⨆ x : relativeBody k 1, heatTV P 1 t.toNNReal x.val := by
  rw [worstTV, image_eq_range, sSup_range]

/-- A coarse uniform finite-time bound in each dimension. Independent
coupling with stationarity suffices for reachability of all positive levels.
No asymptotic estimate or isoperimetry is needed here. -/
theorem heatTV_sq_le (hk : 0 < k) (hP : NeumannSpec k 1 P)
    {x : V k} (hx : x ∈ relativeBody k 1) {t : ℝ≥0} (ht : 0 < t) :
    2 * heatTV P 1 t x ^ 2 ≤ (2 * (k : ℝ)) / (4 * t) := by
  have := relativeUniform_prob hk one_pos
  have := hP.markov t
  obtain ⟨μ, hμ, hB⟩ := exists_rawBM_driver k
  have hH : Smoothing.PowerBound 1 P :=
    Harnack.of_stationaryNormalLaw hk one_pos hP hB (hP.stationaryNormalLaw hk one_pos hB)
  have hx' : ∀ᵐ y ∂Measure.dirac x, y ∈ relativeBody k 1 := by
    rw [ae_dirac_eq]
    exact hx
  have hπ : ∀ᵐ y ∂relativeUniform k 1, y ∈ relativeBody k 1 :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k 1).measurableSet) _
  let ρ := (Measure.dirac x).prod (relativeUniform k 1)
  have hb := Smoothing.coupling_bound hP hH hx' hπ ht ρ Measure.fst_prod Measure.snd_prod
  rw [Measure.dirac_bind (P t).measurable x, hP.stationary hk one_pos t] at hb
  have he : InformationTheory.klDiv (P t x) (relativeUniform k 1) ≤
      ENNReal.ofReal ((2 * (k : ℝ)) / (4 * t)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    refine hb.trans (ENNReal.div_le_div_right ?_ _)
    calc
      _ ≤ ∫⁻ _ : V k × V k, ENNReal.ofReal (2 * (k : ℝ)) ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx',
          Measure.quasiMeasurePreserving_snd.ae hπ] with z hz hw
        apply ENNReal.ofReal_le_ofReal
        have hd := body_dist_sq_le (show translate 1 z.1 ∈ Body k 1 from hz)
          (show translate 1 z.2 ∈ Body k 1 from hw)
        change dist z.1.val z.2.val ^ 2 ≤ _
        simpa only [translate, dist_add_left, one_pow, mul_one] using hd
      _ = _ := by simp [ρ]
  exact (pinsker_sq (he.trans_lt ENNReal.ofReal_lt_top).ne).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) he)

theorem worstTV_hitSet_nonempty (hk : 0 < k) (hP : NeumannSpec k 1 P)
    {α : ℝ} (hα : 0 < α) : (hitSet (worstTV P) α).Nonempty := by
  let T := (k : ℝ) / (4 * α ^ 2)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T, hT.le, (worstTV_le_iff hk hP).mpr fun x hx => ?_⟩
  have he := heatTV_sq_le hk hP hx (Real.toNNReal_pos.mpr hT)
  have ht : 2 * (k : ℝ) / (4 * T.toNNReal) = 2 * α ^ 2 := by
    rw [Real.coe_toNNReal _ hT.le]
    unfold T
    field_simp
  rw [ht] at he
  nlinarith

theorem hit_identityTV_le_worstTV (hk : 0 < k) (hP : NeumannSpec k 1 P)
    {α : ℝ} (hα : 0 < α) : hit (identityTV P) α ≤ hit (worstTV P) α :=
  le_csInf (worstTV_hitSet_nonempty hk hP hα) fun t ht =>
    hit_le ht.1 ((identityTV_le_worstTV hk hP t).trans ht.2)

/-- The threshold of the supremum is the supremum of the thresholds.
This does not require choosing a maximizing table or attaining an infimum. -/
theorem hit_worstTV_eq_iSup (hk : 0 < k) (hP : NeumannSpec k 1 P)
    {α : ℝ} (hα : 0 < α) :
    hit (worstTV P) α =
      ⨆ x : relativeBody k 1, hit (fun t : ℝ => heatTV P 1 t.toNNReal x.val) α := by
  have : Nonempty (relativeBody k 1) := ⟨⟨_, identityStart_mem k⟩⟩
  let G := fun (x : relativeBody k 1) (t : ℝ) => heatTV P 1 t.toNNReal x.val
  have he : worstTV P = fun t => ⨆ x, G x t := funext (worstTV_eq_iSup P)
  have hn := worstTV_hitSet_nonempty hk hP hα
  rw [he] at hn ⊢
  exact hit_iSup G (fun x => heatTV_antitone hk hP x.property)
    (fun t _ => ⟨1, forall_mem_range.mpr fun x => heatTV_unit_le_one hk hP t x.val⟩) hn

private theorem unitUniform_singleton (hk : 2 ≤ k) (x : V k) :
    relativeUniform k 1 {x} = 0 := by
  have : Nontrivial (V k) := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ (V k) by
      rw [finrank_V]
      unfold d
      exact Nat.pow_pos (by omega))
  rw [relativeUniform, smul_apply, smul_eq_mul]
  exact mul_eq_zero_of_right _ (nonpos_iff_eq_zero.mp
    ((Measure.restrict_le_self {x}).trans_eq (measure_singleton x)))

/-- At time zero the point mass is singular to the relative volume, even
at a vertex of the segment in dimension one. -/
theorem heatTV_zero (hk : 2 ≤ k) (hP : NeumannSpec k 1 P) {x : V k}
    (hx : x ∈ relativeBody k 1) : heatTV P 1 0 x = 1 := by
  have := relativeUniform_prob (show 0 < k by omega) one_pos
  rw [heatTV, hP.zero x hx, tv_comm]
  exact tv_singular ⟨{x}, measurableSet_singleton x, unitUniform_singleton hk x, by simp⟩

theorem Fσ_zero (hk : 2 ≤ k) (hP : NeumannSpec k 1 (K k)) (σ : MixStart) :
    Fσ K σ k 0 = 1 := by
  have hk₀ : 0 < k := by omega
  have h := Fσ_bounds hk₀ hP σ 0
  have hi : identityTV (K k) 0 = 1 := by
    rw [identityTV, Real.toNNReal_zero, heatTV_zero hk hP (identityStart_mem k)]
  exact le_antisymm (h.2.trans (worstTV_le_one hk₀ hP _)) (hi.ge.trans h.1)

private theorem heatTV_small_time_bound (hk : 0 < k) (hP : NeumannSpec k 1 P)
    {x : V k} (hx : x ∈ relativeBody k 1) {U : Set (V k)} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hb : Metric.ball x r ⊆ U) (t : ℝ≥0) :
    1 - 2 * d k * (t : ℝ) / r ^ 2 - (relativeUniform k 1).real U ≤ heatTV P 1 t x := by
  have := relativeUniform_prob hk one_pos
  have := hP.markov t
  have hmem : ∀ᵐ y ∂P t x, y ∈ relativeBody k 1 := by
    rw [ae_iff]
    exact hP.supported t x hx
  have hc : Continuous (fun y : V k => ‖y - x‖ ^ 2) := by fun_prop
  obtain ⟨C, hC⟩ := (compact_relativeBody k 1).exists_bound_of_continuousOn hc.continuousOn
  have hi := Integrable.of_bound (μ := P t x) hc.aestronglyMeasurable C (hmem.mono hC)
  have hm : (P t x).real Uᶜ ≤ 2 * d k * (t : ℝ) / r ^ 2 := by
    apply (le_div_iff₀' (sq_pos_of_pos hr)).mpr
    have hsub : Uᶜ ⊆ {y | r ^ 2 ≤ ‖y - x‖ ^ 2} := by
      intro y hy
      have hdist : r ≤ dist y x := le_of_not_gt fun h => hy (hb (Metric.mem_ball.mpr h))
      rw [dist_eq_norm] at hdist
      exact pow_le_pow_left₀ hr.le hdist _
    have h₂ := hP.dist_sq_le hk one_pos t hx hx
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h₂
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg r)).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi _).trans h₂)
  rw [probReal_compl_eq_one_sub hU.measurableSet] at hm
  refine le_trans ?_ (event_sub_le_tv (μ := P t x) (ν := relativeUniform k 1) hU.measurableSet)
  linarith only [hm]

/-- The distance from stationarity tends to one at the initial time.
Small open neighborhoods of the initial point have arbitrarily small
equilibrium probability, and the second moment controls the exit probability. -/
theorem heatTV_tendsto_at_zero (hk : 2 ≤ k) (hP : NeumannSpec k 1 P) {x : V k}
    (hx : x ∈ relativeBody k 1) :
    Tendsto (fun t : ℝ => heatTV P 1 t.toNNReal x) (𝓝 0) (𝓝 1) := by
  have hk₀ : 0 < k := by omega
  have := relativeUniform_prob hk₀ one_pos
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb =>
    Eventually.of_forall fun t => (heatTV_unit_le_one hk₀ hP t x).trans_lt hb⟩
  obtain ⟨U, hxU, ho, hU⟩ := Set.exists_isOpen_lt_of_lt {x} (ENNReal.ofReal (1 - a))
    ((unitUniform_singleton hk x).trans_lt (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)))
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho x (hxU (mem_singleton _))
  have hπ : (relativeUniform k 1).real U < 1 - a := ENNReal.toReal_lt_of_lt_ofReal hU
  have hc : Continuous (fun t : ℝ =>
      1 - 2 * d k * (t.toNNReal : ℝ) / r ^ 2 - (relativeUniform k 1).real U) := by
    fun_prop
  have hlim : Tendsto (fun t : ℝ =>
      1 - 2 * d k * (t.toNNReal : ℝ) / r ^ 2 - (relativeUniform k 1).real U)
      (𝓝 0) (𝓝 (1 - (relativeUniform k 1).real U)) := by simpa using hc.tendsto 0
  filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : a < 1 -
    (relativeUniform k 1).real U))] with t ht
  exact ht.trans_le (heatTV_small_time_bound hk₀ hP hx ho hr hb t.toNNReal)

theorem Fσ_hitSet_nonempty (hk : 0 < k) (hP : NeumannSpec k 1 (K k))
    (σ : MixStart) {α : ℝ} (hα : 0 < α) :
    (hitSet (Fσ K σ k) α).Nonempty := by
  obtain ⟨t, ht, ht'⟩ := worstTV_hitSet_nonempty hk hP hα
  exact ⟨t, ht, (Fσ_bounds hk hP σ t).2.trans ht'⟩

/-- Both denominators in the cutoff ratios are positive for every valid
dimension, independently of the Cheeger input. -/
theorem Fσ_hit_pos (hk : 2 ≤ k) (hP : NeumannSpec k 1 (K k))
    (σ : MixStart) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : 0 < hit (Fσ K σ k) α := by
  have hk₀ : 0 < k := by omega
  have hl : Tendsto (identityTV (K k)) (𝓝[>] 0) (𝓝 1) :=
    (heatTV_tendsto_at_zero hk hP (identityStart_mem k)).mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hpos, htv⟩ := (hp.and (hl.eventually (lt_mem_nhds hα.2))).exists
  exact hpos.trans_le (le_hit (Fσ_antitone_at hk₀ hP σ)
    (Fσ_hitSet_nonempty hk₀ hP σ hα.1) hpos.le
    (htv.trans_le (Fσ_bounds hk₀ hP σ t).1))

end Profiles

section Cutoff

/-- The identity-vertex estimate carries over to the full supremum.
No isoperimetric estimate enters the early-time argument. -/
theorem Fσ_early (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (σ : MixStart) :
    EarlyTV (Fσ K σ) := by
  have hI := (early hP (fun k hk => by
    obtain ⟨μ, hμ, hB⟩ := exists_rawBM_driver k
    exact ⟨μ, hB, (hP k hk).stationaryNormalLaw (by omega) one_pos hB⟩)).1
  intro c hc hc'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hI c hc hc') tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (Fσ_bounds (by omega) (hP k hk) σ _).1
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (Fσ_bounds (by omega) (hP k hk) σ _).2.trans (worstTV_le_one (by omega) (hP k hk) _)

/-- The late-time bound is uniform over starting positions and hence
also applies to the identity vertex. -/
theorem Fσ_late (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (hK : IsotropicCheegerBound)
    (σ : MixStart) {c : ℝ} (hc : 1 / 2 < c) :
    Tendsto (fun k : ℕ => Fσ K σ k (c / k)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (upper hP hK hc) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (show 0 ≤ identityTV (K k) (c / k) from tv_nonneg _ _).trans
      (Fσ_bounds (by omega) (hP k hk) σ _).1
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (Fσ_bounds (by omega) (hP k hk) σ _).2

/-- The profile limit at every fixed positive clock value except the critical one. -/
theorem Fσ_tendsto (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (hK : IsotropicCheegerBound)
    (σ : MixStart) (c : ℝ) (hc : 0 < c) (hne : c ≠ 1 / 2) :
    Tendsto (fun k : ℕ => Fσ K σ k (c / k)) atTop (𝓝 (if c < 1 / 2 then 1 else 0)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left hlt]
    exact Fσ_early hP σ c hc hlt
  · rw [ite_eq_right hgt.not_gt]
    exact Fσ_late hP hK σ hgt

theorem Fσ_stepLimit (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (hK : IsotropicCheegerBound)
    (σ : MixStart) : StepLimit (Fσ K σ) :=
  Fσ_tendsto hP hK σ

/-- Location of mixing. All levels are fixed before passing to the limit in dimension. -/
theorem main (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (hK : IsotropicCheegerBound)
    (σ : MixStart) :
    StepLimit (Fσ K σ) ∧ ∀ α ∈ Ioo (0 : ℝ) 1, HalfLimit K σ α := by
  have hs := Fσ_stepLimit hP hK σ
  exact ⟨hs, fun _ hα => hs.tendsto_hit (Fσ_antitone hP σ) hα⟩

/-- Cutoff ratios. The numerator and denominator may have different
starts and different fixed levels. -/
theorem ratio (hP : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (hK : IsotropicCheegerBound)
    (σ τ : MixStart) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => hit (Fσ K σ k) α / hit (Fσ K τ k) β) atTop (𝓝 1) :=
  (Fσ_stepLimit hP hK σ).tendsto_ratio (Fσ_stepLimit hP hK τ)
    (Fσ_antitone hP σ) (Fσ_antitone hP τ) hα hβ

end Cutoff

section UnitKernels

/-- The distance curves on the closed polytope are independent of the chosen
Neumann realization, including at boundary points. -/
theorem Fσ_eq_of_neumannSpec {L : (k : ℕ) → HeatKernel k} (hk : 0 < k)
    (hP : NeumannSpec k 1 (K k)) (hQ : NeumannSpec k 1 (L k)) (σ : MixStart) :
    Fσ K σ k = Fσ L σ k := by
  funext t
  have he : EqOn (heatTV (K k) 1 t.toNNReal) (heatTV (L k) 1 t.toNNReal)
      (relativeBody k 1) := by
    intro x hx
    rw [heatTV, heatTV, hP.eqOn hk one_pos hQ t.toNNReal hx]
  cases σ with
  | vertex => exact he (identityStart_mem k)
  | worst => exact congrArg sSup he.image_eq

/-- Unit-margin Neumann kernels for the physical dimensions. The two
unused indices below two are filled with the identity kernel. -/
def unitHeatKernel (k : ℕ) : HeatKernel k :=
  if hk : 2 ≤ k then (exists_neumannSpec (k := k) (by omega) (a := 1) one_pos).choose
  else fun _ => Kernel.id

theorem unitHeatKernel_spec (k : ℕ) (hk : 2 ≤ k) : NeumannSpec k 1 (unitHeatKernel k) := by
  rw [unitHeatKernel, dite_eq_left hk]
  exact (exists_neumannSpec (k := k) (by omega) (a := 1) one_pos).choose_spec

/-- The location of mixing and the two cutoff ratios for the unit polytope.
Only the dimension-uniform logarithmic Cheeger estimate is an input. -/
theorem mixing_cutoff (hK : IsotropicCheegerBound) :
    (∀ σ, StepLimit (Fσ unitHeatKernel σ) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, HalfLimit unitHeatKernel σ α) ∧
    (∀ (σ : MixStart) (a b : ℝ), 0 < a → a < b → b < 1 →
      Tendsto (fun k => hit (Fσ unitHeatKernel σ k) a / hit (Fσ unitHeatKernel σ k) b)
        atTop (𝓝 1)) ∧
    ∀ a ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun k => hit (worstTV (unitHeatKernel k)) a / hit (identityTV (unitHeatKernel k)) a)
        atTop (𝓝 1) :=
  ⟨main unitHeatKernel_spec hK,
    fun σ _ _ ha hab hb => ratio unitHeatKernel_spec hK σ σ ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩,
    fun _ ha => ratio unitHeatKernel_spec hK .worst .vertex ha ha⟩

end UnitKernels

end BirkhoffMix
