module
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ConditionalProbability

public section
noncomputable section
namespace BirkhoffMix
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Paper normalization, half of mathlib's variation norm. -/
def tv (μ ν : Measure α) : ℝ := tvDist μ ν / 2

def supEventDiff (μ ν : Measure α) : ℝ :=
  ⨆ s : {s : Set α // MeasurableSet s}, |μ.real s - ν.real s|

def Contractive (P : Kernel α β) : Prop :=
  ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    tv (P ∘ₘ μ) (P ∘ₘ ν) ≤ tv μ ν

lemma tv_comm (μ ν : Measure α) : tv μ ν = tv ν μ := by
  simp only [tv, tvDist_comm μ ν]

@[simp] lemma tv_self (μ : Measure α) : tv μ μ = 0 := by simp [tv]

lemma tv_nonneg (μ ν : Measure α) : 0 ≤ tv μ ν :=
  div_nonneg ENNReal.toReal_nonneg (by norm_num)

lemma tv_triangle (μ ν ξ : Measure α) [IsFiniteMeasure ν] :
    tv μ ξ ≤ tv μ ν + tv ν ξ := by
  unfold tv
  linarith [tvDist_triangle μ ν ξ]

variable {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma tv_hahn {s : Set α} (hs : IsHahnDecomposition μ ν s) :
    tv μ ν = ν.real s - μ.real s := by
  rw [tv, hs.tvDist_eq, probReal_compl_eq_one_sub hs.measurableSet,
    probReal_compl_eq_one_sub hs.measurableSet]
  ring

lemma exists_common (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ ρ : Measure α, ρ ≤ μ ∧ ρ ≤ ν ∧ ρ.real Set.univ = 1 - tv μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  refine ⟨μ.restrict s + ν.restrict sᶜ, ?_, ?_, ?_⟩
  · exact (add_le_add le_rfl hs.ge_on_compl).trans_eq
      (Measure.restrict_add_restrict_compl hs.measurableSet)
  · exact (add_le_add hs.le_on le_rfl).trans_eq
      (Measure.restrict_add_restrict_compl hs.measurableSet)
  · rw [measureReal_add_apply, measureReal_restrict_apply_univ,
      measureReal_restrict_apply_univ, probReal_compl_eq_one_sub hs.measurableSet, tv_hahn hs]
    ring

lemma tv_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν ≤ 1 := by
  obtain ⟨ρ, _, _, e⟩ := exists_common μ ν
  exact sub_nonneg.mp (e ▸ (measureReal_nonneg : 0 ≤ ρ.real Set.univ))

lemma tv_le_of_common {ρ : Measure α} (h : ρ ≤ μ) (k : ρ ≤ ν) :
    tv μ ν ≤ 1 - ρ.real Set.univ := by
  have := isFiniteMeasure_of_le μ h
  have ht := tvDist_triangle μ ρ ν
  rw [tvDist_of_ge h, tvDist_of_le k, probReal_univ (μ := μ), probReal_univ (μ := ν)] at ht
  unfold tv
  linarith

lemma event_sub_le_tv {s : Set α} (hs : MeasurableSet s) :
    μ.real s - ν.real s ≤ tv μ ν := by
  obtain ⟨ρ, h, k, e⟩ := exists_common μ ν
  have := isFiniteMeasure_of_le μ h
  have a := ENNReal.toReal_mono (measure_ne_top μ sᶜ) (h sᶜ)
  have b := ENNReal.toReal_mono (measure_ne_top ν s) (k s)
  change ρ.real sᶜ ≤ μ.real sᶜ at a
  change ρ.real s ≤ ν.real s at b
  rw [measureReal_compl hs, probReal_compl_eq_one_sub hs, e] at a
  linarith

lemma abs_event_sub_le_tv {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tv μ ν := by
  apply abs_sub_le_iff.mpr
  exact ⟨event_sub_le_tv hs, (event_sub_le_tv hs).trans_eq (tv_comm ν μ)⟩

lemma tv_eq_supEventDiff (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν = supEventDiff μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition ν μ
  let t : {s : Set α // MeasurableSet s} := ⟨s, hs.measurableSet⟩
  have : Nonempty {s : Set α // MeasurableSet s} := ⟨t⟩
  unfold supEventDiff
  refine le_antisymm ?_ (ciSup_le fun u => abs_event_sub_le_tv u.property)
  refine le_ciSup_of_le ⟨tv μ ν, Set.forall_mem_range.mpr fun u =>
    abs_event_sub_le_tv u.property⟩ t ?_
  rw [tv_comm, tv_hahn hs]
  exact le_abs_self _

private lemma comp_mono (P : Kernel α β) {ρ σ : Measure α} (h : ρ ≤ σ) :
    P ∘ₘ ρ ≤ P ∘ₘ σ := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.bind_apply hs P.aemeasurable, Measure.bind_apply hs P.aemeasurable]
  exact lintegral_mono' h le_rfl

lemma contractive (P : Kernel α β) [IsMarkovKernel P] : Contractive P := by
  intro μ ν _ _
  obtain ⟨ρ, h, k, e⟩ := exists_common μ ν
  refine (tv_le_of_common (comp_mono P h) (comp_mono P k)).trans ?_
  rw [measureReal_def, Measure.comp_apply_univ, ← measureReal_def, e]
  linarith

lemma Contractive.comp {P : Kernel α β} {Q : Kernel β γ} [IsMarkovKernel P]
    (hQ : Contractive Q) (hP : Contractive P) : Contractive (Q ∘ₖ P) := by
  intro μ ν _ _
  simp only [← Measure.comp_assoc]
  exact (hQ _ _).trans (hP μ ν)

lemma tv_cond {s : Set α} (hs : MeasurableSet s) (hp : μ s ≠ 0) :
    tv (cond μ s) μ = μ.real sᶜ := by
  have := cond_isProbabilityMeasure hp
  have h : μ.restrict s ≤ cond μ s := by
    intro t
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left' (ENNReal.one_le_inv.mpr prob_le_one)
  rw [probReal_compl_eq_one_sub hs]
  refine le_antisymm ((tv_le_of_common h Measure.restrict_le_self).trans_eq ?_) ?_
  · rw [measureReal_restrict_apply_univ]
  · have e : (cond μ s).real s = 1 := by
      rw [measureReal_def, cond_apply_self hp (measure_ne_top μ s), ENNReal.toReal_one]
    rw [← e]
    exact event_sub_le_tv hs

lemma tv_density (h : μ ≪ ν) :
    tv μ ν = (∫ x, |1 - (μ.rnDeriv ν x).toReal| ∂ν) / 2 := by
  rw [tv, tvDist_eq_integral_abs_rnDeriv_of_ac h]

lemma tv_singular (h : μ ⟂ₘ ν) : tv μ ν = 1 := by
  rw [tv, tvDist_of_mutuallySingular h, probReal_univ, probReal_univ]
  norm_num

lemma tv_dirac [MeasurableSingletonClass α] {x y : α} (h : x ≠ y) :
    tv (Measure.dirac x) (Measure.dirac y) = 1 := by
  apply tv_singular
  exact ⟨{y}, measurableSet_singleton y, by simp [h], by simp⟩

section Finite
variable [Fintype α] [MeasurableSingletonClass α]

omit [Fintype α] in
private lemma sum_diff (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Finset α) :
    ∑ x ∈ s, (μ.real {x} - ν.real {x}) = μ.real s - ν.real s := by
  rw [Finset.sum_sub_distrib, sum_measureReal_singleton, sum_measureReal_singleton]

lemma tv_eq_sum_pos (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν = ∑ x, max (μ.real {x} - ν.real {x}) 0 := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isHahnDecomposition ν μ
    rw [tv_comm, tv_hahn hs, ← Set.coe_toFinset s, ← sum_diff]
    exact (Finset.sum_le_sum fun x _ => le_max_left _ (0 : ℝ)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_right _ _)
  · let t := Finset.univ.filter fun x => 0 ≤ μ.real {x} - ν.real {x}
    have h := event_sub_le_tv (μ := μ) (ν := ν) (Set.Finite.measurableSet t.finite_toSet)
    rw [← sum_diff] at h
    unfold t at h
    rw [Finset.sum_filter] at h
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) h
    split
    · exact (max_eq_left (by assumption)).le
    · exact (max_eq_right (le_of_not_ge (by assumption))).le

lemma tv_eq_half_sum (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν = (∑ x, |μ.real {x} - ν.real {x}|) / 2 := by
  have e : (∑ x, |μ.real {x} - ν.real {x}|) = tv μ ν + tv ν μ := by
    rw [tv_eq_sum_pos, tv_eq_sum_pos, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases le_total (μ.real {x}) (ν.real {x}) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h), zero_add, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h), add_zero]
  rw [e, tv_comm ν μ]
  ring

end Finite
end BirkhoffMix
