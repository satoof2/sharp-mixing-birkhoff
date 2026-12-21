module
public import BirkhoffMix.Slide
import all BirkhoffMix.Uniform

@[expose] public section
noncomputable section
namespace BirkhoffMix.Restart
open Reflection MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology

variable {k : ℕ} {Y : ℝ → E k} {κ C : ℝ} {u v : ℝ≥0}

/-- Maximum in physical units, before dividing by the margin. -/
def P (Y : ℝ → E k) (t : ℝ≥0) := (k : ℝ) * Increment.M Y t

def W (Y : ℝ → E k) (t : ℝ≥0) := P Y t + 9/16 * energyQ (Y t)

def β : ℝ := (9/16) / (1+9/16)

lemma beta_eq : β = 9/25 := by norm_num [β]
lemma beta_lt_one : β < 1 := by norm_num [β]

def RestartBound (k : ℕ) (f : ℝ≥0 → ℝ) (κ C : ℝ) : Prop :=
  ∀ u v : ℝ≥0, u ≤ v → v ≤ 3*k →
    f v ≤ max (f u - κ*((v : ℝ)-u) + C*log k) (C*log k / (1-β))

lemma cell_le (Y : ℝ → E k) (t : ℝ≥0) (p : Cell k) : Y t p ≤ P Y t := by
  have hk : 0 < k := Fin.pos p.1
  rw [P,mul_comm,← div_le_iff₀ (by positivity : 0 < (k : ℝ)),Increment.M,
    dite_eq_left (show (Finset.univ : Finset (Cell k)).Nonempty from ⟨p,Finset.mem_univ _⟩)]
  exact Finset.le_sup' (fun q => Y t q / k) (Finset.mem_univ p)

lemma max_cell (hk : 0 < k) (Y : ℝ → E k) (t : ℝ≥0) :
    ∃ p : Cell k, P Y t = Y t p := by
  have ne : (Finset.univ : Finset (Cell k)).Nonempty :=
    ⟨(⟨0,hk⟩,⟨0,hk⟩),Finset.mem_univ _⟩
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' ne (fun p => Y t p / k)
  exact ⟨p,by rw [P,Increment.M,dite_eq_left ne,hp,mul_div_cancel₀ _ (by positivity)]⟩

lemma energy_le_P (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k) (t : ℝ≥0) :
    energyQ (Y t) ≤ P Y t := by
  have ht : (∑ p, Y t p) = (k : ℝ)^2 := by
    rw [Fintype.sum_prod_type]
    change ∑ i, rowSum (Y t) i = _
    simp [(hy t).2.1, sq]
  rw [energyQ,div_le_iff₀ (by positivity : 0 < (k : ℝ)^2),norm_sq,← ht,Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (cell_le Y t p) ((hy t).1 p)

lemma P_le_W (Y : ℝ → E k) (t : ℝ≥0) : P Y t ≤ W Y t :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (energyQ_nonneg _))

lemma W_le (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k) (t : ℝ≥0) :
    W Y t ≤ 25/16 * P Y t := by
  unfold W
  linarith [energy_le_P hk hy t]

lemma energy_fraction (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k) (t : ℝ≥0) :
    9/16 * energyQ (Y t) ≤ β * W Y t := by
  rw [beta_eq,W]
  linarith [energy_le_P hk hy t]

lemma continuous_W (hc : Continuous Y) : Continuous (W Y) := by
  have hm : Continuous (Increment.M Y) := by
    unfold Increment.M
    split
    · exact Continuous.finset_sup'_apply (f := fun p : Cell k => fun t : ℝ≥0 =>
        Y t p / k) ‹_› (fun _ _ => by fun_prop)
    · exact continuous_const
  unfold W P energyQ
  fun_prop

/-- Maximize after subtracting the remaining drift to the fixed terminal time.
The maximizing cell only has to be followed back to its own last zero. -/
theorem interval_bound (hk : 0 < k) (hc : Continuous Y) (hy : ∀ t, Y t ∈ Body k k)
    (hκ : 0 ≤ κ) (hs : Slide.slide κ C (fun t => Y t))
    (huv : u ≤ v) (hv : v ≤ 3*k) :
    ∀ t ∈ Icc u v, W Y t - κ*((v : ℝ)-t) ≤
      max (W Y u - κ*((v : ℝ)-u) + C*log k) (C*log k / (1-β)) := by
  let F := fun t : ℝ≥0 => W Y t - κ*((v : ℝ)-t)
  have hF : Continuous F := (continuous_W hc).sub
    (continuous_const.mul (continuous_const.sub NNReal.continuous_coe))
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr huv) hF.continuousOn
  obtain ⟨p,hp⟩ := max_cell hk Y w
  obtain ⟨s,hst,hs₀,hpos⟩ := Increment.last_zero hc p hw.1
  have hslide := hs s w hst.2 (hw.2.trans hv) p
    (fun t ht => lt_of_le_of_ne ((hy t).1 p) (Ne.symm (hpos t ht)))
  intro t ht
  refine (hm ht).trans ?_
  rcases hs₀ with heq | hz
  · subst s
    apply le_max_of_le_left
    unfold F W
    rw [hp]
    linarith only [hslide,cell_le Y u p]
  · apply le_max_of_le_right
    rw [le_div_iff₀ (sub_pos.mpr beta_lt_one)]
    have hprev : F s ≤ F w := hm ⟨hst.1,hst.2.trans hw.2⟩
    have hd := mul_nonneg hκ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hst.2.trans hw.2)))
    have hf := energy_fraction hk hy s
    have hw' : F w = Y w p + 9/16 * energyQ (Y w) - κ*((v : ℝ)-w) := by
      unfold F W
      rw [hp]
    change W Y s - κ*((v : ℝ)-s) ≤ F w at hprev
    rw [beta_eq] at hf ⊢
    rw [hz] at hslide
    linarith only [hslide,hw',hprev,hf,hd]

theorem restart (hk : 0 < k) (hc : Continuous Y) (hy : ∀ t, Y t ∈ Body k k)
    (hκ : 0 ≤ κ) (hs : Slide.slide κ C (fun t => Y t)) :
    RestartBound k (W Y) κ C := by
  intro u v huv hv
  simpa using interval_bound hk hc hy hκ hs huv hv v ⟨huv,le_rfl⟩

/-- All restart and terminal times share the event and constant from Slide. -/
theorem restart_at {S : ℕ → Type*} {ν : (k : ℕ) → S k → Measure (Driver k)}
    {K : (k : ℕ) → S k → HeatKernel k}
    {A : (k : ℕ) → S k → NormalMap k k} {y : (k : ℕ) → S k → V k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (translate k (y k s))
      (fun w => (A k s).Z (y k s,w)) (fun w => (A k s).L (y k s,w))) :
    ∃ C : ℝ, 0 < C ∧ HighProb ν (fun k s => {w |
      RestartBound k (W ((A k s).Z (y k s,w))) (1/4) C}) := by
  obtain ⟨C,hC,hs⟩ := Slide.slide_at h
  refine ⟨C,hC,?_⟩
  intro ε he
  filter_upwards [hs ε he, eventually_gt_atTop 0] with k hk hk' s
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hk s)
  intro w hw
  exact restart hk' ((h k s).continuous w) ((h k s).inside w) (by norm_num) hw

end BirkhoffMix.Restart
