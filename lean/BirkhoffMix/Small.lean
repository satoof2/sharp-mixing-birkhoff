module
public import BirkhoffMix.Vanish
public import BirkhoffMix.Restart
import all BirkhoffMix.Uniform

@[expose] public section
noncomputable section
namespace BirkhoffMix.Small
open Reflection Restart Filter MeasureTheory Real Set
open scoped NNReal ENNReal

variable {k : ℕ} {ε C : ℝ} {Y : ℝ → E k}

def late (ε : ℝ) (k : ℕ) : Set ℝ≥0 :=
  {v | (1/2+ε)*k ≤ (v:ℝ) ∧ (v:ℝ) ≤ 2*k}

/-- Physical maximum over the whole late interval. The extra zero gives
value zero on an empty interval and is redundant on nonnegative tables. -/
def lateMax (ε : ℝ) (Y : ℝ → E k) :=
  sSup (insert 0 (P Y '' late ε k))

lemma P_le_margin (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k) (v : ℝ≥0) :
    P Y v ≤ k := by
  obtain ⟨⟨i,j⟩,hp⟩ := max_cell hk Y v
  rw [hp,← (hy v).2.1 i]
  exact Finset.single_le_sum (f := fun l => Y v (i,l)) (fun l _ => (hy v).1 _) (Finset.mem_univ j)

lemma bounded (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k) :
    BddAbove (insert 0 (P Y '' late ε k)) := by
  refine ⟨k,?_⟩
  rintro a (rfl | ⟨v,_,rfl⟩)
  · exact Nat.cast_nonneg _
  · exact P_le_margin hk hy v

lemma lateMax_nonneg (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k) :
    0 ≤ lateMax ε Y :=
  le_csSup (bounded hk hy) (mem_insert _ _)

lemma P_le_lateMax (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k)
    {v : ℝ≥0} (hv : v ∈ late ε k) : P Y v ≤ lateMax ε Y :=
  le_csSup (bounded hk hy) (Or.inr ⟨v,hv,rfl⟩)

lemma cell_le_lateMax (hy : ∀ t, Y t ∈ Body k k) {v : ℝ≥0}
    (hv : v ∈ late ε k) (p : Cell k) : Y v p ≤ lateMax ε Y :=
  (cell_le Y v p).trans (P_le_lateMax (Fin.pos p.1) hy hv)

lemma lateMax_le (hc : 0 ≤ C) (h : ∀ v ∈ late ε k, P Y v ≤ C) :
    lateMax ε Y ≤ C := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro a (rfl | ⟨v,hv,rfl⟩)
  · exact hc
  · exact h v hv

lemma half_bound (hk : 0 < k) (hy : ∀ t, Y t ∈ Body k k) (he : 0 < ε)
    (hv : Vanish.maxAtHalfLE (ε/16) Y) :
    W Y (k/2) ≤ ε*k/8 := by
  refine (W_le hk hy _).trans ?_
  unfold Vanish.maxAtHalfLE at hv
  unfold P
  have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  nlinarith [mul_nonneg he.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- Restart at k/2. The first branch is already below the common error
term as soon as the elapsed time is at least ε k. -/
lemma late_bound (hk : 0 < k) (he : 0 < ε) (hc : 0 < C)
    (hw : W Y (k/2) ≤ ε*k/8)
    (hr : RestartBound k (W Y) (1/4) C)
    {v : ℝ≥0} (hv : v ∈ late ε k) :
    P Y v ≤ (25/16*C)*log k := by
  obtain ⟨hl,hu⟩ := hv
  have h0 : 0 ≤ ε*k := by positivity
  have ht : ((k/2:ℝ≥0):ℝ) = (k:ℝ)/2 := by push_cast; rfl
  have hstart : (k:ℝ≥0)/2 ≤ v := NNReal.coe_le_coe.mp (by linarith)
  have hend : v ≤ 3*k := by exact_mod_cast (show (v:ℝ) ≤ 3*k by linarith)
  have hlog : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast hk)
  have hE := mul_nonneg hc.le hlog
  refine (P_le_W Y v).trans ((hr _ _ hstart hend).trans (max_le ?_ ?_))
  · linarith
  · rw [beta_eq]
    exact le_of_eq (by ring)

variable {S : ℕ → Type*} {ν : (k : ℕ) → S k → Measure (Driver k)}
    {K : (k : ℕ) → S k → HeatKernel k}
    {A : (k : ℕ) → S k → NormalMap k k} {y : (k : ℕ) → S k → V k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (translate k (y k s))
      (fun w => (A k s).Z (y k s,w)) (fun w => (A k s).L (y k s,w)))
include h

theorem half_small (he : 0 < ε) :
    HighProb ν (fun k s => {w | W ((A k s).Z (y k s,w)) (k/2) ≤ ε*k/8}) := by
  intro δ hd
  filter_upwards [Vanish.vanish h (show 0 < ε/16 by positivity) δ hd,
    eventually_gt_atTop 0] with k h1 hk s
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans (h1 s)
  exact fun w hw => half_bound hk ((h k s).inside w) he hw

/-- The constant is chosen before ε. Each fixed ε has its own high
probability event, simultaneous over every late time and every cell. -/
theorem small :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      HighProb ν (fun k s => {w | lateMax ε ((A k s).Z (y k s,w)) ≤ C * log k}) := by
  obtain ⟨C,hC,hr⟩ := restart_at h
  refine ⟨25/16*C,by positivity,?_⟩
  intro ε he δ hd
  filter_upwards [(highProb_inter (half_small h he) hr) δ hd,eventually_gt_atTop 0] with k h1 hk s
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans (h1 s)
  intro w hw
  have hlog : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast hk)
  exact lateMax_le (by positivity) fun _ hv => late_bound hk he hC hw.1 hw.2 hv

theorem small_cells :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      HighProb ν (fun k s => {w | ∀ v ∈ late ε k, ∀ p : Cell k,
        (A k s).Z (y k s,w) v p ≤ C * log k}) := by
  obtain ⟨C,hC,hs⟩ := small h
  exact ⟨C,hC,fun ε he => highProb_mono (hs ε he) fun k s w hw _ hv p =>
    (cell_le_lateMax ((h k s).inside w) hv p).trans hw⟩

theorem lateMax_uniformOp (he : ε ∈ Ioo (0:ℝ) 1) :
    UniformOp ν (fun k s w => lateMax ε ((A k s).Z (y k s,w))) (fun k => log k) := by
  obtain ⟨C,hC,hs⟩ := small h
  intro δ hd
  refine ⟨C,hC.le,?_⟩
  filter_upwards [hs ε he.1 δ hd,eventually_gt_atTop 0] with k h1 hk s
  refine (measure_mono ?_).trans (h1 s)
  intro w hw hgood
  exact (not_lt_of_ge ((abs_of_nonneg (lateMax_nonneg hk ((h k s).inside w))).le.trans hgood)) hw

end BirkhoffMix.Small
