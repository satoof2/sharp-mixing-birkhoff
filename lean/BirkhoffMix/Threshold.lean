module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.NormNum

public section
noncomputable section
namespace BirkhoffMix
open Filter Set Topology

/-- Only nonnegative times enter the infimum. -/
def hitSet (g : ℝ → ℝ) (a : ℝ) : Set ℝ := {t | 0 ≤ t ∧ g t ≤ a}

def hit (g : ℝ → ℝ) (a : ℝ) : ℝ := sInf (hitSet g a)

variable {g : ℝ → ℝ} {a b t : ℝ}

lemma hitSet_bddBelow (g : ℝ → ℝ) (a : ℝ) : BddBelow (hitSet g a) :=
  ⟨0, fun _ ht => ht.1⟩

lemma hit_nonneg (h : (hitSet g a).Nonempty) : 0 ≤ hit g a :=
  le_csInf h fun _ ht => ht.1

lemma hit_le (ht : 0 ≤ t) (h : g t ≤ a) : hit g a ≤ t :=
  csInf_le (hitSet_bddBelow g a) ⟨ht, h⟩

lemma hit_eq_zero (h : g 0 ≤ a) : hit g a = 0 :=
  le_antisymm (hit_le le_rfl h) (hit_nonneg ⟨0, le_rfl, h⟩)

lemma le_hit (hm : AntitoneOn g (Ici 0)) (hne : (hitSet g a).Nonempty)
    (ht : 0 ≤ t) (h : a < g t) : t ≤ hit g a := by
  apply le_csInf hne
  intro u hu
  exact le_of_not_gt fun hut => h.not_ge ((hm hu.1 ht hut.le).trans hu.2)

lemma le_of_hit_lt (hm : AntitoneOn g (Ici 0)) (hne : (hitSet g a).Nonempty)
    (h : hit g a < t) : g t ≤ a := by
  obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hne h
  exact (hm hu.1 (hu.1.trans hut.le) hut.le).trans hu.2

lemma hit_antitone (hab : a ≤ b) (hne : (hitSet g a).Nonempty) : hit g b ≤ hit g a :=
  le_csInf hne fun _ hu => hit_le hu.1 (hu.2.trans hab)

/-- A common successful time bounds all starting-point thresholds.
Strictly later times suffice, even when the infimum is not attained. -/
lemma hit_iSup {ι : Type*} [Nonempty ι] (F : ι → ℝ → ℝ)
    (hm : ∀ i, AntitoneOn (F i) (Ici 0))
    (hb : ∀ t, 0 ≤ t → BddAbove (range fun i => F i t))
    (hne : (hitSet (fun t => ⨆ i, F i t) a).Nonempty) :
    hit (fun t => ⨆ i, F i t) a = ⨆ i, hit (F i) a := by
  have point (i : ι) {u : ℝ} (hu : u ∈ hitSet (fun t => ⨆ j, F j t) a) :
      u ∈ hitSet (F i) a := ⟨hu.1, (le_ciSup (hb u hu.1) i).trans hu.2⟩
  have reach (i : ι) : (hitSet (F i) a).Nonempty :=
    hne.imp fun _ hu => point i hu
  have bound (i : ι) : hit (F i) a ≤ hit (fun t => ⨆ j, F j t) a :=
    le_csInf hne fun _ hu => hit_le hu.1 (point i hu).2
  have below (i : ι) : hit (F i) a ≤ ⨆ j, hit (F j) a :=
    le_ciSup ⟨_, forall_mem_range.mpr bound⟩ i
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun u hu => ?_) (ciSup_le bound)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hit_le (((hit_nonneg (reach i)).trans (below i)).trans hu.le)
    (ciSup_le fun j => le_of_hit_lt (hm j) (reach j) ((below j).trans_lt hu))

/-- The profile at the critical constant is deliberately unspecified. -/
def StepLimit (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c ≠ 1/2 →
    Tendsto (fun k => f k (c / (k : ℝ))) atTop
      (𝓝 (if c < 1/2 then 1 else 0))

variable {f p : ℕ → ℝ → ℝ} {c : ℝ}

lemma StepLimit.above (hf : StepLimit f) (ha : 0 < a) (hc : 1/2 < c) :
    ∀ᶠ k in atTop, c / (k : ℝ) ∈ hitSet (f k) a := by
  have hc0 : 0 < c := lt_trans (by norm_num) hc
  have h := hf c hc0 hc.ne'
  rw [ite_eq_right hc.not_gt] at h
  filter_upwards [h.eventually (gt_mem_nhds ha)] with k hk
  exact ⟨div_nonneg hc0.le (Nat.cast_nonneg _), le_of_lt hk⟩

lemma StepLimit.eventually_nonempty (hf : StepLimit f) (ha : 0 < a) :
    ∀ᶠ k in atTop, (hitSet (f k) a).Nonempty := by
  filter_upwards [hf.above ha (c := 1) (by norm_num)] with k hk
  exact ⟨_, hk⟩

lemma StepLimit.tendsto_hit (hf : StepLimit f)
    (hm : ∀ k, 2 ≤ k → AntitoneOn (f k) (Ici 0)) (ha : a ∈ Ioo 0 1) :
    Tendsto (fun k : ℕ => (k : ℝ) * hit (f k) a) atTop (𝓝 (1/2)) := by
  have pos : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact Nat.cast_pos.mpr hk
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨d, hd, hd'⟩ := exists_between (max_lt hl (by norm_num : (0 : ℝ) < 1/2))
    obtain ⟨hld, hd0⟩ := max_lt_iff.mp hd
    have h := hf d hd0 hd'.ne
    rw [ite_eq_left hd'] at h
    filter_upwards [pos, eventually_ge_atTop 2, hf.eventually_nonempty ha.1,
      h.eventually (lt_mem_nhds ha.2)] with k hk hk2 he hka
    exact hld.trans_le ((div_le_iff₀' hk).mp
      (le_hit (hm k hk2) he (div_nonneg hd0.le hk.le) hka))
  · intro u hu
    obtain ⟨d, hd, hd'⟩ := exists_between hu
    filter_upwards [pos, hf.above ha.1 hd] with k hk he
    exact lt_of_le_of_lt ((le_div_iff₀' hk).mp (hit_le he.1 he.2)) hd'

/-- Allows both distinct fixed levels and distinct starting profiles. -/
lemma StepLimit.tendsto_ratio (hf : StepLimit f) (hp : StepLimit p)
    (hm : ∀ k, 2 ≤ k → AntitoneOn (f k) (Ici 0))
    (hn : ∀ k, 2 ≤ k → AntitoneOn (p k) (Ici 0))
    (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    Tendsto (fun k => hit (f k) a / hit (p k) b) atTop (𝓝 1) := by
  have h := (hf.tendsto_hit hm ha).div (hp.tendsto_hit hn hb) (by norm_num)
  rw [div_self (by norm_num : (1 : ℝ)/2 ≠ 0)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact mul_div_mul_left _ _ (Nat.cast_pos.mpr hk : 0 < (k : ℝ)).ne'

end BirkhoffMix
