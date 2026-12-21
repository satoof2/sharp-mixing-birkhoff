module
public import BirkhoffMix.Cost
public import BirkhoffMix.Increment
import all BirkhoffMix.Uniform

@[expose] public section
noncomputable section
namespace BirkhoffMix.Slide
open Cost Reflection Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

variable {k : ℕ}

/-- Microscopic times. Both endpoints may be zeros of the cell. -/
def slide (κ C : ℝ) (Y : ℝ≥0 → E k) : Prop :=
  ∀ u v : ℝ≥0, u ≤ v → v ≤ 3*k → ∀ p : Cell k,
    (∀ t ∈ Ioo u v, 0 < Y t p) →
    Y v p + 9/16 * energyQ (Y v) ≤
      Y u p + 9/16 * energyQ (Y u) - κ * ((v : ℝ) - u) + C * log k

lemma parameters : ValidCost 0 (3/4) (1/16) := by norm_num [ValidCost]

/-- The two cost losses and the projected push contribute 9/8 times the
mean push increment. The energy increment cancels it exactly. -/
lemma cancel {dy dq dt dr dc dg db dn C D l : ℝ}
    (hy : dy = db - dr - dc + dg)
    (hq : dq ≤ 2*dt - 2*dg + dn)
    (hc : 3/4*dt - C - 1/16*dg ≤ min dr dc)
    (hb : db ≤ 1/8*dt + D*l) (hn : dn ≤ 2*l)
    (hC : 0 ≤ C) (hl : 1 ≤ l) :
    dy + 9/16*dq ≤ -(1/4)*dt + (2*C+D+9/8)*l := by
  obtain ⟨hr,ht⟩ := le_min_iff.mp hc
  linarith [mul_le_mul_of_nonneg_left hl hC]

lemma pathwise {Y L : ℝ → E k} {w : Driver k} {z : E k} {N : ℝ≥0 → ℝ} {C D : ℝ}
    (hk : 0 < k) (hlog : 1 ≤ log k) (hC : 0 < C)
    (hy : ∀ t, Y t ∈ Body k k)
    (hs : PushSpec Y (fun t => «Π» k (L t)) L)
    (he : ∀ t : ℝ≥0, Y t = z + «Π» k (w t) + «Π» k (L t))
    (hc : intervalCost 0 (3/4) (1/16) C (fun t => Y t) (fun t => L t))
    (hq : ∀ u v : ℝ≥0, u ≤ v →
      energyQ (Y v) - energyQ (Y u) =
        2 * energyGamma k * ((v : ℝ)-u) - 2*(meanPush (L v)-meanPush (L u)) + N v - N u)
    (hn : ∀ t : ℝ≥0, t ≤ 3*k → |N t| ≤ log k)
    (hb : ∀ p : Cell k, ∀ u v : ℝ≥0, u ≤ v → v ≤ 3*k →
      «Π» k (w v) p - «Π» k (w u) p ≤ 1/8*((v : ℝ)-u) + D*log k) :
    slide (1/4) (2*C+D+9/8) (fun t => Y t) := by
  intro u v huv hv p hp
  have hcell := Increment.cell_eq hs he p huv (fun t ht => (hp t ht).ne')
  rw [sub_div,sub_div] at hcell
  have hcost := hc u v huv hv p.1 p.2 (fun t _ => by
    rw [mul_zero]; exact (hy t).1 p)
  unfold Median.R Median.C at hcost
  have henergy : energyQ (Y v) - energyQ (Y u) ≤
      2*((v : ℝ)-u) - 2*(meanPush (L v)-meanPush (L u)) + (N v - N u) := by
    have hg := mul_le_mul_of_nonneg_right (energyGamma_le hk)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))
    linarith only [hg,hq u v huv]
  have hnoise : N v - N u ≤ 2*log k := by
    linarith only [(abs_le.mp (hn v hv)).2,(abs_le.mp (hn u (huv.trans hv))).1]
  linarith only [cancel hcell henergy hcost (hb p u v huv hv) hnoise hC.le hlog]

variable {S : ℕ → Type*} {ν : (k : ℕ) → S k → Measure (Driver k)}
  {K : (k : ℕ) → S k → HeatKernel k}
  {z : (k : ℕ) → S k → E k} {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}

lemma noise_log {N : (k : ℕ) → S k → ℝ≥0 → Driver k → ℝ}
    (hop : UniformOp ν (fun k s => energySup (N k s) (3*k)) (fun _ => 1)) :
    HighProb ν (fun k s => {w | |energySup (N k s) (3*k) w| ≤ log k}) := by
  intro ε hε
  obtain ⟨M,_,hm⟩ := hop ε hε
  filter_upwards [hm,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop M)] with k hk hl s
  refine (measure_mono ?_).trans (hk s)
  intro w hw
  change M * 1 < _
  rw [mul_one]
  exact lt_of_le_of_lt hl (lt_of_not_ge hw)

theorem slide_of_cost
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (z k s) (Z k s) (L k s))
    {C : ℝ} (hC : 0 < C)
    (hc : HighProb ν (fun k s => {w | intervalCost 0 (3/4) (1/16) C
      (fun t => Z k s w t) (fun t => L k s w t)})) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ HighProb ν (fun k s => {w |
      slide (1/4) C₁ (fun t => Z k s w t)}) := by
  obtain ⟨N,hi,hop,_⟩ := ito_uniform h
  obtain ⟨D,hD,hd⟩ := (projectedBounds (fun k s => (h k s).noise)
    (fun _ _ => gaussianMaximalInput _)).drawdown (1/8) (by norm_num)
  have good := highProb_inter hc (highProb_inter (noise_log hop) hd)
  refine ⟨2*C+D+9/8,by positivity,?_⟩
  intro ε hε
  filter_upwards [good ε hε,eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with k hg hk hl s
  refine (measure_mono_ae ?_).trans (hg s)
  filter_upwards [(hi k hk s).2,(h k s).equation] with w hw he
  intro hbad
  change ¬ (_ ∧ _)
  rintro ⟨hcost,hsup,hdraw⟩
  apply hbad
  refine pathwise (N := fun t => N k s t w) (D := D) hk hl hC ((h k s).inside w)
    ((h k s).pushes w) he hcost hw.2.2 ?_ ?_
  · intro t ht
    have H : |N k s t w| ≤ energySup (N k s) (3*k) w :=
      le_csSup (isCompact_Icc.image hw.1.abs).bddAbove ⟨t,⟨zero_le,ht⟩,rfl⟩
    exact H.trans ((le_abs_self _).trans hsup)
  · intro p u v huv hv
    exact hdraw p u v huv (by exact_mod_cast hv)

/-- Uniform slide estimate for the realizations supplied by reflected_at. -/
theorem slide_at {A : (k : ℕ) → S k → NormalMap k k} {y : (k : ℕ) → S k → V k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (translate k (y k s))
      (fun w => (A k s).Z (y k s,w)) (fun w => (A k s).L (y k s,w))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ HighProb ν (fun k s => {w |
      slide (1/4) C₁ (fun t => (A k s).Z (y k s,w) t)}) := by
  obtain ⟨C,hC,hcost⟩ := cost_at h parameters
  exact slide_of_cost h hC hcost

end BirkhoffMix.Slide
