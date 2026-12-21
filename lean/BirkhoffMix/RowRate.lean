module
public import BirkhoffMix.Cost
public import BirkhoffMix.Ito
import all BirkhoffMix.Uniform

@[expose] public section
noncomputable section
namespace BirkhoffMix.RowRate
open Cost Reflection Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

variable {k : ℕ} {x lam η c C : ℝ}

def ValidA (x lam η : ℝ) : Prop := 0 ≤ x ∧ x < 1 ∧ 0 < lam ∧ 0 < η

/-- Proposition A in physical time, with the same interval convention as
`Average.globalRate`. The cell and both endpoints may be chosen after observing the path. -/
def cellRate (x lam η : ℝ) (Y L : ℝ≥0 → E k) : Prop :=
  ∀ u t : ℝ≥0, t ≤ 3*k → lam*k ≤ (t : ℝ)-u → ∀ i j,
    (∀ v ∈ Set.Icc u t, k*x ≤ Y v (i,j)) →
    (1/(1-x)-η)*((t : ℝ)-u) ≤
      min (Median.R (L t) i - Median.R (L u) i) (Median.C (L t) j - Median.C (L u) j)

/-- The normalized form on an interval of macroscopic time in [0,3]. -/
theorem cellRate.normalized {Y L : ℝ≥0 → E k} (hr : cellRate x lam η Y L)
    (hk : 0 < k) (hl : 0 < lam) {u t : ℝ≥0} (ht : t ≤ 3) (hlen : lam ≤ (t : ℝ)-u)
    (i j : Fin k) (hy : ∀ s ∈ Set.Icc u t, k*x ≤ Y (k*s) (i,j)) :
    1/(1-x)-η ≤ min (Median.R (L (k*t)) i - Median.R (L (k*u)) i)
      (Median.C (L (k*t)) j - Median.C (L (k*u)) j) / ((k : ℝ)*((t : ℝ)-u)) := by
  have hk' : 0 < (k : ℝ≥0) := by positivity
  have hd : ((k*t : ℝ≥0) : ℝ) - ((k*u : ℝ≥0) : ℝ) = k*((t : ℝ)-u) := by
    push_cast
    ring
  rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hk) (hl.trans_le hlen)), ← hd]
  apply hr (k*u) (k*t) (by rw [mul_comm]; gcongr) (by rw [hd, mul_comm lam]; gcongr)
  intro v hv
  have hs : v / k ∈ Set.Icc u t :=
    ⟨(le_div_iff₀ hk').mpr (by rw [mul_comm]; exact hv.1),
      (div_le_iff₀ hk').mpr (by rw [mul_comm]; exact hv.2)⟩
  simpa only [mul_div_cancel₀ _ hk'.ne'] using hy _ hs

/-- Both choices precede the endpoint loss C supplied by the interval cost lemma. -/
theorem parameters (hv : ValidA x lam η) :
    ∃ c : ℝ, ValidCost x c (η*lam/20) ∧ 1/(1-x)-η/2 < c := by
  obtain ⟨hx, hx', hl, he⟩ := hv
  have hp := sub_pos.mpr hx'
  obtain ⟨a, ha, hb⟩ := exists_between (show max 0 (1/(1-x)-η/2) < 1/(1-x) from
    max_lt (by positivity) (by linarith))
  exact ⟨a, ⟨hx, hx', (max_lt_iff.mp ha).1, hb, by positivity⟩, (max_lt_iff.mp ha).2⟩

theorem meanPush_mono {L : ℝ≥0 → E k} (hm : ∀ p, Monotone (fun t => L t p)) :
    Monotone (fun t => meanPush (L t)) := by
  intro s t hst
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hm p hst) (sq_nonneg _)

/-- On the single terminal event G(3k) ≤ 5k the push loss and the endpoint
loss each consume at most one quarter of the tolerance. -/
theorem cellRate_of_cost {Y L : ℝ≥0 → E k}
    (hv : ValidA x lam η) (hc : 1/(1-x)-η/2 < c)
    (hC : C ≤ η*lam/4*k) (hm : ∀ p, Monotone (fun t => L t p)) (h0 : L 0 = 0)
    (hg : meanPush (L (3*k)) ≤ 5*k)
    (hcost : intervalCost x c (η*lam/20) C Y L) : cellRate x lam η Y L := by
  intro u t ht hlen i j hy
  obtain ⟨_, _, hl, he⟩ := hv
  have hd : 0 ≤ (t : ℝ)-u := le_trans (by positivity) hlen
  have hut : u ≤ t := NNReal.coe_le_coe.mp (sub_nonneg.mp hd)
  have hG := meanPush_mono hm
  have hzero : meanPush (L 0) = 0 := by rw [h0]; simp [meanPush]
  have hinc : meanPush (L t) - meanPush (L u) ≤ 5*k :=
    (sub_le_self _ (hzero ▸ hG (show (0 : ℝ≥0) ≤ u from bot_le))).trans ((hG ht).trans hg)
  refine le_trans ?_ (hcost u t hut ht i j hy)
  linarith only [mul_le_mul_of_nonneg_right hc.le hd, hC,
    mul_le_mul_of_nonneg_left hlen he.le,
    mul_le_mul_of_nonneg_left hinc (show 0 ≤ η*lam/20 by positivity)]

variable {S : ℕ → Type*} {K : (k : ℕ) → S k → HeatKernel k}
  {ν : (k : ℕ) → S k → Measure (Driver k)}
  {z : (k : ℕ) → S k → E k}
  {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}

theorem rowRate_of_cost
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (z k s) (Z k s) (L k s))
    (hv : ValidA x lam η) (hc : 1/(1-x)-η/2 < c)
    (hcost : HighProb ν (fun k s => {w | intervalCost x c (η*lam/20) C
      (fun t => Z k s w t) (fun t => L k s w t)})) :
    HighProb ν (fun k s => {w | cellRate x lam η
      (fun t => Z k s w t) (fun t => L k s w t)}) := by
  obtain ⟨_, _, _, hg⟩ := ito_uniform h
  have hp : 0 < η*lam/4 := by
    obtain ⟨_, _, hl, he⟩ := hv
    positivity
  intro ε hε
  filter_upwards [(highProb_inter hcost hg) ε hε,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C / (η*lam/4)))]
    with k hk hC s
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans (hk s)
  intro w hw
  exact cellRate_of_cost hv hc ((div_le_iff₀' hp).mp hC)
    (fun p a b hab => ((h k s).pushes w).mono p a.2 b.2 hab)
    ((h k s).pushes w).zero hw.2 hw.1

/-- Proposition A from the observation estimates used in `Cost.cost_reflected`. -/
theorem rowRate_of_rowInput
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (z k s) (Z k s) (L k s))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ)
    (hrow : ∀ c, 0 < c → c < 1/(1-x) →
      RowInput ν (fun k s w t => Z k s w t) (fun k s w t => L k s w t) μ B x c)
    (hv : ValidA x lam η) :
    HighProb ν (fun k s => {w | cellRate x lam η
      (fun t => Z k s w t) (fun t => L k s w t)}) := by
  obtain ⟨c, hv', hc⟩ := parameters hv
  obtain ⟨C, _, hcost⟩ := cost_reflected h hB (hrow c hv'.2.2.1 hv'.2.2.2.1) hv'
  exact rowRate_of_cost h hv hc hcost

/-- Proposition A for the paths and regulators of `reflected_at`. -/
theorem rowRate
    {A : (k : ℕ) → S k → NormalMap k k} {y : (k : ℕ) → S k → V k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (translate k (y k s))
      (fun w => (A k s).Z (y k s,w)) (fun w => (A k s).L (y k s,w)))
    (hv : ValidA x lam η) :
    HighProb ν (fun k s => {w | cellRate x lam η
      (fun t => (A k s).Z (y k s,w) t) (fun t => (A k s).L (y k s,w) t)}) := by
  obtain ⟨c, hv', hc⟩ := parameters hv
  obtain ⟨C, _, hcost⟩ := cost_at h hv'
  exact rowRate_of_cost h hv hc hcost

end BirkhoffMix.RowRate
