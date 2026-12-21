module
public import BirkhoffMix.Ito
import all BirkhoffMix.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace BirkhoffMix.Increment
open Reflection Filter Set MeasureTheory Real
open scoped NNReal ENNReal Topology
variable {k : ℕ} {u v : ℝ≥0} {ε : ℝ}

/-- Observables at physical time v, corresponding to s = v/k. -/
def Q (Y : ℝ → E k) (v : ℝ≥0) := energyQ (Y v) / k

def M (Y : ℝ → E k) (v : ℝ≥0) :=
  if h : (Finset.univ : Finset (Cell k)).Nonempty then
    Finset.univ.sup' h (fun p => Y v p / k) else 0

def H (Y : ℝ → E k) (v : ℝ≥0) := M Y v + Q Y v / 2

def upperInc (k : ℕ) (f : ℝ≥0 → ℝ) (a ε : ℝ) : Prop :=
  ∀ u v : ℝ≥0, u ≤ v → v ≤ 3*k → f v - f u ≤ a * (((v : ℝ)-u)/k) + ε

lemma flat_open {Y D L : ℝ → E k} (h : PushSpec Y D L) (p : Cell k)
    (huv : u ≤ v) (hp : ∀ t ∈ Ioo u v, Y t p ≠ 0) : L v p = L u p := by
  rcases huv.eq_or_lt with rfl|hlt
  · rfl
  have hc : Continuous (fun t : ℝ≥0 => L t p) :=
    (PiLp.continuous_apply _ _ p).comp (h.continuous.comp_continuous
      NNReal.continuous_coe (fun t => t.coe_nonneg))
  have he : EqOn (fun t : ℝ≥0 => L t p) (fun _ => L u p) (Ico u v) := by
    intro t ht
    apply h.flat p _ _ u.coe_nonneg (NNReal.coe_le_coe.mpr ht.1)
    intro s hs
    exact hp ⟨s,u.coe_nonneg.trans hs.1.le⟩
      ⟨hs.1,hs.2.trans_lt (NNReal.coe_lt_coe.mpr ht.2)⟩
  exact he.closure hc continuous_const (show v ∈ closure (Ico u v) by
    rw [closure_Ico hlt.ne]; exact ⟨huv,le_rfl⟩)

lemma last_zero {Y : ℝ → E k} (hy : Continuous Y) (p : Cell k) (huv : u ≤ v) :
    ∃ a ∈ Icc u v, (a = u ∨ Y a p = 0) ∧ ∀ t ∈ Ioo a v, Y t p ≠ 0 := by
  let S := Icc u v ∩ {t : ℝ≥0 | Y t p = 0}
  by_cases hn : S.Nonempty
  · have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq
      ((PiLp.continuous_apply _ _ p).comp (hy.comp NNReal.continuous_coe)) continuous_const)
    obtain ⟨a,ha,hm⟩ := hc.exists_isGreatest hn
    exact ⟨a,ha.1,Or.inr ha.2,fun t ht hz => ht.1.not_ge
      (hm (show t ∈ S from ⟨⟨ha.1.1.trans ht.1.le,ht.2.le⟩,hz⟩))⟩
  exact ⟨u,⟨le_rfl,huv⟩,Or.inl rfl,fun t ht hz => hn ⟨t,⟨ht.1.le,ht.2.le⟩,hz⟩⟩

lemma proj_cell (l : E k) (p : Cell k) :
    «Π» k l p = l p - rowSum l p.1 / k - colSum l p.2 / k + meanPush l := by
  rw [proj_apply l p.1 p.2,meanPush,Fintype.sum_prod_type]
  rfl

variable {Y L : ℝ → E k} {w : Driver k} {z : E k}

lemma cell_eq (hs : PushSpec Y (fun t => «Π» k (L t)) L)
    (he : ∀ t : ℝ≥0, Y t = z + «Π» k (w t) + «Π» k (L t))
    (p : Cell k) (huv : u ≤ v) (hp : ∀ t ∈ Ioo u v, Y t p ≠ 0) :
    Y v p - Y u p =
      «Π» k (w v) p - «Π» k (w u) p -
      (rowSum (L v) p.1 - rowSum (L u) p.1)/k -
      (colSum (L v) p.2 - colSum (L u) p.2)/k +
      (meanPush (L v) - meanPush (L u)) := by
  rw [he v,he u]
  simp only [PiLp.add_apply,proj_cell (L v),proj_cell (L u),flat_open hs p huv hp]
  ring

lemma pathwise (hk : 0 < k) (hy : Continuous Y) (hn : ∀ t, Y t ∈ Body k k)
    (hs : PushSpec Y (fun t => «Π» k (L t)) L)
    (he : ∀ t : ℝ≥0, Y t = z + «Π» k (w t) + «Π» k (L t))
    (hq : ∀ a b : ℝ≥0, a ≤ b → b ≤ 3*k →
      energyQ (Y b) - energyQ (Y a) ≤ 2*((b : ℝ)-a) -
        2*(meanPush (L b)-meanPush (L a)) + ε*k/2)
    (hb : ∀ p, ∀ a b : ℝ≥0, a ≤ b → b ≤ 3*k →
      «Π» k (w b) p - «Π» k (w a) p ≤ ε*k/2) (hε : 0 < ε) :
    upperInc k (H Y) 1 ε ∧ upperInc k (Q Y) 2 ε := by
  have hk' : 0 < (k : ℝ) := by positivity
  have hm (a b : ℝ≥0) (hab : a ≤ b) (p) : L a p ≤ L b p :=
    hs.mono p a.coe_nonneg b.coe_nonneg (NNReal.coe_le_coe.mpr hab)
  have hq' (a b : ℝ≥0) (hab : a ≤ b) (ht : b ≤ 3*k) :
      energyQ (Y b) - energyQ (Y a) ≤ 2*((b : ℝ)-a) + ε*k/2 := by
    have hg : meanPush (L a) ≤ meanPush (L b) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hm a b hab p) (sq_nonneg _)
    linarith [hq a b hab ht]
  constructor
  · intro a b hab ht
    have ne : (Finset.univ : Finset (Cell k)).Nonempty :=
      ⟨(⟨0,hk⟩,⟨0,hk⟩),Finset.mem_univ _⟩
    obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' ne (fun p => Y b p / k)
    obtain ⟨s,⟨has,hsb⟩,hz,hpos⟩ := last_zero hy p hab
    have hstart : Y s p ≤ Y a p := by
      rcases hz with rfl|hz
      · exact le_rfl
      · rw [hz]; exact (hn a).1 p
    have hr : 0 ≤ (rowSum (L b) p.1 - rowSum (L s) p.1)/k :=
      div_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun j _ => hm s b hsb (p.1,j))) hk'.le
    have hc : 0 ≤ (colSum (L b) p.2 - colSum (L s) p.2)/k :=
      div_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun i _ => hm s b hsb (i,p.2))) hk'.le
    have hcell : Y b p - Y a p + (energyQ (Y b) - energyQ (Y a))/2 ≤
        (b : ℝ)-a + ε*k := by
      linarith [cell_eq hs he p hsb hpos,hq' a s has (hsb.trans ht),
        hq s b hsb ht,hb p s b hsb ht]
    have hma : Y a p / k ≤ M Y a := by
      rw [M,dite_eq_left ne]
      exact Finset.le_sup' (fun q => Y a q / k) (Finset.mem_univ p)
    have hmb : M Y b = Y b p / k := by rw [M,dite_eq_left ne,hp]
    unfold H Q
    rw [hmb]
    field_simp at hma ⊢
    linarith
  · intro a b hab ht
    unfold Q
    field_simp
    linarith [hq' a b hab ht,mul_pos hε hk']

variable {S : ℕ → Type*} {μ : (k : ℕ) → S k → Measure (Driver k)}

lemma small_noise {N : (k : ℕ) → S k → ℝ≥0 → Driver k → ℝ}
    (hop : UniformOp μ (fun k x => energySup (N k x) (3*k)) (fun _ => 1))
    (hε : 0 < ε) : HighProb μ (fun k x => {w |
      |energySup (N k x) (3*k) w| ≤ ε*k/4}) := by
  intro δ hδ
  obtain ⟨C,_,hc⟩ := hop δ hδ
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (show 0 < ε/4 by positivity)
  filter_upwards [hc,ht.eventually (eventually_ge_atTop C)] with k hk hC x
  refine (measure_mono ?_).trans (hk x)
  intro w hw
  have hh : ε*k/4 < |energySup (N k x) (3*k) w| := lt_of_not_ge hw
  change C*1 < _
  linarith

theorem increment {P : (k : ℕ) → S k → HeatKernel k}
    {z : (k : ℕ) → S k → E k} {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}
    (h : ∀ (k : ℕ) x, ReflectedRealization k (P k x) (μ k x) (z k x) (Z k x) (L k x))
    (hε : 0 < ε) :
    HighProb μ (fun k x => {w | upperInc k (H (Z k x w)) 1 ε ∧
      upperInc k (Q (Z k x w)) 2 ε}) := by
  obtain ⟨N,hi,hop,_⟩ := ito_uniform h
  obtain ⟨C,_,hd⟩ := (projectedBounds (fun k x => (h k x).noise)
    (fun _ _ => gaussianMaximalInput _)).drawdown (ε/12) (by positivity)
  have hp := highProb_inter (small_noise hop hε) hd
  have ht : Tendsto (fun k : ℕ => log k / (k : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' := ht.const_mul C
  rw [mul_zero] at ht'
  intro δ hδ
  filter_upwards [hp δ hδ,eventually_gt_atTop 0,
    ht'.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with k hk hk0 hlog x
  refine (measure_mono_ae ?_).trans (hk x)
  filter_upwards [(hi k hk0 x).2,(h k x).equation] with w hw he
  intro hbad
  change ¬ (_ ∧ _)
  intro hgood
  apply hbad
  refine pathwise hk0 ((h k x).continuous w) ((h k x).inside w)
    ((h k x).pushes w) he ?_ ?_ hε
  · intro a b hab hbt
    have bound (t : ℝ≥0) (ht : t ≤ 3*k) : |N k x t w| ≤ ε*k/4 := by
      have hs : |N k x t w| ≤ energySup (N k x) (3*k) w :=
        le_csSup (isCompact_Icc.image hw.1.abs).bddAbove ⟨t,⟨zero_le,ht⟩,rfl⟩
      exact hs.trans ((le_abs_self _).trans hgood.1)
    have hg := mul_le_mul_of_nonneg_right (energyGamma_le hk0)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))
    linarith only [hw.2.2 a b hab,hg,(abs_le.mp (bound a (hab.trans hbt))).1,
      (abs_le.mp (bound b hbt)).2]
  · intro p a b hab hbt
    have hh := hgood.2 p a b hab (by exact_mod_cast hbt)
    change «Π» k (w b) p - «Π» k (w a) p ≤ _ at hh
    refine hh.trans ?_
    have hb : (b : ℝ) ≤ 3*k := by exact_mod_cast hbt
    change C * (log k / k) < ε/4 at hlog
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (k : ℝ))] at hlog
    nlinarith [mul_le_mul_of_nonneg_left (show (b : ℝ)-a ≤ 3*k by
      linarith [a.coe_nonneg]) hε.le]

end BirkhoffMix.Increment
