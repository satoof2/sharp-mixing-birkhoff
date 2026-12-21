module
public import BirkhoffMix.RowRate
public import BirkhoffMix.Increment
public import BirkhoffMix.Average
import all BirkhoffMix.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace BirkhoffMix.Contact
open Reflection Increment Filter Set MeasureTheory Real
open scoped NNReal ENNReal Topology Classical

variable {k : ℕ} {Y L : ℝ → E k} {δ ε : ℝ} {u v : ℝ≥0}

def time (k : ℕ) (v : ℝ≥0) := (v:ℝ) / k
def z (δ t : ℝ) := 1 + δ - √(2*t)
def U (δ t : ℝ) := z δ t + z δ t ^ 2 / 2
def W (δ t : ℝ) := z δ t ^ 2

def belowBoth (δ : ℝ) (Y : ℝ → E k) :=
  ∀ v : ℝ≥0, time k v ≤ 1/2 →
    H Y v < U δ (time k v) ∧ Q Y v < W δ (time k v)

lemma belowBoth.scaled (h : belowBoth δ Y) (hk : 0 < k) {s : ℝ≥0} (hs : (s:ℝ) ≤ 1/2) :
    H Y (k*s) < U δ s ∧ Q Y (k*s) < W δ s := by
  have he : time k (k*s) = s := by
    unfold time
    push_cast
    exact mul_div_cancel_left₀ _ (by positivity)
  simpa only [he] using h (k*s) (he.le.trans hs)

structure Touch (δ : ℝ) (Y : ℝ → E k) (v : ℝ≥0) : Prop where
  lower : δ^2/2 ≤ time k v
  upper : time k v ≤ 1/2
  before : ∀ s ≤ v, H Y s ≤ U δ (time k s) ∧ Q Y s ≤ W δ (time k s)
  hit : U δ (time k v) ≤ H Y v ∨ W δ (time k v) ≤ Q Y v

lemma mono_time (k : ℕ) : Monotone (time k) :=
  fun _ _ h => div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr h) (Nat.cast_nonneg _)

lemma cell_le (Y : ℝ → E k) (v : ℝ≥0) (p : Cell k) : Y v p / k ≤ M Y v := by
  rw [M,dite_eq_left (show (Finset.univ : Finset (Cell k)).Nonempty from
    ⟨p,Finset.mem_univ _⟩)]
  exact Finset.le_sup' (fun q => Y v q / k) (Finset.mem_univ p)

lemma max_cell (hk : 0 < k) (Y : ℝ → E k) (v : ℝ≥0) :
    ∃ p : Cell k, M Y v = Y v p / k := by
  have ne : (Finset.univ : Finset (Cell k)).Nonempty :=
    ⟨(⟨0,hk⟩,⟨0,hk⟩),Finset.mem_univ _⟩
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' ne (fun p => Y v p / k)
  exact ⟨p,by rw [M,dite_eq_left ne,hp]⟩

lemma start_gap (hk : 0 < k) (hn : ∀ t, Y t ∈ Body k k) (hd : 0 < δ)
    (hv : time k v < δ^2/2) : H Y v < U δ (time k v) ∧ Q Y v < W δ (time k v) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hq : Q Y v ≤ 1 := (div_le_iff₀ hk').mpr (by simpa using energyQ_le hk (hn v))
  have hm : M Y v ≤ 1 := by
    obtain ⟨⟨i,j⟩,he⟩ := max_cell hk Y v
    rw [he,div_le_iff₀ hk',one_mul,← (hn v).2.1 i]
    exact Finset.single_le_sum (f := fun l => Y v (i,l)) (fun l _ => (hn v).1 _) (Finset.mem_univ j)
  have hz : 1 < z δ (time k v) := by
    unfold z
    linarith [(Real.sqrt_lt' hd).mpr (show 2*time k v < δ^2 by linarith)]
  unfold H U W
  constructor <;> nlinarith

lemma first (hk : 0 < k) (hy : Continuous Y) (hn : ∀ t, Y t ∈ Body k k) (hd : 0 < δ)
    (bad : ¬ belowBoth δ Y) : ∃ v, Touch δ Y v := by
  have hq : Continuous (Q Y) := by unfold Q energyQ; fun_prop
  have hm : Continuous (M Y) := by
    unfold M
    split
    · exact Continuous.finset_sup'_apply (f := fun p : Cell k => fun v : ℝ≥0 => Y v p / k) ‹_› (fun _ _ => by fun_prop)
    · exact continuous_const
  have hh : Continuous (H Y) := hm.add (hq.div_const _)
  have hu : Continuous (fun v => U δ (time k v)) := by unfold U z time; fun_prop
  have hw : Continuous (fun v => W δ (time k v)) := by unfold W z time; fun_prop
  let D := {v | U δ (time k v) ≤ H Y v ∨ W δ (time k v) ≤ Q Y v}
  have hc : IsClosed D := (isClosed_le hu hh).union (isClosed_le hw hq)
  unfold belowBoth at bad
  push Not at bad
  obtain ⟨b,hb,hbad⟩ := bad
  have hne : (Icc 0 b ∩ D).Nonempty := by
    refine ⟨b,⟨zero_le,le_rfl⟩,?_⟩
    exact or_iff_not_imp_left.mpr (fun h => hbad (lt_of_not_ge h))
  obtain ⟨v,hv,hle⟩ := (isCompact_Icc.inter_right hc).exists_isLeast hne
  have hl : δ^2/2 ≤ time k v := by
    by_contra! he
    obtain ⟨h1,h2⟩ := start_gap hk hn hd he
    exact hv.2.elim (not_le.mpr h1) (not_le.mpr h2)
  refine ⟨v,hl,(mono_time k hv.1.2).trans hb,?_,hv.2⟩
  have h0 : 0 < v := pos_of_ne_zero (by rintro rfl; simp [time] at hl; nlinarith)
  have hsub : Ico 0 v ⊆ {s | H Y s ≤ U δ (time k s)} ∩ {s | Q Y s ≤ W δ (time k s)} := by
    intro s hs
    have hn' : s ∉ D := fun he => hs.2.not_ge (hle ⟨⟨hs.1,hs.2.le.trans hv.1.2⟩,he⟩)
    exact ⟨le_of_not_ge (fun h => hn' (.inl h)),le_of_not_ge (fun h => hn' (.inr h))⟩
  have h := closure_minimal hsub ((isClosed_le hh hu).inter (isClosed_le hq hw))
  rw [closure_Ico h0.ne] at h
  exact fun s hs => h ⟨zero_le,hs⟩

structure Controls (ε : ℝ) (Y L : ℝ → E k) : Prop where
  cont : Continuous Y
  inside : ∀ t, Y t ∈ Body k k
  pushes : PushSpec Y (fun t => «Π» k (L t)) L
  energy : ∀ a b : ℝ≥0, a ≤ b → b ≤ 3*k →
    energyQ (Y b) - energyQ (Y a) ≤ 2*((b : ℝ)-a) -
      2*(meanPush (L b)-meanPush (L a)) + ε*k/2
  noise : ∃ (z : E k) (w : Driver k), (∀ t : ℝ≥0, Y t = z + «Π» k (w t) + «Π» k (L t)) ∧
    ∀ p, ∀ a b : ℝ≥0, a ≤ b → b ≤ 3*k → «Π» k (w b) p - «Π» k (w a) p ≤ ε*k/2

variable {S : ℕ → Type*} {μ : (k : ℕ) → S k → Measure (Driver k)}

theorem controls {P : (k : ℕ) → S k → HeatKernel k}
    {z : (k : ℕ) → S k → E k} {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}
    (h : ∀ (k : ℕ) x, ReflectedRealization k (P k x) (μ k x) (z k x) (Z k x) (L k x))
    (hε : 0 < ε) :
    HighProb μ (fun k x => {w | Controls ε (Z k x w) (L k x w)}) := by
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
  refine ⟨(h k x).continuous w,(h k x).inside w,(h k x).pushes w,?_,_,_,he,?_⟩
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

lemma time_diff (k : ℕ) (u v : ℝ≥0) :
    time k v - time k u = ((v : ℝ)-u)/k := (sub_div _ _ _).symm

lemma Touch.end_le (h : Touch δ Y v) (hk : 0 < k) : v ≤ 3*k := by
  have he := (div_le_iff₀ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))).mp h.upper
  exact_mod_cast (show (v:ℝ) ≤ 3*k by linarith)

lemma Controls.cell (g : Controls ε Y L) (hk : 0 < k) (he : 0 < ε) (p : Cell k)
    (hu : u ≤ v) (hv : v ≤ 3*k) (hp : ∀ t ∈ Ioo u v, Y t p ≠ 0) {r : ℝ}
    (hr : r*((v:ℝ)-u) ≤ min (Median.R (L v) p.1 - Median.R (L u) p.1)
      (Median.C (L v) p.2 - Median.C (L u) p.2)) :
    Y v p/k + Q Y v/2 - (Y u p/k + Q Y u/2) ≤
      (1-2*r)*(time k v-time k u) + ε := by
  obtain ⟨_,_,eq,hb⟩ := g.noise
  have hc := cell_eq g.pushes eq p hu hp
  have hq := g.energy u v hu hv
  have hm := le_min_iff.mp hr
  simp only [Median.R,Median.C,← sub_div] at hm
  rw [time_diff]
  unfold Q
  have hk' : 0 < (k:ℝ) := by positivity
  field_simp
  linarith only [hc,hq,hb p u v hu hv,hm.1,hm.2,mul_pos he hk']

lemma Controls.zero_rate (g : Controls ε Y L) (p : Cell k) (hu : u ≤ v) :
    0*((v:ℝ)-u) ≤ min (Median.R (L v) p.1 - Median.R (L u) p.1)
      (Median.C (L v) p.2 - Median.C (L u) p.2) := by
  have hm (q) := g.pushes.mono q u.coe_nonneg v.coe_nonneg (NNReal.coe_le_coe.mpr hu)
  rw [zero_mul]
  exact le_min (sub_nonneg.mpr (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ => hm (p.1,j)) (Nat.cast_nonneg _)))
    (sub_nonneg.mpr (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => hm (i,p.2)) (Nat.cast_nonneg _)))

lemma Controls.energy_rate (g : Controls ε Y L) (hk : 0 < k) (he : 0 < ε)
    (hu : u ≤ v) (hv : v ≤ 3*k) {r : ℝ}
    (hr : r*((v:ℝ)-u) ≤ meanPush (L v) - meanPush (L u)) :
    Q Y v - Q Y u ≤ (2-2*r)*(time k v-time k u) + ε := by
  rw [time_diff]
  unfold Q
  field_simp
  linarith [g.energy u v hu hv,mul_pos he (Nat.cast_pos.mpr hk : (0:ℝ) < k)]

lemma anti (hd : 0 < δ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1/2) :
    U δ b ≤ U δ a ∧ W δ b ≤ W δ a := by
  have hz : z δ b ≤ z δ a := sub_le_sub_left (Real.sqrt_le_sqrt (by linarith)) _
  have hp : 0 ≤ z δ b := by
    have hs : √(2*b) ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : 2*b ≤ 1)
    unfold z; linarith
  have he := pow_le_pow_left₀ hp hz 2
  exact ⟨add_le_add hz (div_le_div_of_nonneg_right he (by norm_num)),he⟩

def rate (x η : ℝ) := 1/(1-x)-η

structure Window (δ x m η ε a b : ℝ) : Prop where
  high : x < U δ b - (b-a) - W δ a/2 - ε
  large : x*m < W δ b - 2*(b-a) - ε
  small : U δ a - (W δ b - 2*(b-a) - ε)/2 < m
  slopeH : (1-2*rate x η)*(b-a) + ε < U δ b - U δ a
  slopeQ : (2-2*rate x η)*(b-a) + ε < W δ b - W δ a

variable {x m η lam : ℝ}

lemma no_H (hk : 0 < k) (hd : 0 < δ) (he : 0 < ε) (hx : 0 < x)
    (g : Controls ε Y L) (h : Touch δ Y v) (hu : u ≤ v)
    (hlen : lam*k ≤ (v:ℝ)-u)
    (win : Window δ x m η ε (time k u) (time k v))
    (hr : RowRate.cellRate x lam η (fun t => Y t) (fun t => L t))
    (hit : U δ (time k v) ≤ H Y v) : False := by
  obtain ⟨p,hp⟩ := max_cell hk Y v
  have ht := h.end_le hk
  have hk' : 0 < (k:ℝ) := by positivity
  unfold H at hit
  rw [hp] at hit
  have stay (s : ℝ≥0) (hs : s ∈ Icc u v) (hn : ∀ t ∈ Ioo s v, Y t p ≠ 0) :
      k*x < Y s p := by
    have hc := g.cell hk he p hs.2 ht hn (g.zero_rate p hs.2)
    have hw := (h.before s hs.2).2.trans
      (anti hd (mono_time k hs.1) ((mono_time k hs.2).trans h.upper)).2
    rw [mul_comm,← lt_div_iff₀ hk']
    linarith only [win.high,hc,hw,hit,mono_time k hs.1]
  obtain ⟨a,ha,ha',hn⟩ := last_zero g.cont p hu
  have ha0 := stay a ha hn
  have hau : a = u := ha'.resolve_right (by linarith [mul_pos hk' hx])
  subst a
  have ha' (s) (hs : s ∈ Icc u v) : k*x ≤ Y s p :=
    (stay s hs (fun t ht => hn t ⟨hs.1.trans_lt ht.1,ht.2⟩)).le
  have hc := g.cell hk he p hu ht hn (hr u v ht hlen p.1 p.2 ha')
  have hb := (h.before u hu).1
  unfold H at hb
  have hs := win.slopeH
  unfold rate at hs
  linarith only [hc,hb,cell_le Y u p,hit,hs]

lemma no_Q (hk : 0 < k) (hd : 0 < δ) (he : 0 < ε) (hm : 0 < m)
    (g : Controls ε Y L) (h : Touch δ Y v) (hu : u ≤ v)
    (hlen : lam*k ≤ (v:ℝ)-u)
    (win : Window δ x m η ε (time k u) (time k v))
    (hr : Average.globalRate (x*m) m lam η (fun t => Y t) (fun t => L t))
    (hit : W δ (time k v) ≤ Q Y v) : False := by
  have ht := h.end_le hk
  have hh (s) (hs : s ∈ Icc u v) : x*m ≤ energyQ (Y s) / k ∧ ∀ p, Y s p ≤ k*m := by
    have hz : 0*((v:ℝ)-s) ≤ meanPush (L v) - meanPush (L s) := by
      rw [zero_mul]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ =>
        g.pushes.mono p s.coe_nonneg v.coe_nonneg (NNReal.coe_le_coe.mpr hs.2)) (sq_nonneg _))
    have hc := g.energy_rate hk he hs.2 ht hz
    have hq : W δ (time k v) - 2*(time k v-time k u) - ε ≤ Q Y s := by
      linarith only [hc,hit,mono_time k hs.1]
    refine ⟨win.large.le.trans hq,fun p => ?_⟩
    have hb := (h.before s hs.2).1.trans
      (anti hd (mono_time k hs.1) ((mono_time k hs.2).trans h.upper)).1
    unfold H at hb
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < (k:ℝ))]
    linarith only [hb,hq,cell_le Y s p,win.small]
  have hl := hr u v ht hlen hh
  rw [mul_div_cancel_right₀ _ hm.ne'] at hl
  have hc := g.energy_rate hk he hu ht hl
  have hw := win.slopeQ
  unfold rate at hw
  linarith only [hw,hc,hit,(h.before u hu).2]

/-- A single rational threshold x for A and b/m for B suffices.
At a=1 the same strict inequalities hold without dividing by 1-a. -/
lemma thresholds {t : ℝ} (hd : 0 < δ) (ht : 0 < t) (ha : z δ t ≤ 1) (hp : 0 < z δ t) :
    ∃ x m η : ℚ, 0 < (x:ℝ) ∧ (x:ℝ) < z δ t ∧ z δ t < (m:ℝ) ∧
      (x:ℝ)*m < W δ t ∧ 0 < (η:ℝ) ∧
      z δ t < (rate x η - 1)*√(2*t) := by
  let a := z δ t
  let d := √(2*t)
  have h : 0 < d := by unfold d; positivity
  have he : d + a = 1 + δ := by unfold a d z; ring
  have ha' : 0 < a := hp
  obtain ⟨x,hx,hxa⟩ := exists_rat_btwn (show a/(d+a) < a by
    rw [div_lt_iff₀ (by positivity),he]; nlinarith)
  have hx0 : 0 < (x:ℝ) := lt_trans (by positivity) hx
  have hx1 : (x:ℝ) < 1 := hxa.trans_le ha
  obtain ⟨m,hm,hma⟩ := exists_rat_btwn (show a < a^2/(x:ℝ) by
    rw [lt_div_iff₀ hx0]; nlinarith)
  have hh : 1+a/d < 1/(1-(x:ℝ)) := by
    have hl := (div_lt_iff₀ (add_pos h ha')).mp hx
    field_simp
    nlinarith
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (sub_pos.mpr hh)
  refine ⟨x,m,η,hx0,hxa,hm,?_,hη,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hx0).mp hma
  · change a < (1/(1-(x:ℝ))-(η:ℝ)-1)*d
    rw [← div_lt_iff₀ h]
    linarith

lemma small_rat {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0:ℝ), P s) :
    ∃ r : ℚ, 0 < (r:ℝ) ∧ P r := by
  obtain ⟨ε,he,hp⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn he
  exact ⟨r,hr,hp (by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; exact hr')⟩

lemma secant {a b : ℝ} (ha : 0 < a) (hab : a < b) (δ : ℝ) :
    let D := √(2*b)+√(2*a)
    U δ b-U δ a = -(2+z δ b+z δ a)/D*(b-a) ∧
    W δ b-W δ a = -(2*(z δ b+z δ a))/D*(b-a) := by
  intro D
  have hd : 0 < D := by have := ha.trans hab; unfold D; positivity
  have he : (z δ b-z δ a)*D = -2*(b-a) := by
    unfold z D
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2*a),Real.sq_sqrt (by linarith : 0 ≤ 2*b)]
  unfold U W
  constructor <;> field_simp
  · linear_combination (2+z δ b+z δ a)*he
  · linear_combination (z δ b+z δ a)*he

lemma stable {α : Type*} [TopologicalSpace α] {p : α} {a b e : α → ℝ}
    (ha : Continuous a) (hb : Continuous b) (he : Continuous e)
    (h : Window δ x m η (e p) (a p) (b p)) :
    ∀ᶠ q in 𝓝 p, Window δ x m η (e q) (a q) (b q) := by
  have ev {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) (hl : f p < g p) :
      ∀ᶠ q in 𝓝 p, f q < g q := hf.continuousAt.eventually_lt hg.continuousAt hl
  have e1 : ∀ᶠ q in 𝓝 p, x < U δ (b q) - (b q-a q) - W δ (a q)/2 - e q :=
    ev (by fun_prop) (by unfold U W z; fun_prop) h.high
  have e2 : ∀ᶠ q in 𝓝 p, x*m < W δ (b q) - 2*(b q-a q) - e q :=
    ev (by fun_prop) (by unfold W z; fun_prop) h.large
  have e3 : ∀ᶠ q in 𝓝 p, U δ (a q) - (W δ (b q) - 2*(b q-a q) - e q)/2 < m :=
    ev (by unfold U W z; fun_prop) (by fun_prop) h.small
  have e4 : ∀ᶠ q in 𝓝 p, (1-2*rate x η)*(b q-a q) + e q < U δ (b q) - U δ (a q) :=
    ev (by fun_prop) (by unfold U z; fun_prop) h.slopeH
  have e5 : ∀ᶠ q in 𝓝 p, (2-2*rate x η)*(b q-a q) + e q < W δ (b q) - W δ (a q) :=
    ev (by fun_prop) (by unfold W z; fun_prop) h.slopeQ
  filter_upwards [e1,e2,e3,e4,e5] with q h1 h2 h3 h4 h5 using ⟨h1,h2,h3,h4,h5⟩

lemma fixed_length {t : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (hx : x < z δ t) (hm : z δ t < m) (hb : x*m < W δ t)
    (hs : z δ t < (rate x η - 1)*√(2*t)) :
    ∃ l : ℚ, 0 < (l:ℝ) ∧ (l:ℝ) < t/2 ∧ Window δ x m η 0 (t-l) t := by
  let D := fun l : ℝ => √(2*t)+√(2*(t-l))
  have hD : Continuous D := by unfold D; fun_prop
  have ev {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hl : f 0 < g 0) :
      ∀ᶠ q in 𝓝 (0:ℝ), f q < g q := hf.continuousAt.eventually_lt hg.continuousAt hl
  have h1 : ∀ᶠ l in 𝓝 (0:ℝ), x < U δ t - l - W δ (t-l)/2 :=
    ev (by fun_prop) (by unfold W z; fun_prop) (by simp only [sub_zero,U,W]; linarith)
  have h2 : ∀ᶠ l in 𝓝 (0:ℝ), x*m < W δ t - 2*l :=
    ev (by fun_prop) (by fun_prop) (by simpa)
  have h3 : ∀ᶠ l in 𝓝 (0:ℝ), U δ (t-l) - (W δ t - 2*l)/2 < m :=
    ev (by unfold U z; fun_prop) (by fun_prop) (by simp only [mul_zero,sub_zero,U,W]; linarith)
  have hz : z δ t + √(2*t) = 1+δ := by unfold z; ring
  have h4 : ∀ᶠ l in 𝓝 (0:ℝ), (1-2*rate x η)*D l < -(2+z δ t+z δ (t-l)) :=
    ev (by fun_prop) (by unfold z; fun_prop) (by simp only [D,sub_zero]; linarith)
  have h5 : ∀ᶠ l in 𝓝 (0:ℝ), (2-2*rate x η)*D l < -(2*(z δ t+z δ (t-l))) :=
    ev (by fun_prop) (by unfold z; fun_prop) (by simp only [D,sub_zero]; linarith)
  obtain ⟨l,hl,hl',ha,hb',hc,he,hf⟩ := small_rat
    ((gt_mem_nhds (half_pos ht) : ∀ᶠ l in 𝓝 (0:ℝ), l < t/2).and
      (h1.and (h2.and (h3.and (h4.and h5)))))
  have hu : 0 < t-(l:ℝ) := by linarith
  have hp : 0 < D l := by unfold D; positivity
  obtain ⟨eh,eq⟩ := secant hu (sub_lt_self t hl) δ
  refine ⟨l,hl,hl',?_,?_,?_,?_,?_⟩
  · simpa only [sub_sub_cancel,sub_zero] using ha
  · simpa only [sub_sub_cancel,sub_zero] using hb'
  · simpa only [sub_sub_cancel,sub_zero] using hc
  · rw [eh,add_zero,sub_sub_cancel]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hp).mpr he) hl
  · rw [eq,add_zero,sub_sub_cancel]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hp).mpr hf) hl

abbrev Request := ℚ × ℚ × ℚ × ℚ × ℚ

def valid (x m η l e : ℝ) :=
  0 < x ∧ x < 1 ∧ 0 < m ∧ 0 < η ∧ 0 < l ∧ 0 < e

def good (x m η l e : ℝ) (Y L : ℝ → E k) :=
  valid x m η l e → Controls e Y L ∧
    RowRate.cellRate x l η (fun t => Y t) (fun t => L t) ∧
    Average.globalRate (x*m) m l η (fun t => Y t) (fun t => L t)

def requested (r : Request) (Y L : ℝ → E k) :=
  good r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 Y L

lemma exclude (hd : 0 < δ) (hk : 0 < k) {l : ℝ} (hv : valid x m η l ε)
    (hg : good x m η l ε Y L) (h : Touch δ Y v) (hl : l < time k v)
    (hw : Window δ x m η ε (time k v-l) (time k v)) : False := by
  obtain ⟨g,ha,hb⟩ := hg hv
  obtain ⟨hx,_,hm,_,hl0,he⟩ := hv
  have hk' : 0 < (k:ℝ) := by positivity
  have hv' := (lt_div_iff₀ hk').mp hl
  let u : ℝ≥0 := ⟨(v:ℝ)-l*k,sub_nonneg.mpr hv'.le⟩
  have hu : u ≤ v := NNReal.coe_le_coe.mp (sub_le_self _ (by positivity))
  have hlen : l*k ≤ (v:ℝ)-u := by change l*k ≤ (v:ℝ)-(v-l*k); linarith
  have ht : time k u = time k v-l := by
    change ((v:ℝ)-l*k)/k = (v:ℝ)/k-l
    rw [sub_div,mul_div_cancel_right₀ _ hk'.ne']
  rw [← ht] at hw
  exact h.hit.elim (no_H hk hd he hx g h hu hlen hw ha) (no_Q hk hd he hm g h hu hlen hw hb)

/-- Fix the macroscopic length at the limit point. The same request
then excludes either kind of first contact in a neighborhood of it. -/
lemma local_request (hd : 0 < δ) {t : ℝ} (ht : t ∈ Icc (δ^2/2) (1/2)) :
    ∃ r : Request, ∀ᶠ s in 𝓝 t, ∀ {n : ℕ} {Y L : ℝ → E n} {v : ℝ≥0},
      0 < n → time n v = s → Touch δ Y v → requested r Y L → False := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have ha : z δ t ≤ 1 := by
    have he := Real.sqrt_le_sqrt (show δ^2 ≤ 2*t by linarith [ht.1])
    rw [Real.sqrt_sq hd.le] at he
    unfold z; linarith
  have hp : 0 < z δ t := by
    have hs : √(2*t) ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith [ht.2] : 2*t ≤ 1)
    unfold z; linarith
  obtain ⟨x,m,η,hx,hxa,hm,hb,hη,hs⟩ := thresholds hd ht0 ha hp
  obtain ⟨l,hl,hl',hw⟩ := fixed_length hd ht0 hxa hm hb hs
  obtain ⟨e,he,hwe⟩ := small_rat (stable (p := 0) (a := fun _ : ℝ => t-l)
    (b := fun _ => t) (e := id) continuous_const continuous_const continuous_id hw)
  refine ⟨(x,m,η,l,e),?_⟩
  have hn := stable (p := t) (a := fun s => s-l) (b := id) (e := fun _ => (e:ℝ))
    (by fun_prop) continuous_id continuous_const hwe
  filter_upwards [hn,lt_mem_nhds (hl'.trans (half_lt_self ht0))] with s hw' hs' n Y L v hk eq h hg
  subst s
  exact exclude hd hk ⟨hx,hxa.trans_le ha,hp.trans hm,hη,hl,he⟩ hg h hs' hw'

/-- Compactness is applied to contact times only. No path-space limit is used. -/
lemma impossible (hd : 0 < δ) {d : ℕ → ℕ} (hk : ∀ n, 0 < d n)
    (Y L : (n : ℕ) → ℝ → E (d n)) (v : ℕ → ℝ≥0)
    (ht : ∀ n, Touch δ (Y n) (v n))
    (hg : ∀ r : Request, ∀ᶠ n in atTop, requested r (Y n) (L n)) : False := by
  let s := fun n => time (d n) (v n)
  have hi (n) : s n ∈ Icc (δ^2/2) (1/2) := ⟨(ht n).lower,(ht n).upper⟩
  obtain ⟨t,ht',φ,hφ,hs⟩ := isCompact_Icc.tendsto_subseq hi
  obtain ⟨r,hr⟩ := local_request hd ht'
  obtain ⟨n,hn,hg'⟩ := ((hs.eventually hr).and (hφ.tendsto_atTop.eventually (hg r))).exists
  exact hn (hk (φ n)) rfl (ht (φ n)) hg'

variable {P : (k : ℕ) → S k → HeatKernel k}
    {Z D : (k : ℕ) → S k → Driver k → ℝ → E k}

def stage (r : Request) (j : ℕ) (Y L : ℝ → E k) :=
  Controls (1/((j:ℝ)+1)) Y L ∧ requested r Y L

theorem comparison_of_stages (hd : 0 < δ)
    (hs : ∀ (r : Request) j, HighProb μ
      (fun k x => {w | stage r j (Z k x w) (D k x w)})) :
    HighProb μ (fun k x => {w | belowBoth δ (Z k x w)}) := by
  intro ε hε
  by_contra hn
  have hbad : ∀ N : ℕ, ∃ k > N, ∃ x, ε < μ k x {w | belowBoth δ (Z k x w)}ᶜ := by
    intro N
    by_contra! h
    apply hn
    filter_upwards [eventually_gt_atTop N] with k hk x using h k hk x
  obtain ⟨d,hd',hdx⟩ := Nat.exists_strictMono_subsequence hbad
  choose x hx using hdx
  obtain ⟨r,hr⟩ := exists_surjective_nat Request
  let A := fun j => {w | belowBoth δ (Z (d j) (x j) w)}ᶜ
  obtain ⟨φ,hφ,w,hw⟩ := diagonal_good (P := μ)
    (fun j k y => {w | stage (r j) j (Z k y w) (D k y w)}) (fun j => hs (r j) j)
    hd' x A hε (ne_top_of_lt (hx 0)) (fun j => (hx j).le)
  let k := fun n => d (φ (n+1))
  have hk (n) : 0 < k n := lt_of_lt_of_le (Nat.succ_pos n) ((hd'.comp hφ).id_le (n+1))
  let Y := fun n => Z (k n) (x (φ (n+1))) (w (n+1))
  let L := fun n => D (k n) (x (φ (n+1))) (w (n+1))
  have ht (n) : ∃ v, Touch δ (Y n) v := by
    have g : Controls (1/((n:ℝ)+1)) (Y n) (L n) := ((hw (n+1)).2 n (Nat.lt_succ_self n)).1
    exact first (hk n) g.cont g.inside hd (hw (n+1)).1
  choose v hv using ht
  refine impossible hd hk Y L v hv ?_
  intro q
  obtain ⟨j,rfl⟩ := hr q
  filter_upwards [eventually_ge_atTop j] with n hn using ((hw (n+1)).2 j (Nat.lt_succ_of_le hn)).2

/-- Simultaneous comparison up to macroscopic time 1/2, uniform in the initial
point. The window length in each rational request is independent of dimension. -/
theorem comparison
    {A : (k : ℕ) → S k → NormalMap k k} {y : (k : ℕ) → S k → V k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (P k s) (μ k s) (translate k (y k s))
      (fun w => (A k s).Z (y k s,w)) (fun w => (A k s).L (y k s,w)))
    (hd : 0 < δ) :
    HighProb μ (fun k s => {w | belowBoth δ ((A k s).Z (y k s,w))}) := by
  apply comparison_of_stages (D := fun k s w => (A k s).L (y k s,w)) hd
  rintro ⟨x,m,η,l,e⟩ j
  have hc := controls h (show 0 < 1/((j:ℝ)+1) by positivity)
  by_cases hv : valid x m η l e
  · obtain ⟨hx,hx',hm,hη,hl,he⟩ := hv
    have ha := RowRate.rowRate h (show RowRate.ValidA x l η from ⟨hx.le,hx',hl,hη⟩)
    have hb := Average.average h (show Average.ValidB ((x:ℝ)*m) m l η from
      ⟨mul_nonneg hx.le hm.le,mul_lt_of_lt_one_left hm hx',hl,hη⟩)
    exact highProb_mono (highProb_inter hc (highProb_inter (controls h he)
      (highProb_inter ha hb))) (fun _ _ _ hw => ⟨hw.1,fun _ => hw.2⟩)
  · exact highProb_mono hc (fun _ _ _ hw => ⟨hw,fun h' => (hv h').elim⟩)

end BirkhoffMix.Contact
