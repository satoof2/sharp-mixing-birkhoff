module
public import BirkhoffMix.Profile
public import BirkhoffMix.Threshold
import all BirkhoffMix.Threshold
import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
namespace BirkhoffMix.Crossing
open Filter Finset MeasureTheory WalkWeak WalkCompact Profile
open scoped Classical Topology
variable {k n : ℕ} {H : ℝ → E k → E k → ℝ}

private theorem rows (m : ℕ) (x : Table k n) : ∑ y, (K k n ^ m) x y = 1 := by
  induction m with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, K_sum, mul_one, ih]

private theorem symm (m : ℕ) (x y : Table k n) :
    (K k n ^ m) x y = (K k n ^ m) y x := by
  have he : (K k n).transpose = K k n := Matrix.ext fun i j => K_symm j i
  exact congrArg (fun M : Matrix (Table k n) (Table k n) ℝ => M y x)
    (show (K k n ^ m).transpose = _ from by rw [Matrix.transpose_pow, he])

private theorem centered_power (x y : Table k n) (m l : ℕ) (c : ℝ) :
    (K k n ^ (m+l)) x y - uniformMass y =
      ∑ z, ((K k n ^ m) x z - uniformMass z) * ((K k n ^ l) z y - c) := by
  have hc : ∑ z, (K k n ^ l) z y = 1 := by simp_rw [symm l _ y]; exact rows l y
  have hz : ∑ z, ((K k n ^ m) x z - uniformMass z) = 0 := by
    rw [sum_sub_distrib, rows, uniform_sum, sub_self]
  rw [pow_add, Matrix.mul_apply]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero, sub_mul,
    sum_sub_distrib]
  unfold uniformMass
  rw [← mul_sum, hc, mul_one]

theorem doeblin (x : Table k n) (m l : ℕ) {c : ℝ}
    (hb : ∀ z y : Table k n, c ≤ walkDensity l z y) :
    discTV x (m+l) ≤ (1-c) * discTV x m := by
  let N : ℝ := Fintype.card (Table k n)
  have hn : 0 < N := by unfold N; positivity
  have hp (z y : Table k n) : 0 ≤ (K k n ^ l) z y - c / N :=
    sub_nonneg.mpr ((div_le_iff₀' hn).mpr (hb z y))
  unfold discTV
  rw [← mul_div_assoc, mul_comm (1-c)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ z, |(K k n ^ m) x z - uniformMass z| * ((K k n ^ l) z y - c/N) := by
      refine sum_le_sum fun y _ => ?_
      rw [centered_power x y m l (c/N)]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun z _ => by rw [abs_mul, abs_of_nonneg (hp z y)]
    _ = _ := by
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum, sum_sub_distrib, rows, sum_const, card_univ, nsmul_eq_mul]
      change _ * (1 - N * (c / N)) = _
      rw [mul_div_cancel₀ _ hn.ne']

private theorem extension (g : Space k → ℝ) {a b : ℝ} (hg : ContinuousOn g (slab k a b)) :
    ∃ G : BoundedContinuousFunction (Space k) ℝ, ∀ p ∈ slab k a b, G p = g p := by
  let := isCompact_iff_compactSpace.mp (compact_slab k a b)
  let f : BoundedContinuousFunction (slab k a b) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨G,_,hG⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding
    (compact_slab k a b).isClosed.isClosedEmbedding_subtypeVal
  exact ⟨G,fun p hp => congrFun hG ⟨p,hp⟩⟩
theorem value_continuous (hk : 2 ≤ k) (h : KernelLimit k id H) :
    ContinuousOn (Function.uncurry (value H)) (positiveRegion k) := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  intro z hz
  have ht : 0 < z.1 := hz.1
  let g : Space k → ℝ := fun p => |H p.1 p.2.1 p.2.2 - 1|
  have hg : ContinuousOn g (slab k (z.1/2) (z.1+1)) :=
    ((h.continuous.mono (fun _ (hp : _ ∈ slab k (z.1/2) (z.1+1)) =>
      ⟨(half_pos ht).trans_le hp.1.1,hp.2⟩)).sub continuousOn_const).abs
  obtain ⟨G,hG⟩ := extension g hg
  have hc : Continuous (fun p : ℝ × E k => ∫ y, G (p.1,p.2,y) ∂bodyUniform k 1) := by
    apply continuous_of_dominated (bound := fun _ => ‖G‖)
    · intro x
      exact (show Continuous (fun y => G (x.1,x.2,y)) by fun_prop).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => G.norm_coe_le_norm _
    · exact integrable_const _
    · exact Eventually.of_forall fun _ => by fun_prop
  apply (hc.div_const 2).continuousWithinAt.congr_of_eventuallyEq_of_mem _ hz
  have ha : ∀ᶠ p in 𝓝[positiveRegion k] z, p.1 ∈ Set.Icc (z.1/2) (z.1+1) :=
    (continuous_fst.continuousWithinAt : ContinuousWithinAt Prod.fst (positiveRegion k) z).eventually
      (Icc_mem_nhds (half_lt_self ht) (by linarith : z.1 < z.1+1))
  have hm : ∀ᵐ x ∂bodyUniform k 1, x ∈ Body k 1 := by
    rw [← bodyUniform_support (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)]
    exact Measure.support_mem_ae
  filter_upwards [ha, self_mem_nhdsWithin] with p hp hx
  simp only [Function.uncurry, Profile.value, ite_eq_right (ne_of_gt (show 0 < p.1 from hx.1))]
  exact congrArg (· / 2) (integral_congr_ae (hm.mono fun y hy =>
    (hG (p.1,p.2,y) ⟨hp,hx.2,hy⟩).symm))

private theorem bounds (h : KernelLimit k id H) {x : E k} (hx : x ∈ Body k 1)
    {t : ℝ} (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ z y : Table k n,
      c ≤ walkDensity ⌊(n:ℝ)^2*t⌋₊ z y ∧ walkDensity ⌊(n:ℝ)^2*t⌋₊ z y ≤ C := by
  let f : Space k → ℝ := fun p => H p.1 p.2.1 p.2.2
  have hc : ContinuousOn f (slab k t t) :=
    h.continuous.mono fun _ hp => ⟨ht.trans_le hp.1.1,hp.2⟩
  have hn : (slab k t t).Nonempty := ⟨(t,x,x),⟨le_rfl,le_rfl⟩,hx,hx⟩
  obtain ⟨p,hp,hl⟩ := (compact_slab k t t).exists_isMinOn hn hc
  obtain ⟨q,hq,hu⟩ := (compact_slab k t t).exists_isMaxOn hn hc
  have hpos (r : Space k) (hr : r ∈ slab k t t) : 0 < f r :=
    h.positive _ (ht.trans_le hr.1.1) _ hr.2.1 _ hr.2.2
  have ha := hpos p hp
  have hb := hpos q hq
  refine ⟨f p/2, f q + f p/2, by positivity, by positivity, ?_⟩
  filter_upwards [h.uniform t t ht _ (half_pos ha), eventually_ge_atTop 1] with n hn hn'
  intro z y
  have hm : (t,embed z,embed y) ∈ slab k t t :=
    ⟨⟨le_rfl,le_rfl⟩,embed_mem z hn',embed_mem y hn'⟩
  have he : |walkDensity ⌊(n:ℝ)^2*t⌋₊ z y - f (t,embed z,embed y)| < f p/2 :=
    hn t ⟨le_rfl,le_rfl⟩ z y
  rw [abs_lt] at he
  constructor <;> linarith [show f p ≤ f (t,embed z,embed y) from hl hm,
    show f (t,embed z,embed y) ≤ f q from hu hm]

theorem contraction (hk : 2 ≤ k) (h : KernelLimit k id H) {x : E k} (hx : x ∈ Body k 1)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ c : ℝ, 0 < c ∧ Profile.value H t x ≤ (1-c) * Profile.value H s x := by
  obtain ⟨c,_,hc,_,hb⟩ := bounds h hx (sub_pos.mpr hst)
  refine ⟨c,hc,le_of_tendsto_of_tendsto (nearest_tv hk h hx (hs.trans hst))
    (tendsto_const_nhds.mul (nearest_tv hk h hx hs)) ?_⟩
  filter_upwards [hb] with n hn
  have he : ⌊(n:ℝ)^2*s⌋₊ + ⌊(n:ℝ)^2*(t-s)⌋₊ ≤ ⌊(n:ℝ)^2*t⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (show 0 ≤ (n:ℝ)^2*s by positivity),
      Nat.floor_le (show 0 ≤ (n:ℝ)^2*(t-s) from mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hst.le))]
  exact (Profile.antitone hk _ he).trans (doeblin _ _ _ (fun z y => (hn z y).1))

private theorem square_bound (x : Table k n) (m l e : ℕ) (he : m+m = l+e)
    {C : ℝ} (hb : ∀ z y : Table k n, 0 ≤ walkDensity e z y ∧ walkDensity e z y ≤ C) :
    (2 * discTV x m)^2 ≤ 2 * discTV x l * C := by
  let N : ℝ := Fintype.card (Table k n)
  have hn : 0 < N := by unfold N; positivity
  have hd : (K k n ^ (m+m)) x x - uniformMass x =
      ∑ y, ((K k n ^ m) x y - uniformMass y)^2 := by
    rw [centered_power x x m m (uniformMass x)]
    exact sum_congr rfl fun y _ => by rw [symm m y x, sq]; rfl
  unfold discTV
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hs := sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun y => |(K k n ^ m) x y - uniformMass y|)
  simp only [sq_abs, card_univ, ← hd, he, centered_power x x l e 0, sub_zero] at hs
  apply hs.trans
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hb z x).1).trans
    (mul_le_mul_of_nonneg_left (hb z x).2 (abs_nonneg _))

private theorem propagate (hk : 2 ≤ k) (h : KernelLimit k id H)
    {x : E k} (hx : x ∈ Body k 1) {s : ℝ} (hs : 0 < s)
    (hp : 0 < Profile.value H s x) : 0 < Profile.value H (s * (3/2)) x := by
  obtain ⟨c,C,hc,hC,hb⟩ := bounds h hx (show 0 < s/4 by positivity)
  have ht := nearest_tv hk h hx hs
  have hu := nearest_tv hk h hx (show 0 < s * (3/2) by positivity)
  have hi : (2 * Profile.value H s x)^2 ≤ 2 * Profile.value H (s*(3/2)) x * C := by
    refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul ht).pow 2)
      ((tendsto_const_nhds.mul hu).mul tendsto_const_nhds) ?_
    have hlim : Tendsto (fun n : ℕ => (n:ℝ)^2*s) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const hs
    filter_upwards [hb,hlim.eventually (eventually_ge_atTop 8)] with n hn hn'
    let m := ⌊(n:ℝ)^2*s⌋₊
    let e := ⌊(n:ℝ)^2*(s/4)⌋₊
    have hle : ⌊(n:ℝ)^2*(s*(3/2))⌋₊ + e ≤ m+m := by
      unfold e m
      change 8 ≤ (n:ℝ)^2*s at hn'
      suffices hh : (⌊(n:ℝ)^2*(s*(3/2))⌋₊ : ℝ) + ⌊(n:ℝ)^2*(s/4)⌋₊ ≤
          (⌊(n:ℝ)^2*s⌋₊ : ℝ) + ⌊(n:ℝ)^2*s⌋₊ by exact_mod_cast hh
      linarith [Nat.lt_floor_add_one ((n:ℝ)^2*s),
        Nat.floor_le (show 0 ≤ (n:ℝ)^2*(s*(3/2)) by positivity),
        Nat.floor_le (show 0 ≤ (n:ℝ)^2*(s/4) by positivity)]
    refine (square_bound (nearest n x) m (m+m-e) e (by omega)
      (C := C) (fun z y => ⟨hc.le.trans (hn z y).1,(hn z y).2⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Profile.antitone hk _ (by omega)) (by norm_num)) hC.le
  by_contra! hneg
  exact (not_lt.mpr (hi.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg) hC.le))) (by positivity)

theorem value_pos (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    {x : E k} (hx : x ∈ Body k 1) {t : ℝ} (ht : 0 < t) : 0 < Profile.value H t x := by
  obtain ⟨a,_,ha,_,hs,_⟩ := hend (1/2) (by norm_num)
  have hlim : Tendsto (fun m : ℕ => t / (3/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
  have hp : 0 < Profile.value H (t / (3/2)^m) x := by
    have he := hs x hx _ ⟨by positivity,hm.le⟩
    linarith [(abs_le.mp he).1]
  clear hm
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    apply ih
    have he := propagate hk h hx (by positivity) hp
    rwa [pow_succ, ← div_div, div_mul_cancel₀ _ (by norm_num : (3/2:ℝ) ≠ 0)] at he

theorem strict (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    {x : E k} (hx : x ∈ Body k 1) :
    StrictAntiOn (fun t => Profile.value H t x) (Set.Ici 0) := by
  have dec {s t : ℝ} (hs : 0 < s) (hst : s < t) :
      Profile.value H t x < Profile.value H s x := by
    obtain ⟨c,hc,he⟩ := contraction hk h hx hs hst
    linarith [mul_pos hc (value_pos hk h hend hx hs)]
  intro s hs t _ hst
  rcases (show 0 ≤ s from hs).eq_or_lt with he | hs
  · subst s
    have hu : Profile.value H (t/2) x ≤ 1 :=
      le_of_tendsto (nearest_tv hk h hx (half_pos hst))
        (Eventually.of_forall fun n => (tv_bounds hk _ _).2)
    simpa [Profile.value] using (dec (half_pos hst) (half_lt_self hst)).trans_le hu
  exact dec hs hst

/-- Crossing in walk time, before division by the intrinsic dimension. -/
def crossingTime (H : ℝ → E k → E k → ℝ) (α : ℝ) (x : Body k 1) : ℝ :=
  if h : ∃ t : ℝ, 0 < t ∧ Profile.value H t x.val = α then h.choose else 0

def τ (H : ℝ → E k → E k → ℝ) (α : ℝ) (x : Body k 1) :=
  crossingTime H α x / (d k : ℝ)

variable {α : ℝ}

theorem crossing_spec (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    (ha : α ∈ Set.Ioo (0:ℝ) 1) (x : Body k 1) :
    0 < crossingTime H α x ∧ Profile.value H (crossingTime H α x) x.val = α := by
  obtain ⟨a,b,hp,hab,hs,hl⟩ := hend (min α (1-α)/2)
    (half_pos (lt_min ha.1 (sub_pos.mpr ha.2)))
  have hc : ContinuousOn (fun t => Profile.value H t x.val) (Set.Icc a b) :=
    (value_continuous hk h).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hp.trans_le ht.1,x.property⟩)
  have hm : α ∈ Set.Icc (Profile.value H b x.val) (Profile.value H a x.val) := by
    have h₁ := (abs_le.mp (hs _ x.property a ⟨hp.le,le_rfl⟩)).1
    have h₂ := (abs_le.mp (hl _ x.property b le_rfl)).2
    constructor <;> linarith [ha.1,ha.2,min_le_left α (1-α),min_le_right α (1-α)]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc hm
  have he' : ∃ t : ℝ, 0 < t ∧ Profile.value H t x.val = α :=
    ⟨t,hp.trans_le ht.1,he⟩
  rw [crossingTime, dite_eq_left he']
  exact he'.choose_spec

theorem crossing_continuous (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    (ha : α ∈ Set.Ioo (0:ℝ) 1) : Continuous (crossingTime H α) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := crossingTime H α x
  have hspec := crossing_spec hk h hend ha
  obtain ⟨hb,he⟩ := hspec x
  let r := min (b/2) (ε/2)
  have hr : 0 < r := lt_min (half_pos hb) (half_pos hε)
  have hrb : r < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hre : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hl : 0 < b-r := sub_pos.mpr hrb
  have hu : 0 < b+r := add_pos hb hr
  have hc (t : ℝ) (ht : 0 < t) : Continuous (fun y : Body k 1 => Profile.value H t y.val) :=
    (value_continuous hk h).comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun y => ⟨ht,y.property⟩)
  have hs := strict hk h hend x.property
  have lo : α < Profile.value H (b-r) x.val :=
    he ▸ hs hl.le hb.le (sub_lt_self b hr)
  have up : Profile.value H (b+r) x.val < α :=
    he ▸ hs hb.le hu.le (lt_add_of_pos_right b hr)
  filter_upwards [(hc _ hl).continuousAt.eventually (lt_mem_nhds lo),
    (hc _ hu).continuousAt.eventually (gt_mem_nhds up)] with y hy hy'
  have sy := strict hk h hend y.property
  obtain ⟨hp,eq⟩ := hspec y
  have ly : b-r < crossingTime H α y := by
    by_contra! hn
    exact (show α < Profile.value H (b-r) y.val from hy).not_ge
      ((sy.antitoneOn hp.le hl.le hn).trans_eq eq)
  have uy : crossingTime H α y < b+r := by
    by_contra! hn
    exact (show Profile.value H (b+r) y.val < α from hy').not_ge
      (eq.symm.trans_le (sy.antitoneOn hu.le hp.le hn))
  rw [Real.dist_eq, abs_lt]
  change -ε < crossingTime H α y - b ∧ crossingTime H α y - b < ε
  constructor <;> linarith

private theorem lower_margin {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x := by
  by_cases hn : (Set.univ : Set X).Nonempty
  · obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMinOn hn hc.continuousOn
    exact ⟨_,hp x,fun y => hm (Set.mem_univ y)⟩
  exact ⟨1,one_pos,fun x => (hn ⟨x,Set.mem_univ _⟩).elim⟩

theorem margins (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    (ha : α ∈ Set.Ioo (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∃ r δ : ℝ, 0 < r ∧ r < ε ∧ 0 < δ ∧ ∀ x : Body k 1,
      0 < crossingTime H α x - r ∧
      α + δ ≤ Profile.value H (crossingTime H α x - r) x.val ∧
      Profile.value H (crossingTime H α x + r) x.val ≤ α - δ := by
  let := isCompact_iff_compactSpace.mp (compact_body k 1)
  have hc := crossing_continuous hk h hend ha
  have hs := crossing_spec hk h hend ha
  obtain ⟨a,hp,hl⟩ := lower_margin hc (fun x => (hs x).1)
  let r := min a ε / 2
  have hr : 0 < r := half_pos (lt_min hp he)
  have hlt : r < min a ε := half_lt_self (lt_min hp he)
  have hm (x : Body k 1) := sub_pos.mpr ((hlt.trans_le (min_le_left _ _)).trans_le (hl x))
  have hu (x : Body k 1) := add_pos (hs x).1 hr
  have hv {f : Body k 1 → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
      Continuous (fun x => Profile.value H (f x) x.val) :=
    (value_continuous hk h).comp_continuous (hf.prodMk continuous_subtype_val)
      (fun x => ⟨hpos x,x.property⟩)
  have h₁ : Continuous (fun x : Body k 1 => Profile.value H (crossingTime H α x - r) x.val - α) :=
    (hv (hc.sub continuous_const) hm).sub continuous_const
  have h₂ : Continuous (fun x : Body k 1 => α - Profile.value H (crossingTime H α x + r) x.val) :=
    continuous_const.sub (hv (hc.add continuous_const) hu)
  have hpos (x : Body k 1) := strict hk h hend x.property
  obtain ⟨δ,hδ,hd⟩ := lower_margin (h₁.min h₂) (fun x => lt_min
    (sub_pos.mpr ((hs x).2.symm.trans_lt
      (hpos x (hm x).le (hs x).1.le (sub_lt_self _ hr))))
    (sub_pos.mpr ((hpos x (hs x).1.le (hu x).le (lt_add_of_pos_right _ hr)).trans_eq (hs x).2)))
  refine ⟨r,δ,hr,hlt.trans_le (min_le_right _ _),hδ,fun x => ⟨hm x,?_⟩⟩
  obtain ⟨l,u⟩ := le_min_iff.mp (hd x)
  constructor <;> linarith

/-- The witness of finiteness is part of the conclusion, even for the worst start. -/
def UniformCrossing (H : ℝ → E k → E k → ℝ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n, ∀ x : Table k n,
    ∃ ht : ∃ m, discTV x m ≤ α,
      |(hitStep (discTV x) α ht : ℝ) / (n:ℝ)^2 -
        (d k : ℝ) * τ H α ⟨embed x,embed_mem x hn⟩| < ε

theorem uniform_crossing (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    (ha : α ∈ Set.Ioo (0:ℝ) 1) : UniformCrossing H α := by
  intro ε he
  obtain ⟨r,δ,hr,hre,hδ,hm⟩ := margins hk h hend ha he
  filter_upwards [uniform_of_endpoints hk h hend (half_pos hδ)] with n hn
  intro hn' x
  let y : Body k 1 := ⟨embed x,embed_mem x hn'⟩
  let b := crossingTime H α y
  obtain ⟨hp,hl,hu⟩ := hm y
  have hlo : α < discTV x ⌊(n:ℝ)^2 * (b-r)⌋₊ := by
    have hv := hn x (b-r) hp.le
    unfold profileError at hv
    change α + δ ≤ Profile.value H (b-r) (embed x) at hl
    linarith [(abs_le.mp hv).1]
  have hhi : discTV x ⌊(n:ℝ)^2 * (b+r)⌋₊ ≤ α := by
    have hv := hn x (b+r) (by change 0 < b-r at hp; linarith)
    unfold profileError at hv
    change Profile.value H (b+r) (embed x) ≤ α - δ at hu
    linarith [(abs_le.mp hv).2]
  have ht : ∃ m, discTV x m ≤ α := ⟨_,hhi⟩
  refine ⟨ht,?_⟩
  let T := hitStep (discTV x) α ht
  have ht₁ : ⌊(n:ℝ)^2 * (b-r)⌋₊ < T := by
    by_contra! hle
    exact hlo.not_ge ((Profile.antitone hk x hle).trans (hitStep_spec _ _ ht))
  have ht₂ : T ≤ ⌊(n:ℝ)^2 * (b+r)⌋₊ := hitStep_min _ _ ht hhi
  have hN : 0 < (n:ℝ)^2 := by positivity
  have hd : (0 : ℝ) < d k := by
    exact_mod_cast (show 0 < d k from pow_pos (by omega : 0 < k-1) 2)
  have l : b-r < (T:ℝ) / (n:ℝ)^2 := by
    rw [lt_div_iff₀' hN]
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast ht₁)
  have u : (T:ℝ) / (n:ℝ)^2 ≤ b+r := by
    rw [div_le_iff₀' hN]
    exact (Nat.le_floor_iff (mul_nonneg hN.le (add_pos (crossing_spec hk h hend ha y).1 hr).le)).mp ht₂
  rw [τ,mul_div_cancel₀ _ hd.ne',abs_lt]
  change -ε < (T:ℝ) / (n:ℝ)^2 - b ∧ (T:ℝ) / (n:ℝ)^2 - b < ε
  constructor <;> linarith

theorem crossing (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    (ha : α ∈ Set.Ioo (0:ℝ) 1) : Continuous (τ H α) ∧ UniformCrossing H α :=
  ⟨(crossing_continuous hk h hend ha).div_const _, uniform_crossing hk h hend ha⟩

open BirkhoffMix.Unique

/-- Identification with the physical first hitting time used by the cutoff theorem. -/
theorem τ_eq_hit (hk : 2 ≤ k) (h : KernelLimit k id (walkHeat hk))
    (hend : Endpoints (walkHeat hk)) {P : HeatKernel k} (hP : NeumannSpec k 1 P)
    (ha : α ∈ Set.Ioo (0:ℝ) 1) (x : Body k 1) :
    τ (walkHeat hk) α x = hit (fun t => heatTV P 1 t.toNNReal (centered x.val)) α := by
  have hd : (0 : ℝ) < d k := by
    exact_mod_cast (show 0 < d k from pow_pos (by omega : 0 < k-1) 2)
  obtain ⟨hp,he⟩ := crossing_spec hk h hend ha x
  have hs := strict hk h hend x.property
  have hm : heatTV P 1 (τ (walkHeat hk) α x).toNNReal (centered x.val) = α := by
    exact (walkHeat_tv hk hP x.property hp.le).symm.trans he
  have hn : 0 ≤ τ (walkHeat hk) α x := (div_pos hp hd).le
  let F := fun t : ℝ => heatTV P 1 t.toNNReal (centered x.val)
  have hne : (hitSet F α).Nonempty := ⟨_,hn,hm.le⟩
  refine le_antisymm (le_csInf hne ?_) (hit_le (g := F) hn hm.le)
  intro t ht
  by_contra! hlt
  have hlt' := (lt_div_iff₀ hd).mp hlt
  have ht' := mul_nonneg ht.1 hd.le
  have hv := hs ht' hp.le hlt'
  change Profile.value (walkHeat hk) _ _ < Profile.value (walkHeat hk) _ _ at hv
  rw [he, walkHeat_tv hk hP x.property ht', mul_div_cancel_right₀ _ hd.ne'] at hv
  exact hv.not_ge ht.2

/-- Fixed k and fixed level. All starts share the same eventual bound in n. -/
theorem heat_crossing (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hu : ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b)
    {P : HeatKernel k} (hP : NeumannSpec k 1 P) (ha : α ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (τ (walkHeat hk) α) ∧ UniformCrossing (walkHeat hk) α ∧
    ∀ x : Body k 1, τ (walkHeat hk) α x =
      hit (fun t => heatTV P 1 t.toNNReal (centered x.val)) α := by
  have h := heat_limit hk hu
  have hend := endpoints hk hc h
  obtain ⟨hc',hu'⟩ := crossing hk h hend ha
  exact ⟨hc',hu',τ_eq_hit hk h hend hP ha⟩

/-- The maximum in the second assertion of the profile theorem. The infimum
on ℕ agrees with hitStep for every start once n is sufficiently large. -/
theorem max_hit_error (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hu : ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b)
    {P : HeatKernel k} (hP : NeumannSpec k 1 P) (ha : α ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ => univ.sup' univ_nonempty fun x : Table k n =>
      |((sInf {m : ℕ | discTV x m ≤ α} : ℕ) : ℝ) / (n:ℝ)^2 -
        (d k : ℝ) * hit (fun t => heatTV P 1 t.toNNReal (centered (embed x))) α|)
      atTop (𝓝 0) := by
  obtain ⟨_,hu',he⟩ := heat_crossing hk hc hu hP ha
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le
      (le_sup'_of_le _ (mem_univ (vertex k n)) (abs_nonneg _))
  intro ε hε
  filter_upwards [hu' ε hε, eventually_ge_atTop 1] with n hn hn'
  rw [sup'_lt_iff]
  intro x _
  obtain ⟨ht,hx⟩ := hn hn' x
  rw [he] at hx
  rw [Nat.sInf_def (show {m : ℕ | discTV x m ≤ α}.Nonempty from ht)]
  exact hx

end BirkhoffMix.Crossing
