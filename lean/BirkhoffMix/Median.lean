module
public import BirkhoffMix.Copy
public import BirkhoffMix.Matching
import all BirkhoffMix.Uniform
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace BirkhoffMix.Median
open MeasureTheory ProbabilityTheory Filter Set Reflection
open scoped NNReal ENNReal Topology Classical

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def majority (s : Finset (Fin k)) := s.powerset.filter fun t => s.card < 2*t.card

private lemma mem_majority {s t : Finset (Fin k)} :
    t ∈ majority s ↔ t ⊆ s ∧ s.card < 2*t.card := by simp [majority]

def low (t : Finset (Fin k)) (f : Fin k → ℝ) :=
  if ht : t.Nonempty then t.inf' ht f else 0

/-- Maximal minimum over strict majorities is the lower central order statistic. -/
def lower (s : Finset (Fin k)) (f : Fin k → ℝ) :=
  if h : (majority s).Nonempty then (majority s).sup' h (fun t => low t f) else 0

def median (s : Finset (Fin k)) (f : Fin k → ℝ) :=
  (lower s f - lower s (fun r => -f r)) / 2

@[simp] theorem median_empty (f : Fin k → ℝ) : median ∅ f = 0 := by
  have h : majority (∅ : Finset (Fin k)) = ∅ := by ext; simp [mem_majority]
  simp [median,lower,h]

lemma lower_bounds {s t : Finset (Fin k)} {f : Fin k → ℝ} {a b : ℝ}
    (ht : t ∈ majority s) (hf : ∀ r ∈ t, a ≤ f r ∧ f r ≤ b) :
    a ≤ lower s f ∧ lower s f ≤ b := by
  have hn : (majority s).Nonempty := ⟨_,ht⟩
  obtain ⟨hs,hc⟩ := mem_majority.mp ht
  rw [lower,dite_eq_left hn]
  constructor
  · refine le_trans ?_ (Finset.le_sup' (fun u => low u f) ht)
    rw [low,dite_eq_left (Finset.card_pos.mp (by omega : 0 < t.card))]
    exact Finset.le_inf' _ _ fun r hr => (hf r hr).1
  · apply Finset.sup'_le
    intro u hu
    obtain ⟨hus,huc⟩ := mem_majority.mp hu
    have h := Finset.card_le_card (Finset.union_subset hs hus)
    have := Finset.card_union_add_card_inter t u
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (by omega : 0 < (t ∩ u).card)
    obtain ⟨hr,hr'⟩ := Finset.mem_inter.mp hr
    rw [low,dite_eq_left (show u.Nonempty from ⟨r,hr'⟩)]
    exact (Finset.inf'_le f hr').trans (hf r hr).2

theorem median_bound {s t : Finset (Fin k)} {f : Fin k → ℝ} {c d : ℝ}
    (ht : t ∈ majority s) (hf : ∀ r ∈ t, |f r - c| ≤ d) :
    |median s f - c| ≤ d := by
  have h (r) (hr : r ∈ t) := abs_le.mp (hf r hr)
  have hl := lower_bounds (f := f) (a := c-d) (b := c+d) ht
    (fun r hr => by constructor <;> linarith [h r hr])
  have hu := lower_bounds (f := fun r => -f r) (a := -c-d) (b := -c+d) ht
    (fun r hr => by constructor <;> linarith [h r hr])
  unfold median
  exact abs_le.mpr (by constructor <;> linarith)

/-- The two central order statistics can be specified by counts, including ties. -/
lemma lower_eq {s : Finset (Fin k)} {f : Fin k → ℝ} {a : ℝ}
    (hge : s.card < 2*(s.filter fun r => a ≤ f r).card)
    (hle : s.card ≤ 2*(s.filter fun r => f r ≤ a).card) : lower s f = a := by
  let t := s.filter fun r => a ≤ f r
  let v := s.filter fun r => f r ≤ a
  have ht : t ∈ majority s := mem_majority.mpr ⟨Finset.filter_subset _ _,hge⟩
  have hn : (majority s).Nonempty := ⟨t,ht⟩
  rw [lower,dite_eq_left hn]
  apply le_antisymm
  · apply Finset.sup'_le
    intro u hu
    obtain ⟨hus,huc⟩ := mem_majority.mp hu
    have h := Finset.card_le_card (Finset.union_subset hus (show v ⊆ s from Finset.filter_subset _ _))
    have := Finset.card_union_add_card_inter u v
    change s.card ≤ 2*v.card at hle
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (by omega : 0 < (u ∩ v).card)
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hr
    rw [low,dite_eq_left (show u.Nonempty from ⟨r,hu⟩)]
    exact (Finset.inf'_le f hu).trans (Finset.mem_filter.mp hv).2
  · refine le_trans ?_ (Finset.le_sup' (fun u => low u f) ht)
    change s.card < 2*t.card at hge
    rw [low,dite_eq_left (Finset.card_pos.mp (by omega : 0 < t.card))]
    exact Finset.le_inf' _ _ fun _ hr => (Finset.mem_filter.mp hr).2

theorem median_eq_central_mean {s : Finset (Fin k)} {f : Fin k → ℝ} {a b : ℝ}
    (ha : s.card < 2*(s.filter fun r => a ≤ f r).card)
    (ha' : s.card ≤ 2*(s.filter fun r => f r ≤ a).card)
    (hb : s.card < 2*(s.filter fun r => f r ≤ b).card)
    (hb' : s.card ≤ 2*(s.filter fun r => b ≤ f r).card) :
    median s f = (a+b)/2 := by
  have h : lower s (fun r => -f r) = -b :=
    lower_eq (by simpa using hb) (by simpa using hb')
  rw [median,lower_eq ha ha',h,sub_neg_eq_add]

private lemma lower_meas (s : Finset (Fin k)) (f : Ω → Fin k → ℝ)
    (hf : ∀ r ∈ s, Measurable fun w => f w r) : Measurable fun w => lower s (f w) := by
  have ml (t) (ht : t ∈ majority s) : Measurable fun w => low t (f w) := by
    obtain ⟨hs,hc⟩ := mem_majority.mp ht
    have hn := Finset.card_pos.mp (by omega : 0 < t.card)
    simp only [low,dite_eq_left hn]
    have m : Measurable (t.inf' hn (fun r w => f w r)) :=
      Finset.inf'_induction hn _ (fun _ ha _ hb => ha.inf hb) fun r hr => hf r (hs hr)
    convert m using 1
    funext w
    rw [Finset.inf'_apply]
  by_cases h : (majority s).Nonempty
  · simp only [lower,dite_eq_left h]
    convert Finset.measurable_sup' h (f := fun t w => low t (f w)) ml using 1
    funext w
    rw [Finset.sup'_apply]
  · simp only [lower,dite_eq_right h]; exact measurable_const

theorem median_meas (s : Ω → Finset (Fin k)) (f : Ω → Fin k → ℝ) (i : Fin k)
    (hs : ∀ r, MeasurableSet {w | r ∈ s w}) (hi : ∀ w, i ∉ s w)
    (hf : ∀ r, r ≠ i → Measurable fun w => f w r) :
    Measurable fun w => median (s w) (f w) := by
  intro U hU
  let g := fun t w => median t (f w)
  have eq : (fun w => median (s w) (f w)) ⁻¹' U =
      ⋃ t : Finset (Fin k), {w | s w = t} ∩ g t ⁻¹' U := by ext; simp [g]
  rw [eq]
  apply MeasurableSet.iUnion
  intro t
  by_cases hit : i ∈ t
  · have ht : {w | s w = t} = ∅ := by
      ext w
      simp only [mem_ofPred_eq,notMem_empty,iff_false]
      exact fun e => hi w (e.symm ▸ hit)
    simp [ht]
  have hm : MeasurableSet {w | s w = t} := by
    rw [show {w | s w = t} = ⋂ r, {w | r ∈ s w ↔ r ∈ t} by ext; simp [Finset.ext_iff]]
    refine MeasurableSet.iInter fun r => ?_
    by_cases hr : r ∈ t
    · simpa [hr] using hs r
    · simpa [hr,compl_ofPred] using (hs r).compl
  have mf (r) (hr : r ∈ t) := hf r (by rintro rfl; contradiction)
  exact hm.inter (((lower_meas t f mf).sub (lower_meas t (fun w r => -f w r)
    (fun r hr => (mf r hr).neg))).div_const 2 hU)

def clip (K z : ℝ) := max (-K) (min K z)

lemma clip_bound {K c z : ℝ} (hc : |c| ≤ K) : |clip K z - c| ≤ |z-c| := by
  unfold clip
  obtain ⟨_,_⟩ := abs_le.mp hc
  rw [abs_le]
  have := abs_le.mp (le_refl |z-c|)
  constructor <;> grind

variable (i : Fin k) (u h : ℝ≥0) (K : ℝ) (S : NormalMap k k) (x : V k)

def tests := Matching.riseHold (fun t (w : Driver k) => w t) u (u+h) K

def rows (e : Cell k) (w : Driver k) := Matching.witnesses (tests (k := k) u h K) i e w

/-- Difference between raw and copied increments on [u+h-a,u+h]. -/
def reading (a : ℝ≥0) (c : Cell k) (w : Copy.Pair k) :=
  (w.1 (u+h) c - w.1 (u+(h-a)) c) -
  ((Copy.path i u h S x w h).val c - (Copy.path i u h S x w (h-a)).val c)

def proxy (a : ℝ≥0) (e : Cell k) (w : Copy.Pair k) :=
  if e.1 = e.2 then 0 else clip K (median (rows i u h K e w.1)
    (fun r => reading i u h S x a (r,e.1) w - reading i u h S x a (r,e.2) w))

theorem proxy_meas (μ : Measure (Driver k)) (a : ℝ≥0) (e : Cell k) :
    Measurable[Copy.info i u h μ] (proxy i u h K S x a e) := by
  let : MeasurableSpace (Copy.Pair k) := Copy.info i u h μ
  have m : Measurable (Copy.reveal i u h) :=
    (Measurable.of_comap_le le_rfl).mono le_eventuallyMeasurableSpace le_rfl
  have past (c : Cell k) (t : ℝ≥0) (ht : t ≤ u) :
      Measurable (fun w : Copy.Pair k => w.1 t c) := by
    have he : Measurable (fun w : Copy.Pair k => w.1 (min t u) c) :=
      (measurable_pi_apply t).comp (((measurable_pi_apply c).comp m.fst).fst)
    rwa [min_eq_left ht] at he
  have inc (c : Cell k) (hc : c.1 ≠ i) (t : ℝ≥0) (ht : t ≤ h) :
      Measurable (fun w : Copy.Pair k => w.1 (u+t) c - w.1 u c) := by
    have he : Measurable (fun w : Copy.Pair k => (Copy.rest i u h w.1 c).2 t) :=
      (measurable_pi_apply t).comp (((measurable_pi_apply c).comp m.fst).snd)
    simpa [Copy.rest,Copy.visible,hc,Copy.window,Copy.cells,min_eq_left ht] using he
  have mr (r) : MeasurableSet {w : Copy.Pair k | r ∈ rows i u h K e w.1} := by
    refine Matching.witness_measurable (D := fun t (w : Copy.Pair k) => w.1 t)
      (u := u) (v := u+h) (K := K) i (by intros; fun_prop)
      (fun c _ => (past c u le_rfl).sub (past c _ tsub_le_self)) ?_ e r
    intro c hc t ht
    simpa only [add_tsub_cancel_of_le ht.1] using inc c hc (t-u)
      (tsub_le_iff_right.mpr (by simpa [add_comm] using ht.2))
  have my (c : Cell k) (t : ℝ≥0) :
      Measurable (fun w => (Copy.path i u h S x w t).val c) :=
    (show Continuous (fun p : Path k => (p t).val c) by fun_prop).measurable.comp
      (Copy.path_meas i u h μ S x)
  have mz (c : Cell k) (hc : c.1 ≠ i) : Measurable (reading i u h S x a c) := by
    have he := ((inc c hc h le_rfl).sub (inc c hc (h-a) tsub_le_self)).sub
      ((my c h).sub (my c (h-a)))
    convert he using 1
    funext w
    simp [reading]
  by_cases hd : e.1 = e.2
  · unfold proxy; simp only [hd,↓reduceIte]; exact measurable_const
  unfold proxy clip
  simp only [hd,↓reduceIte]
  apply measurable_const.max
  apply measurable_const.min
  exact median_meas _ _ i mr (fun w => by simp [rows,Matching.witnesses])
    (fun r hr => (mz (r,e.1) hr).sub (mz (r,e.2) hr))

def R (z : E k) (r : Fin k) := rowSum z r / k
def C (z : E k) (j : Fin k) := colSum z j / k
def G (z : E k) := total z / (k:ℝ)^2

def pushInc (w : Driver k) (s t : ℝ≥0) : E k := S.L (x,w) t - S.L (x,w) s
def full (w : Driver k) := pushInc S x w (u-1) (u+h)
def force (w : Driver k) (a : ℝ≥0) := C (pushInc S x w (u+(h-a)) (u+h))
def goodCols (w : Driver k) := Finset.univ.filter fun j => C (full u h S x w) j ≤ K
def excluded (w : Driver k) := Finset.univ.filter fun r => K < R (full u h S x w) r

def accurate (ξ : ℝ) (w : Driver k) : Prop :=
  ∀ s t : ℝ≥0, u-1 ≤ s → s ≤ t → t ≤ u+h → ∀ c : Cell k,
    |w t c - w s c - «Π» k (w t - w s) c| ≤ ξ

variable {K u h S x} {w : Driver k} {ξ : ℝ}

lemma push_nonneg (hx : x ∈ relativeBody k k) {s t : ℝ≥0} (hst : s ≤ t) (c : Cell k) :
    0 ≤ pushInc S x w s t c :=
  sub_nonneg.mpr ((S.regulates hx w).mono c hst)

lemma loads (hx : x ∈ relativeBody k k) {s t : ℝ≥0} (hs : u-1 ≤ s)
    (hst : s ≤ t) (ht : t ≤ u+h) (r q : Fin k) :
    R (pushInc S x w s t) r ≤ R (full u h S x w) r ∧
    C (pushInc S x w s t) q ≤ C (full u h S x w) q ∧
    0 ≤ C (pushInc S x w s t) q ∧ 0 ≤ G (pushInc S x w s t) := by
  have hm (c : Cell k) : pushInc S x w s t c ≤ full u h S x w c :=
    sub_le_sub ((S.regulates hx w).mono c ht) ((S.regulates hx w).mono c hs)
  have hn := push_nonneg (S := S) (w := w) hx hst
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hm _) (by positivity),
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hm _) (by positivity),
    div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by positivity),
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _) (by positivity)⟩

lemma equation (hx : x ∈ relativeBody k k) (S : NormalMap k k) (w : Driver k)
    (s t : ℝ≥0) (r q : Fin k) :
    translate k (S.X (x,w) t) (r,q) - translate k (S.X (x,w) s) (r,q) =
    «Π» k (w t - w s) (r,q) + pushInc S x w s t (r,q) -
    R (pushInc S x w s t) r - C (pushInc S x w s t) q + G (pushInc S x w s t) := by
  have e := congrArg (fun z : E k => z (r,q)) ((S.regulates hx w).inc s t)
  simp only [PiLp.sub_apply,PiLp.add_apply] at e
  rw [show «Π» k (S.L (x,w) t - S.L (x,w) s) (r,q) = _ from
    proj_apply (S.L (x,w) t - S.L (x,w) s) r q] at e
  simp only [translate,PiLp.add_apply,add_sub_add_left_eq_sub,e,R,C,G,pushInc,PiLp.sub_apply]
  ring

lemma no_push (hx : x ∈ relativeBody k k) (he : accurate u h ξ w)
    (hξ : ξ ≤ K) (hK : 0 < K) {r q : Fin k}
    (hr : r ∉ excluded u h K S x w) (hq : q ∈ goodCols u h K S x w)
    (hs : w ∈ tests u h K (r,q)) (a : ℝ≥0) :
    pushInc S x w (u+(h-a)) (u+h) (r,q) = 0 := by
  have hr' : R (full u h S x w) r ≤ K := by simpa [excluded] using hr
  have hq' : C (full u h S x w) q ≤ K := (Finset.mem_filter.mp hq).2
  obtain ⟨rise,hold⟩ := hs
  apply sub_eq_zero.mpr
  apply (S.regulates hx w).flat (r,q) _ _ (add_le_add_right tsub_le_self _)
  intro t ht
  have hut : u ≤ t := le_trans le_self_add ht.1.le
  have hst : u-1 ≤ t := le_trans tsub_le_self hut
  have nonneg := ((S.regulates hx w).inside (u-1)).1 (r,q)
  change 0 ≤ translate k (S.X (x,w) (u-1)) (r,q) at nonneg
  obtain ⟨hrb,hcb,_,hg⟩ := loads (S := S) (w := w) hx le_rfl hst ht.2 r q
  have hm := (abs_le.mp (he _ _ le_rfl hst ht.2 (r,q))).2
  have hd := (abs_le.mp (hold t ⟨hut,ht.2⟩)).1
  have hp := push_nonneg (S := S) (w := w) hx hst (r,q)
  dsimp only at rise hd
  exact ne_of_gt (by linarith [equation hx S w (u-1) t r q])

lemma excluded_small (hk : 0 < k) (hx : x ∈ relativeBody k k) {T : ℝ}
    (hg : G (full u h S x w) ≤ T) (hK : 0 < K) (ht : 10*T ≤ K) :
    10 * (excluded u h K S x w).card ≤ k := by
  let z := full u h S x w
  let E := excluded u h K S x w
  have hn (r : Fin k) : 0 ≤ R z r := div_nonneg
    (Finset.sum_nonneg fun _ _ => push_nonneg hx (le_trans tsub_le_self le_self_add) _) (by positivity)
  have hsum : (E.card : ℝ)*K ≤ k * G z := by
    calc
      _ = ∑ _r ∈ E, K := by simp
      _ ≤ ∑ r ∈ E, R z r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.le
      _ ≤ ∑ r, R z r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => hn r)
      _ = _ := by simp only [R,← Finset.sum_div,G,total]; field_simp
  have h : 10*(E.card : ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ hK
    change G z ≤ T at hg
    nlinarith [mul_le_mul_of_nonneg_left (show 10 * G z ≤ K by linarith) (Nat.cast_nonneg (α:=ℝ) k)]
  exact_mod_cast h

variable {b : Copy.Pair k} {a : ℝ≥0} {i : Fin k}

def badCells (i : Fin k) (u h : ℝ≥0) (S : NormalMap k k) (x : V k)
    (b : Copy.Pair k) (a : ℝ≥0) (ξ : ℝ) :=
  Finset.univ.filter fun c : Cell k =>
    ξ < |Copy.delta i u h S x h b c| ∨ ξ < |Copy.delta i u h S x (h-a) b c|

lemma reading_error (hx : x ∈ relativeBody k k) (he : accurate u h ξ b.1)
    (hξ : ξ ≤ K) (hK : 0 < K) {r q : Fin k}
    (hr : r ∉ excluded u h K S x b.1) (hq : q ∈ goodCols u h K S x b.1)
    (hs : b.1 ∈ tests u h K (r,q)) (hb : (r,q) ∉ badCells i u h S x b a ξ) :
    let z := pushInc S x b.1 (u+(h-a)) (u+h)
    |reading i u h S x a (r,q) b - (R z r + C z q - G z)| ≤ 3*ξ := by
  have hp := no_push hx he hξ hK hr hq hs a
  have hm := abs_le.mp (he (u+(h-a)) (u+h) (le_trans tsub_le_self le_self_add)
    (add_le_add_right tsub_le_self _) le_rfl (r,q))
  have hn := equation hx S b.1 (u+(h-a)) (u+h) r q
  rw [hp] at hn
  simp only [translate,PiLp.add_apply] at hn
  have h1 := abs_le.mp (le_of_not_gt (show ¬ ξ < |Copy.delta i u h S x h b (r,q)| from
    fun h1 => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h1⟩)))
  have h2 := abs_le.mp (le_of_not_gt (show ¬ ξ < |Copy.delta i u h S x (h-a) b (r,q)| from
    fun h2 => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h2⟩)))
  simp only [Copy.delta,PiLp.sub_apply] at h1 h2
  dsimp only [reading]
  rw [abs_le]
  constructor <;> linarith

lemma cell_count (hξ : 0 < ξ) (hc : ∀ t ≤ h, ‖Copy.delta i u h S x t b‖^2 ≤ Copy.threshold k) :
    ((badCells i u h S x b a ξ).card:ℝ) * ξ^2 ≤ 2 * Copy.threshold k := by
  let D := fun t => Copy.delta i u h S x t b
  let B := badCells i u h S x b a ξ
  calc
    _ = ∑ _c ∈ B, ξ^2 := by simp [B]
    _ ≤ ∑ c ∈ B, (‖D h c‖^2 + ‖D (h-a) c‖^2) := by
      apply Finset.sum_le_sum
      intro c hcb
      simp only [Real.norm_eq_abs]
      rcases (Finset.mem_filter.mp hcb).2 with h1|h2
      · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hξ.le h1.le _) (sq_nonneg _)
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ hξ.le h2.le _)
    _ ≤ ∑ c, (‖D h c‖^2 + ‖D (h-a) c‖^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← PiLp.norm_sq_eq_of_L2,← PiLp.norm_sq_eq_of_L2,two_mul]
      exact add_le_add (hc h le_rfl) (hc _ tsub_le_self)

def failures (B : Finset (Cell k)) (e : Cell k) :=
  Finset.univ.filter fun r => (r,e.1) ∈ B ∨ (r,e.2) ∈ B

theorem incidences (B : Finset (Cell k)) :
    (∑ e, (failures B e).card) ≤ 2*k*B.card := by
  let f (r j : Fin k) : ℕ := if (r,j) ∈ B then 1 else 0
  have hc : ∑ r, ∑ j, f r j = B.card := by
    rw [← Fintype.sum_prod_type (f := fun c : Cell k => if c ∈ B then 1 else 0)]
    simp
  simp only [failures,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ r, ∑ e : Cell k, (f r e.1 + f r e.2) := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun e _ => ?_
      unfold f
      split_ifs <;> grind
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
      simp only [hc]
      ring

def exceptions (B : Finset (Cell k)) (p : ℝ) :=
  Finset.univ.filter fun e => p * k ≤ 12 * (failures B e).card

lemma exception_count (B : Finset (Cell k)) {p : ℝ} (hk : 0 < k) :
    ((exceptions B p).card : ℝ) * p ≤ 24 * B.card := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
  have hl : ∑ e, ((failures B e).card : ℝ) ≤ 2 * k * B.card := by exact_mod_cast incidences B
  calc
    _ = ∑ _e ∈ exceptions B p, p * k := by simp; ring
    _ ≤ ∑ e ∈ exceptions B p, 12 * ((failures B e).card : ℝ) :=
      Finset.sum_le_sum fun _ he => (Finset.mem_filter.mp he).2
    _ ≤ ∑ e, 12 * ((failures B e).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

lemma proxy_abs (a : ℝ≥0) (e : Cell k) (b : Copy.Pair k) (hK : 0 ≤ K) :
    |proxy i u h K S x a e b| ≤ K := by
  unfold proxy clip
  split
  · simpa
  · exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma force_abs (hx : x ∈ relativeBody k k) {e : Cell k}
    (hgood : e ∈ goodCols u h K S x w ×ˢ goodCols u h K S x w) :
    |force u h S x w a e.1 - force u h S x w a e.2| ≤ K := by
  have hf (q) (hq : q ∈ goodCols u h K S x w) :
      0 ≤ force u h S x w a q ∧ force u h S x w a q ≤ K := by
    have H := loads (S := S) (w := w) (u := u) (h := h) hx
      (le_trans tsub_le_self le_self_add) (add_le_add_right (tsub_le_self (a := h) (b := a)) u)
      le_rfl q q
    exact ⟨H.2.2.1,H.2.1.trans (Finset.mem_filter.mp hq).2⟩
  obtain ⟨hj,hl⟩ := Finset.mem_product.mp hgood
  rw [abs_le]
  constructor <;> linarith [hf _ hj,hf _ hl]

def badPairs (i : Fin k) (u h : ℝ≥0) (K : ℝ) (S : NormalMap k k) (x : V k)
    (b : Copy.Pair k) (a : ℝ≥0) (ξ p : ℝ) :=
  Matching.exceptional (tests u h K) i (excluded u h K S x b.1) b.1 ∪
    exceptions (badCells i u h S x b a ξ) p

variable {p : ℝ}

theorem proxy_error (hx : x ∈ relativeBody k k) (he : accurate u h ξ b.1)
    (hξ : ξ ≤ K) (h0 : 0 < ξ) (hK : 0 < K)
    (hm : b.1 ∈ Matching.good (tests u h K) p i (Matching.size k)) {e : Cell k}
    (hg : e ∈ goodCols u h K S x b.1 ×ˢ goodCols u h K S x b.1)
    (hb : e ∉ badPairs i u h K S x b a ξ p) :
    |proxy i u h K S x a e b - (force u h S x b.1 a e.1 - force u h S x b.1 a e.2)| ≤ 6*ξ := by
  by_cases hd : e.1 = e.2
  · simp [proxy,hd,h0.le]
  let s := rows i u h K e b.1
  let E := excluded u h K S x b.1
  let B := badCells i u h S x b a ξ
  let F := failures B e
  have h1 : 3*(s ∩ E).card < s.card := by
    apply lt_of_not_ge
    intro hh
    exact hb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hh⟩))
  have h2 : 6 * F.card < s.card := by
    by_contra! hn
    have hle : (s.card:ℝ) ≤ 6 * F.card := by exact_mod_cast hn
    have hlo : p * k / 2 ≤ (s.card:ℝ) := hm.1 e hd
    have hbad : p*k ≤ 12 * (F.card:ℝ) := by linarith
    exact hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩))
  let t := (s \ E) \ F
  have ht : t ∈ majority s := by
    refine mem_majority.mpr ⟨Finset.sdiff_subset.trans Finset.sdiff_subset,?_⟩
    have := Finset.le_card_sdiff F (s \ E)
    unfold t
    have H := Finset.card_sdiff_add_card_inter (s := s) (t := E)
    omega
  rw [proxy,ite_eq_right hd]
  refine (clip_bound (force_abs hx hg)).trans (median_bound ht ?_)
  intro r hr
  obtain ⟨hr,hf⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hr,hE⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hj,hl⟩ := (Finset.mem_filter.mp hr).2
  have hb' : (r,e.1) ∉ B ∧ (r,e.2) ∉ B := by simpa [F, failures] using hf
  obtain ⟨gj,gl⟩ := Finset.mem_product.mp hg
  have hA := abs_le.mp (reading_error hx he hξ hK hE gj hj hb'.1)
  have hB := abs_le.mp (reading_error hx he hξ hK hE gl hl hb'.2)
  unfold force
  rw [abs_le]
  constructor <;> linarith

def tol (k : ℕ) := (k:ℝ) ^ (-1/10:ℝ)
def rate (K p : ℝ) (k : ℕ) :=
  6 * tol k + 2*K*(8+48/p) * (k:ℝ)^(-3/10:ℝ)

lemma tol_pos (hk : 0 < k) : 0 < tol k := by unfold tol; positivity

lemma cells_scale (hk : 0 < k) (hc : ∀ t ≤ h, ‖Copy.delta i u h S x t b‖^2 ≤ Copy.threshold k) :
    ((badCells i u h S x b a (tol k)).card:ℝ) ≤ 2 * (k:ℝ)^(17/10:ℝ) := by
  apply le_of_mul_le_mul_right _ (pow_pos (tol_pos hk) 2)
  refine (cell_count (tol_pos hk) hc).trans_eq ?_
  rw [mul_assoc,tol, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
  norm_num [Copy.threshold]

lemma incidence_scale (hk : 0 < k) (hc : ∀ t ≤ h, ‖Copy.delta i u h S x t b‖^2 ≤ Copy.threshold k) :
    ((∑ e, (failures (badCells i u h S x b a (tol k)) e).card : ℕ) : ℝ) ≤
      4 * (k:ℝ)^(27/10:ℝ) := by
  refine (Nat.cast_le.mpr (incidences _)).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (cells_scale hk hc) (by positivity : 0 ≤ 2*(k:ℝ))).trans_eq ?_
  rw [show (27/10:ℝ) = 17/10+1 by norm_num, Real.rpow_add_one (by positivity)]
  ring

lemma badPairs_count (hk : 0 < k) (hx : x ∈ relativeBody k k) {T : ℝ}
    (hg : G (full u h S x b.1) ≤ T) (hK : 0 < K) (ht : 10*T ≤ K) (hp : 0 < p)
    (hm : b.1 ∈ Matching.good (tests u h K) p i (Matching.size k))
    (hc : ∀ t ≤ h, ‖Copy.delta i u h S x t b‖^2 ≤ Copy.threshold k) :
    ((badPairs i u h K S x b a (tol k) p).card : ℝ) ≤ (8+48/p) * (k:ℝ)^(17/10:ℝ) := by
  let B := badCells i u h S x b a (tol k)
  have hr : (k:ℝ) ^ (3/2:ℝ) ≤ (k:ℝ)^(17/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
  have h1 := hm.2 _ (excluded_small hk hx hg hK ht)
  have h2 : ((exceptions B p).card:ℝ) ≤ 48/p * (k:ℝ)^(17/10:ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    have hl : (B.card:ℝ) ≤ 2 * (k:ℝ)^(17/10:ℝ) := cells_scale hk hc
    have he := exception_count B (p := p) hk
    rw [mul_right_comm (48/p),div_mul_cancel₀ _ hp.ne']
    linarith
  have hs : Real.sqrt k * (k:ℝ) = (k:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one (by positivity)]
    norm_num
  unfold badPairs
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add,add_mul]
  refine add_le_add ?_ h2
  have hl := Matching.size_bound hk
  rw [mul_assoc (8:ℝ),hs] at hl
  exact (Nat.cast_le.mpr h1.le).trans (hl.trans (by gcongr))

def meanError (i : Fin k) (u h : ℝ≥0) (K : ℝ) (S : NormalMap k k) (x : V k)
    (b : Copy.Pair k) (a : ℝ≥0) :=
  (∑ e ∈ goodCols u h K S x b.1 ×ˢ goodCols u h K S x b.1,
    |proxy i u h K S x a e b - (force u h S x b.1 a e.1 - force u h S x b.1 a e.2)|) / (k:ℝ)^2

theorem mean_bound (hk : 0 < k) (hx : x ∈ relativeBody k k) {T : ℝ}
    (hg : G (full u h S x b.1) ≤ T) (hK : 0 < K) (ht : 10*T ≤ K) (hp : 0 < p)
    (hm : b.1 ∈ Matching.good (tests u h K) p i (Matching.size k))
    (hc : ∀ t ≤ h, ‖Copy.delta i u h S x t b‖^2 ≤ Copy.threshold k)
    (he : accurate u h (tol k) b.1) (hξ : tol k ≤ K) (a : ℝ≥0) :
    meanError i u h K S x b a ≤ rate K p k := by
  let A := goodCols u h K S x b.1 ×ˢ goodCols u h K S x b.1
  let B := badPairs i u h K S x b a (tol k) p
  let f := fun e : Cell k => |proxy i u h K S x a e b -
    (force u h S x b.1 a e.1 - force u h S x b.1 a e.2)|
  have h0 := tol_pos hk
  have h1 : ∑ e ∈ A, f e ≤ ∑ e ∈ A, (6*tol k + if e ∈ B then 2*K else 0) := by
    refine Finset.sum_le_sum fun e he' => ?_
    split
    · exact (abs_sub _ _).trans ((add_le_add (proxy_abs _ _ _ hK.le)
        (force_abs hx he')).trans (by linarith))
    · rename_i hb
      rw [add_zero]
      exact proxy_error hx he hξ h0 hK hm he' hb
  have h2 : (A.card:ℝ) ≤ (k:ℝ)^2 := by
    have hh := Finset.card_le_univ A
    simp only [Fintype.card_prod,Fintype.card_fin] at hh
    rw [sq]; exact_mod_cast hh
  have h3 : ((A.filter fun e => e ∈ B).card:ℝ) ≤ (8+48/p)*(k:ℝ)^(17/10:ℝ) := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (t := B) ?_)).trans
      (badPairs_count hk hx hg hK ht hp hm hc)
    exact fun _ h => (Finset.mem_filter.mp h).2
  change (∑ e ∈ A, f e) / _ ≤ _
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 6*tol k))
    (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2*K))).trans_eq ?_
  have hpow : (k:ℝ)^(-3/10:ℝ) * (k:ℝ)^2 = (k:ℝ)^(17/10:ℝ) := by
    rw [show (k:ℝ)^2 = (k:ℝ)^(2:ℝ) by simp,← Real.rpow_add (by positivity)]
    norm_num
  unfold rate
  rw [add_mul (6 * tol k), mul_assoc (2*K*(8+48/p)), hpow]
  ring

lemma tol_limit : Tendsto tol atTop (𝓝 0) := by
  unfold tol
  simpa only [Function.comp_def,neg_div] using
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10)).comp tendsto_natCast_atTop_atTop

theorem rate_limit (K p : ℝ) : Tendsto (rate K p) atTop (𝓝 0) := by
  have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold rate
  simpa only [Function.comp_def,neg_div,mul_zero,add_zero] using
    (tol_limit.const_mul 6).add (hl.const_mul (2*K*(8+48/p)))

variable {μ : Measure (Driver k)}

private lemma shifted_raw (ha : RawBM μ (fun t w => w t)) (s : ℝ≥0) :
    RawBM μ (fun t w => w (s+t) - w s) := by
  constructor
  · intro c
    have hs := (ha.standard c).shift (s*2)
    simpa [add_div] using hs
  · exact ha.indep.comp (fun _ f t => f (s+t) - f s) (by intro c; fun_prop)

def decay (h : ℝ≥0) := 1 / (32 * ((h:ℝ)+1))

theorem projection_tail (hk : 0 < k) (ha : RawBM μ (fun t w => w t)) (hu : 1 ≤ u)
    (h : ℝ≥0) :
    μ {w | ¬ accurate u h (tol k) w} ≤ ENNReal.ofReal
      (2 * (k:ℝ)^2 * Real.exp (-decay h * (k:ℝ)^(4/5:ℝ))) := by
  let θ := tol k * k / (8 * ((h:ℝ)+1))
  have ht := tol_pos hk
  have hθ : 0 < θ := by positivity
  have hb := (shifted_raw ha (u-1)).error_window_le (gaussianMaximalInput μ) (h+1) hθ (tol k/2)
  have he : -θ * (tol k/2 - θ * (2 / k) * ((h+1:ℝ≥0):ℝ)) =
      -decay h * (k:ℝ)^(4/5:ℝ) := by
    have hpow : tol k ^ 2 * k = (k:ℝ)^(4/5:ℝ) := by
      rw [tol, ← Real.rpow_mul_natCast (by positivity),← Real.rpow_add_one (by positivity)]
      norm_num
    rw [← hpow,NNReal.coe_add,NNReal.coe_one]
    unfold θ decay
    field_simp
    ring
  rw [he] at hb
  refine (measure_mono ?_).trans hb
  intro w hw
  by_contra hn
  apply hw
  intro s t hs hst ht c
  have bound (r : ℝ≥0) (hr : u-1 ≤ r) (hr' : r ≤ u+h) :
      |w r c - w (u-1) c - «Π» k (w r - w (u-1)) c| ≤ tol k / 2 := by
    have hl : r - (u-1) ≤ h+1 := by
      rw [tsub_le_iff_right]
      exact hr'.trans_eq (by rw [add_assoc,add_tsub_cancel_of_le hu,add_comm])
    have hle := le_of_not_gt (fun hbad => hn ⟨c,r-(u-1),hl,hbad⟩)
    simpa only [projectedNoise,add_tsub_cancel_of_le hr,PiLp.sub_apply] using hle
  have h1 := abs_le.mp (bound s hs (hst.trans ht))
  have h2 := abs_le.mp (bound t (hs.trans hst) ht)
  simp only [map_sub,PiLp.sub_apply] at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith

theorem family_proxy_meas [IsProbabilityMeasure μ] {J : Type*} [Fintype J]
    (j : J) (i : Fin k) (u h : ℝ≥0) (K : ℝ) (S : NormalMap k k) (x : V k)
    (a : ℝ≥0) (e : Cell k) :
    Measurable[Copy.familyInfo i u h μ j] (proxy i u h K S x a e ∘ Copy.select j) := by
  have mp : @Measurable _ _ (Copy.familyInfo i u h μ j) (Copy.info i u h μ) (Copy.select j) := by
    rintro s ⟨t, ⟨v,hv,rfl⟩,he⟩
    exact ⟨_, ⟨v,hv,rfl⟩, (Copy.select_preserving j).quasiMeasurePreserving.preimage_ae_eq he⟩
  exact (proxy_meas i u h K S x μ a e).comp mp

section Uniform
variable {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (A : (n : ℕ) → Start n → NormalMap n n) (y : (n : ℕ) → Start n → V n)
    (r : (n : ℕ) → J n → Fin n) (v : (n : ℕ) → J n → ℝ≥0)

private lemma lift_first (E : (n : ℕ) → Start n → Set (Driver n)) (he : HighProb P E) :
    HighProb (fun n z => Copy.sampleLaw (P n z) (J n))
      (fun n z => {w | w.1 ∈ E n z}) := by
  intro ε hε
  filter_upwards [he ε hε] with n hn z
  have mp : MeasurePreserving Prod.fst (Copy.sampleLaw (P n z) (J n)) (P n z) :=
    measurePreserving_fst
  exact (mp.measure_preimage_le (E n z)ᶜ).trans (hn z)

omit [∀ n z, IsProbabilityMeasure (P n z)] in
theorem projection_uniform (h : ℝ≥0)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    (hu : ∀ n j, 1 ≤ v n j)
    {D : ℝ} (hd : 0 ≤ D)
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (n : ℝ)^2) :
    HighProb P (fun n _ => {w | ∀ j, accurate (v n j) h (tol n) w}) := by
  have hp : 0 < decay h := by unfold decay; positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (decay h) hp).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  let f := fun n : ℕ => D * (n:ℝ)^2 *
    (2 * (n:ℝ)^2 * Real.exp (-decay h * (n:ℝ)^(4/5:ℝ)))
  have hf : Tendsto f atTop (𝓝 0) := by
    have h0 := ht.const_mul (2*D)
    rw [mul_zero] at h0
    refine h0.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,f,← Real.rpow_mul (Nat.cast_nonneg n)]
    rw [show (4/5:ℝ)*5 = 4 by norm_num,show (n:ℝ)^(4:ℝ) = (n:ℝ)^4 by norm_cast]
    ring
  have hl : Tendsto (fun n => ENNReal.ofReal (f n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hf
  intro ε hε
  filter_upwards [card, eventually_gt_atTop 0, hl.eventually (gt_mem_nhds hε)] with n hn hn0 he z
  let B (j : J n) := {w : Driver n | ¬ accurate (v n j) h (tol n) w}
  refine le_trans ?_ he.le
  refine (measure_mono (t := ⋃ j, B j) ?_).trans ((measure_iUnion_fintype_le _ B).trans
    ((Finset.sum_le_sum fun j _ => projection_tail hn0 (noise n z) (hu n j) h).trans ?_))
  · simp [B, subset_def]
  · unfold f
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * (n:ℝ)^2)]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, ENNReal.ofReal_natCast] using mul_le_mul_left (ENNReal.ofReal_le_ofReal hn)
      (ENNReal.ofReal (2 * (n:ℝ)^2 * Real.exp (-decay h * (n:ℝ)^(4/5:ℝ))))

private theorem matching_uniform (h : ℝ≥0) (hk : 0 < K)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    (hu : ∀ n j, 1 ≤ v n j) {D : ℝ}
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (n : ℝ)^2) :
    ∃ p : ℝ, 0 < p ∧ HighProb P (fun n _ => ⋂ j,
      Matching.good (tests (v n j) h K) p (r n j) (Matching.size n)) :=
  Matching.matching_brownian P (fun _ _ t w => w t) r v noise
    (by intros; fun_prop) (fun n _ c t =>
      (show Continuous (fun w : Driver n => w t c) by fun_prop).measurable) hu h hk card

set_option maxHeartbeats 250000 in
/-- The same event certifies every lag. Selection never uses the good-column set. -/
theorem medianMeanError {T K : ℝ} (hT : 0 < T) (hK : 10*T < K) (hh : 0 < h)
    (init : ∀ᶠ n in atTop, ∀ z, y n z ∈ relativeBody n n)
    (noise : ∀ n z, RawBM (P n z) (fun t w => w t))
    (hu : ∀ n j, 1 ≤ v n j)
    {D : ℝ} (hd : 0 ≤ D)
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (n : ℝ)^2) :
    ∃ p : ℝ, 0 < p ∧ Tendsto (rate K p) atTop (𝓝 0) ∧
      HighProb (fun n z => Copy.sampleLaw (P n z) (J n))
        (fun n z => {w | ∀ j, G (full (v n j) h (A n z) (y n z) w.1) ≤ T →
          ∀ a : ℝ≥0, meanError (r n j) (v n j) h K (A n z) (y n z) (Copy.select j w) a
            ≤ rate K p n}) := by
  have hk : 0 < K := by linarith
  obtain ⟨p,hp,hm⟩ := matching_uniform P r v h hk noise hu card
  have hc := Copy.allCopiesClose h P A y r v hh hd card init (Eventually.of_forall noise)
  have he := projection_uniform P v h noise hu hd card
  have hw := highProb_inter hc (lift_first (J := J) P _ (highProb_inter hm he))
  refine ⟨p,hp,rate_limit _ _,?_⟩
  intro ε hε
  filter_upwards [hw ε hε,init,eventually_gt_atTop 0,tol_limit.eventually (gt_mem_nhds hk)]
    with n hn hx hn0 hξ z
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hn z)
  intro w hw' j hg a
  have hmatch := mem_iInter.mp hw'.2.1 j
  exact mean_bound (i := r n j) (u := v n j) (h := h) (S := A n z) (x := y n z)
    (b := Copy.select j w) hn0 (hx z) hg hk hK.le hp hmatch (hw'.1 j) (hw'.2.2 j) hξ.le a

end Uniform
end BirkhoffMix.Median
