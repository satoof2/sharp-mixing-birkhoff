module
public import BirkhoffMix.Ito
public import BirkhoffMix.Grid
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import all BirkhoffMix.Uniform

@[expose] public section
noncomputable section
namespace BirkhoffMix.Global
open Reflection MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology ProbabilityTheory
variable {k : ℕ} {F : Finset ℝ≥0}

def inc (U : ℝ≥0 → E k) (v a : ℝ≥0) := U v - U (v-a)

def penalty (l : E k) (p : Cell k) :=
  rowSum l p.1 / k + colSum l p.2 / k - meanPush l

def peak (F : Finset ℝ≥0) (X : ℝ≥0 → ℝ) :=
  if h : F.Nonempty then F.sup' h X else 0

lemma le_peak {a : ℝ≥0} (ha : a ∈ F) (X : ℝ≥0 → ℝ) : X a ≤ peak F X := by
  rw [peak, dite_eq_left (show F.Nonempty from ⟨a,ha⟩)]
  exact Finset.le_sup' X ha

lemma peak_le (hne : F.Nonempty) {X : ℝ≥0 → ℝ} {b : ℝ}
    (h : ∀ a ∈ F, X a ≤ b) : peak F X ≤ b := by
  rw [peak, dite_eq_left hne, Finset.sup'_le_iff]
  exact h

def D (F : Finset ℝ≥0) (A L : ℝ≥0 → E k) (v : ℝ≥0) (p : Cell k) :=
  peak F fun a => «Π» k (inc A v a) p - penalty (inc L v a) p

lemma sum_penalty (hk : 0 < k) (l : E k) :
    ∑ p, penalty l p = (k : ℝ)^2 * meanPush l := by
  have hn : (k : ℝ) ≠ 0 := by positivity
  have he : (∑ p, l p) = total l := Fintype.sum_prod_type _
  simp only [penalty, Fintype.sum_prod_type, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum, sum_colSum, meanPush, he]
  rw [show Fintype.card (Cell k) = k*k by simp [Cell], Nat.cast_mul]
  unfold total
  field_simp
  ring

/-- The earlier entry and the cell's own push increment are nonnegative. -/
theorem basic {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k}
    {Z L : Driver k → ℝ → E k} (h : ReflectedRealization k P μ z Z L) :
    ∀ᵐ w ∂μ, ∀ (v a : ℝ≥0) (p : Cell k),
      «Π» k (inc (fun t => w t) v a) p -
        penalty (inc (fun t => L w t) v a) p ≤ Z w v p := by
  filter_upwards [h.equation] with w hw
  intro v a p
  let l := inc (fun t => L w t) v a
  have hl : 0 ≤ l p := sub_nonneg.mpr ((h.pushes w).mono p
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr tsub_le_self))
  have hy := (h.inside w (v-a : ℝ≥0)).1 p
  have he : «Π» k l p = l p - penalty l p := by
    rw [proj_apply l p.1 p.2, penalty, meanPush, Fintype.sum_prod_type]
    unfold total rowSum
    ring
  have e : Z w v = Z w (v-a : ℝ≥0) + «Π» k (inc (fun t => w t) v a) + «Π» k l := by
    rw [hw, hw]
    unfold l inc
    simp only [map_sub]
    abel
  rw [e, PiLp.add_apply, PiLp.add_apply, he]
  change _ - penalty l p ≤ _
  linarith

theorem D_bounds {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k}
    {Z L : Driver k → ℝ → E k} (h : ReflectedRealization k P μ z Z L) (h0 : 0 ∈ F) :
    ∀ᵐ w ∂μ, ∀ (v : ℝ≥0) (p : Cell k),
      D F (fun t => w t) (fun t => L w t) v p ∈ Icc 0 (Z w v p) := by
  filter_upwards [basic h] with w hw
  intro v p
  refine ⟨?_, peak_le ⟨0,h0⟩ fun a _ => hw v a p⟩
  unfold D
  refine le_trans ?_ (le_peak h0 _)
  simp [inc, penalty, meanPush, rowSum, colSum]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def shifted (B : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0) (u : ℝ≥0 → ℝ) (ω : Ω) :=
  peak F fun a => B (a*2) ω - u a

lemma integrable_shifted (h : IsBrownianReal B μ) (u : ℝ≥0 → ℝ) :
    Integrable (shifted B F u) μ := by
  have := h.isGaussianProcess.isProbabilityMeasure
  induction F using Finset.induction_on with
  | empty => exact integrable_const 0
  | @insert a s _ ih =>
    have hi := (h.integrable_eval (a*2)).sub (integrable_const (u a))
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [show shifted B (insert a ∅) u = (fun ω => B (a*2) ω - u a) by ext; simp [shifted, peak]]
      exact hi
    have he : shifted B (insert a s) u =
        (fun ω => B (a*2) ω - u a) ⊔ shifted B s u := by
      ext ω
      simp [shifted, peak, hs, Finset.sup'_insert]
    rw [he]
    exact hi.sup ih

/-- A supporting affine functional from the maximizer of a fresh scalar path. -/
theorem shifted_lower (h : IsBrownianReal B μ) (c : ℝ) (hne : F.Nonempty) (u : ℝ≥0 → ℝ) :
    gridGain μ B c F + c * gridLength μ B c F -
      ∑ a ∈ F, μ.real (gridWin B c F a) * u a ≤ ∫ ω, shifted B F u ω ∂μ := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let T := fun a : ℝ≥0 => (gridWin B c F a).indicator (fun _ => c*a - u a)
  have hi (a) : Integrable (T a) μ :=
    (integrable_const _).indicator₀ (gridWin_nullMeasurable h c F a)
  have hj : Integrable (fun ω => ∑ a ∈ F, T a ω) μ :=
    integrable_finsetSum _ (fun a _ => hi a)
  have I : (∫ ω, gridMax B c F ω + ∑ a ∈ F, T a ω ∂μ) ≤ ∫ ω, shifted B F u ω ∂μ := by
    refine integral_mono_ae ((integrable_gridMax h c F).add hj) (integrable_shifted h u) ?_
    filter_upwards [gridWin_unique h c hne] with ω hw
    let b := gridChoice B c F hne ω
    obtain ⟨hb,hm⟩ := gridChoice_spec B c hne ω
    change gridMax B c F ω + ∑ a ∈ F, T a ω ≤ _
    rw [Finset.sum_eq_single_of_mem b hb (fun a ha hab => indicator_of_notMem
      (mt (hw a ha).mp hab) _), indicator_of_mem (show ω ∈ gridWin B c F b from hm)]
    have hg : gridMax B c F ω ≤ gridScore B c b ω :=
      peak_le hne (X := fun a => gridScore B c a ω) hm
    refine le_trans ?_ (le_peak hb (fun a => B (a*2) ω - u a))
    unfold gridScore at hg
    change _ ≤ B (b*2) ω - u b
    linarith
  rw [integral_add (integrable_gridMax h c F) hj, integral_finsetSum _ (fun a _ => hi a)] at I
  refine le_trans (le_of_eq ?_) I
  unfold gridGain gridLength
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  unfold T
  rw [integral_indicator₀ (gridWin_nullMeasurable h c F a), setIntegral_const, smul_eq_mul]
  ring

def target (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0)
    (c : ℝ) (l : ℝ≥0 → E k) :=
  gridGain μ B c F + c * gridLength μ B c F -
    ∑ a ∈ F, μ.real (gridWin B c F a) * meanPush (l a)

def expected (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0)
    (u : Cell k → ℝ≥0 → ℝ) :=
  (∑ p, ∫ ω, shifted B F (u p) ω ∂μ) / (k : ℝ)^2

lemma card_cells (k : ℕ) : (Fintype.card (Cell k) : ℝ) = (k : ℝ)^2 := by
  simp [Cell, sq]

lemma expected_lower (h : IsBrownianReal B μ) (c : ℝ) (hne : F.Nonempty)
    (hk : 0 < k) (l : ℝ≥0 → E k) (u : Cell k → ℝ≥0 → ℝ)
    (hu : ∀ p, ∀ a ∈ F, u p a ≤ penalty (l a) p) :
    target μ B F c l ≤ expected μ B F u := by
  rw [expected, le_div_iff₀ (by positivity), mul_comm]
  have E : (k : ℝ)^2 * target μ B F c l =
      ∑ p : Cell k, (gridGain μ B c F + c * gridLength μ B c F -
        ∑ a ∈ F, μ.real (gridWin B c F a) * penalty (l a) p) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_cells, Finset.sum_comm, target, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, sum_penalty hk]
    ring
  rw [E]
  refine Finset.sum_le_sum fun p _ => le_trans (sub_le_sub_left ?_ _) (shifted_lower h c hne (u p))
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hu p a ha) measureReal_nonneg

abbrev Param (k : ℕ) := Option (Fin k ⊕ Fin k)
abbrev Net (k : ℕ) (F : Finset ℝ≥0) := (Param k × ↥F) → Fin (5*k^3+1)

def decode (m : Net k F) (p : Cell k) (a : ℝ≥0) : ℝ :=
  if ha : a ∈ F then
    ((m (some (.inl p.1),⟨a,ha⟩) : ℕ) : ℝ) / k +
    ((m (some (.inr p.2),⟨a,ha⟩) : ℕ) : ℝ) / k -
    (((m (none,⟨a,ha⟩) : ℕ) : ℝ) + 1) / k
  else 0

lemma net_card (k : ℕ) (F : Finset ℝ≥0) :
    Fintype.card (Net k F) = (5*k^3+1)^((2*k+1)*F.card) := by
  simp [Net, Param, two_mul]

def corrections (l : E k) : Param k → ℝ
  | none => meanPush l
  | some (.inl i) => rowSum l i / k
  | some (.inr j) => colSum l j / k

lemma mesh (hk : 0 < k) (l : ℝ≥0 → E k)
    (hb : ∀ a ∈ F, ∀ i, corrections (l a) i ∈ Icc 0 (5*(k : ℝ)^2)) :
    ∃ m : Net k F, ∀ p, ∀ a ∈ F, decode m p a ≤ penalty (l a) p ∧
      penalty (l a) p ≤ decode m p a + 3 / k := by
  have hp : 0 < (k : ℝ) := by positivity
  let r := fun q : Param k × ↥F => corrections (l q.2) q.1
  have hr (q) : ⌊r q * k⌋₊ < 5*k^3+1 := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    push_cast
    calc
      _ ≤ 5*(k : ℝ)^2 * k := mul_le_mul_of_nonneg_right (hb _ q.2.prop q.1).2 hp.le
      _ = _ := by ring
  let m : Net k F := fun q => ⟨_,hr q⟩
  refine ⟨m, fun p a ha => ?_⟩
  have b (i : Param k) :
      ((m (i,⟨a,ha⟩) : ℕ) : ℝ) ≤ corrections (l a) i * k ∧
      corrections (l a) i * k < ((m (i,⟨a,ha⟩) : ℕ) : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (hb a ha i).1 hp.le), Nat.lt_floor_add_one _⟩
  have br := b (some (.inl p.1))
  have bc := b (some (.inr p.2))
  have bg := b none
  simp only [corrections] at br bc bg
  rw [decode, dite_eq_left ha, penalty]
  field_simp at br bc bg ⊢
  constructor <;> linarith


lemma box (hk : 0 < k) {l : E k} (hl : ∀ p, 0 ≤ l p) (hg : meanPush l ≤ 5*k)
    (i : Param k) : corrections l i ∈ Icc 0 (5*(k : ℝ)^2) := by
  have hp : 0 < (k : ℝ) := by positivity
  have hr (i) : 0 ≤ rowSum l i := Finset.sum_nonneg fun _ _ => hl _
  have hc (i) : 0 ≤ colSum l i := Finset.sum_nonneg fun _ _ => hl _
  have ht : total l ≤ 5 * k * (k : ℝ)^2 := by
    rw [meanPush, div_le_iff₀ (by positivity), Fintype.sum_prod_type] at hg
    exact hg
  have b {x : ℝ} (hx : 0 ≤ x) (he : x ≤ total l) : x/k ∈ Icc 0 (5*(k : ℝ)^2) :=
    ⟨div_nonneg hx hp.le, (div_le_iff₀ hp).mpr ((he.trans ht).trans_eq (by ring))⟩
  rcases i with _ | (i | j)
  · exact ⟨div_nonneg (Finset.sum_nonneg (fun p _ => hl p)) (sq_nonneg _),
      hg.trans (by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                   nlinarith)⟩
  · exact b (hr i) (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i))
  · exact b (hc j) (by rw [← sum_colSum]; exact Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ j))

def rawAvg (F : Finset ℝ≥0) (A : ℝ≥0 → E k) (v : ℝ≥0) (u : Cell k → ℝ≥0 → ℝ) :=
  (∑ p, peak F fun a => inc A v a p - u p a) / (k : ℝ)^2

def AllGridLower (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (F V : Finset ℝ≥0)
    (c ε : ℝ) (A L : ℝ≥0 → E k) : Prop :=
  ∀ v ∈ V, target μ B F c (inc L v) ≤ (∑ p, D F A L v p) / (k : ℝ)^2 + ε

/-- Only now do we substitute the random corrections. -/
theorem substitute (h : IsBrownianReal B μ) (hne : F.Nonempty) (hk : 0 < k)
    {A L : ℝ≥0 → E k} {V : Finset ℝ≥0} {δ ε : ℝ} (c : ℝ)
    (he : δ + δ + 3 / k ≤ ε)
    (hl : ∀ v ∈ V, ∀ a ∈ F, (∀ p, 0 ≤ inc L v a p) ∧ meanPush (inc L v a) ≤ 5*k)
    (hp : ∀ v ∈ V, ∀ a ∈ F, ∀ p, inc A v a p - «Π» k (inc A v a) p ≤ δ)
    (hw : ∀ v ∈ V, ∀ m : Net k F, expected μ B F (decode m) ≤ rawAvg F A v (decode m) + δ) :
    AllGridLower μ B F V c ε A L := by
  intro v hv
  obtain ⟨m,hm⟩ := mesh hk (inc L v) fun a ha => box hk (hl v hv a ha).1 (hl v hv a ha).2
  refine (expected_lower h c hne hk _ _ (fun p a ha => (hm p a ha).1)).trans
    ((hw v hv m).trans ?_)
  have hs : rawAvg F A v (decode m) ≤ (∑ p, D F A L v p) / (k : ℝ)^2 + (δ + 3/k) := by
    rw [rawAvg, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    have hc : (δ + 3/(k : ℝ)) * (k : ℝ)^2 = ∑ _p : Cell k, (δ + 3/(k : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cells, mul_comm]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => peak_le hne fun a ha => ?_
    have hD : «Π» k (inc A v a) p - penalty (inc L v a) p ≤ D F A L v p :=
      le_peak ha (fun b => «Π» k (inc A v b) p - penalty (inc L v b) p)
    linarith [(hm p a ha).2, hp v hv a ha p]
  linarith


lemma shift_raw {A : ℝ≥0 → Ω → E k} (h : RawBM μ A) (s : ℝ≥0) :
    RawBM μ (fun t ω => A (s+t) ω - A s ω) where
  standard p := by
    simpa [add_div] using (h.standard p).shift (s*2)
  indep := h.indep.comp (fun _ f t => f (s+t) - f s) (by intro i; fun_prop)

lemma proj_tail {A : ℝ≥0 → Ω → E k} (h : RawBM μ A) (hk : 0 < k)
    {δ : ℝ} (hd : 0 < δ) (v a T : ℝ≥0) (ha : a ≤ T) :
    μ {ω | ∃ p, δ < inc (fun t => A t ω) v a p - «Π» k (inc (fun t => A t ω) v a) p} ≤
      ENNReal.ofReal (2 * (k : ℝ)^2 * exp (-(δ^2 / (8 * ((T : ℝ) + 1))) * k)) := by
  have hk₀ : 0 < (k : ℝ) := by positivity
  let θ := (k : ℝ) * δ / (4 * ((T : ℝ) + 1))
  have hθ : 0 < θ := by positivity
  have hcoef : θ * (2 / (k : ℝ)) * (T : ℝ) ≤ δ / 2 := by
    have hT : 0 ≤ (T : ℝ) := T.coe_nonneg
    dsimp [θ]
    field_simp
    nlinarith
  have hexp : -θ * (δ - θ * (2 / k) * (T : ℝ)) ≤ -(δ^2 / (8 * ((T : ℝ) + 1))) * k := by
    calc
      _ ≤ -θ * (δ / 2) := mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hθ.le)
      _ = _ := by dsimp [θ]; field_simp; ring
  refine (measure_mono ?_).trans (((shift_raw h (v-a)).error_window_le
    (gaussianMaximalInput μ) T hθ δ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by positivity))))
  rintro ω ⟨p,hp⟩
  refine ⟨p,v-(v-a),le_trans tsub_tsub_le ha,?_⟩
  simp only [projectedNoise, add_tsub_cancel_of_le (show v-a ≤ v from tsub_le_self)]
  exact hp.trans_le (le_abs_self _)

lemma union_bound {ι : Type*} [Fintype ι] (E : ι → Set Ω) (b : ℝ)
    (h : ∀ i, μ (E i) ≤ ENNReal.ofReal b) :
    μ (⋃ i, E i) ≤ ENNReal.ofReal (Fintype.card ι * b) := by
  refine (measure_iUnion_fintype_le μ E).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

lemma exp_poly (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => (k : ℝ)^n * exp (-b*k)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n b hb).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

/-- For a fixed error tolerance the Gaussian exponent is quadratic. -/
lemma mesh_limit (F : Finset ℝ≥0) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => (k : ℝ) * Fintype.card (Net k F) * exp (-b * (k : ℝ)^2))
      atTop (𝓝 0) := by
  let d := b / (6 * (F.card + 1 : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have he : ∀ᶠ k : ℕ in atTop, 5*(k : ℝ)^3+1 ≤ exp (d*k) := by
    have hlim := (exp_poly 3 hd).const_mul (6 : ℝ)
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with k h hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hl : 1 ≤ (k : ℝ)^3 := one_le_pow₀ hk'
    rw [neg_mul, exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)] at h
    linarith
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_
    (show Tendsto (fun k : ℕ => (k : ℝ) * exp (-(b/2)*k)) atTop (𝓝 0) by
      simpa using exp_poly 1 (show 0 < b/2 by positivity))
  filter_upwards [he, eventually_ge_atTop 1] with k h hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [net_card, Nat.cast_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show ((5*k^3+1 : ℕ) : ℝ) ≤ exp (d*k) by push_cast; exact h) _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  push_cast
  have h₁ : (2*(k : ℝ)+1)*F.card ≤ 3*k*(F.card+1 : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) F.card]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ d*k by positivity)
  have h₃ : 3*k*(F.card+1 : ℝ)*(d*k) = b/2*(k : ℝ)^2 := by
    unfold d
    field_simp
    ring
  nlinarith [mul_nonneg hb.le (show 0 ≤ (k : ℝ)^2-k by nlinarith)]


section Uniform
variable {S : ℕ → Type*} {P : (k : ℕ) → S k → HeatKernel k}
  {ν : (k : ℕ) → S k → Measure (Driver k)}
  {z : (k : ℕ) → S k → E k}
  {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}
  {V : ℕ → Finset ℝ≥0} {C : ℝ}

private lemma grid_union {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    {E : (k : ℕ) → S k → ι k → Set (Driver k)} {b : ℕ → ℝ}
    (hl : Tendsto (fun k => (Fintype.card (ι k) : ℝ) * b k) atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, ∀ x i, ν k x (E k x i)ᶜ ≤ ENNReal.ofReal (b k)) :
    HighProb ν (fun k x => {w | ∀ i, w ∈ E k x i}) := by
  intro ε hε
  have ht := ENNReal.tendsto_ofReal hl
  rw [ENNReal.ofReal_zero] at ht
  filter_upwards [h, ht.eventually (gt_mem_nhds hε)] with k hk ht x
  refine (measure_mono ?_).trans ((union_bound (fun i => (E k x i)ᶜ) _ (hk x)).trans ht.le)
  intro w hw
  simpa using hw

theorem projection_grid (h : ∀ k x, RawBM (ν k x) (fun t w => w t))
    (hv : ∀ k, ((V k).card : ℝ) ≤ C*k) (F : Finset ℝ≥0) {δ : ℝ} (hd : 0 < δ) :
    HighProb ν (fun k _ => {w | ∀ a ∈ F, ∀ v : ↥(V k), ∀ p,
      inc (fun t => w t) v a p - «Π» k (inc (fun t => w t) v a) p ≤ δ}) := by
  refine highProb_finset F (fun a k _ => {w : Driver k | ∀ v : ↥(V k), ∀ p,
      inc (fun t => w t) v a p - «Π» k (inc (fun t => w t) v a) p ≤ δ}) ?_
  intro a _
  let d := δ^2 / (8 * ((a : ℝ) + 1))
  refine grid_union (ι := fun k => ↥(V k))
    (E := fun k _ v => {w | ∀ p, inc (fun t => w t) v a p -
      «Π» k (inc (fun t => w t) v a) p ≤ δ})
    (b := fun k => 2 * (k : ℝ)^2 * exp (-d * k)) ?_ ?_
  · have ht := (exp_poly 3 (show 0 < d by unfold d; positivity)).const_mul (2*C)
    rw [mul_zero] at ht
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) ht
    rw [Fintype.card_coe]
    exact (mul_le_mul_of_nonneg_right (hv k) (by positivity)).trans_eq (by ring)
  filter_upwards [eventually_gt_atTop 0] with k hk x v
  simpa only [Set.compl_ofPred, not_forall, not_le] using proj_tail (h k x) hk hd v a a le_rfl

def FixedTail (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0)
    (ν : (k : ℕ) → S k → Measure (Driver k)) (V : ℕ → Finset ℝ≥0) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop, ∀ x, ∀ v ∈ V k, ∀ u : Cell k → ℝ≥0 → ℝ,
    ν k x {w | rawAvg F (fun t => w t) v u + δ < expected μ B F u} ≤
      ENNReal.ofReal (2 * exp (-b * (k : ℝ)^2))

theorem net_grid (ht : FixedTail μ B F ν V) (hv : ∀ k, ((V k).card : ℝ) ≤ C*k)
    {δ : ℝ} (hd : 0 < δ) :
    HighProb ν (fun k _ => {w | ∀ i : ↥(V k) × Net k F,
      expected μ B F (decode i.2) ≤ rawAvg F (fun t => w t) i.1 (decode i.2) + δ}) := by
  obtain ⟨b,hb,h⟩ := ht δ hd
  refine grid_union (ι := fun k => ↥(V k) × Net k F)
    (E := fun k _ i => {w | expected μ B F (decode i.2) ≤
      rawAvg F (fun t => w t) i.1 (decode i.2) + δ})
    (b := fun k => 2 * exp (-b * (k : ℝ)^2)) ?_ ?_
  · have hl := (mesh_limit F hb).const_mul (2*C)
    rw [mul_zero] at hl
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hl
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv k)
      (Nat.cast_nonneg _)) (by positivity)).trans_eq (by ring)
  filter_upwards [h] with k hk x i
  simpa only [Set.compl_ofPred, not_le] using hk x _ i.1.prop (decode i.2)

theorem global_of_fixed (h : ∀ (k : ℕ) x, ReflectedRealization k (P k x) (ν k x)
      (z k x) (Z k x) (L k x)) (hB : IsBrownianReal B μ) (hne : F.Nonempty)
    (ht : FixedTail μ B F ν V) (hv : ∀ k, ((V k).card : ℝ) ≤ C*k)
    (hv' : ∀ k, ∀ v ∈ V k, v ≤ 3*k) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    HighProb ν (fun k x => {w | AllGridLower μ B F (V k) c ε (fun t => w t)
      (fun t => L k x w t)}) := by
  obtain ⟨_,_,_,hi⟩ := ito_uniform h
  have hd : 0 < ε/3 := by positivity
  have H := highProb_inter hi (highProb_inter
    (projection_grid (fun k x => (h k x).noise) hv F hd) (net_grid ht hv hd))
  have hl : Tendsto (fun k : ℕ => 3 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  intro η hη
  filter_upwards [H η hη, eventually_gt_atTop 0, hl.eventually (gt_mem_nhds hd)]
    with k hk hk0 hδ x
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hk x)
  rintro w ⟨hw,hp,hm⟩
  refine substitute hB hne hk0 c (δ := ε/3) (by linarith) ?_
    (fun v hv a ha p => hp a ha ⟨v,hv⟩ p) (fun v hv m => hm (⟨v,hv⟩,m))
  intro v hv a _
  let U := fun t : ℝ≥0 => L k x w t
  have mono (p) {s t : ℝ≥0} (hst : s ≤ t) : U s p ≤ U t p :=
    ((h k x).pushes w).mono p s.coe_nonneg t.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  refine ⟨fun p => sub_nonneg.mpr (mono p tsub_le_self), le_trans ?_ hw⟩
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine Finset.sum_le_sum fun p _ => ?_
  have hz := mono p (show 0 ≤ v-a from bot_le)
  simp [U, ((h k x).pushes w).zero] at hz
  exact (sub_le_self _ hz).trans (mono p (hv' k v hv))

end Uniform


/-- Complete the reversed process after the endpoint using the future increments. -/
def revBM (B : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) := B (max T t) ω - B (T-t) ω

lemma rev_brownian (h : IsBrownianReal B μ) (T : ℝ≥0) :
    IsBrownianReal (revBM B T) μ := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hg : IsGaussianProcess (revBM B T) μ := by
    refine h.isGaussianProcess.of_isGaussianProcess fun t => ⟨{max T t,T-t},
      { toFun := fun x => x ⟨max T t,by simp⟩ - x ⟨T-t,by simp⟩
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp [mul_sub] }, by simp [revBM]⟩
  constructor
  · apply hg.isPreBrownianReal_of_covariance
    · intro t
      unfold revBM
      rw [integral_sub (h.integrable_eval _) (h.integrable_eval _), h.integral_eval,
        h.integral_eval, sub_zero]
    intro s t hst
    have m (r) := (h.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
    unfold revBM
    rw [covariance_fun_sub_fun_sub (m _) (m _) (m _) (m _)]
    simp only [h.covariance_eval, min_eq_left (max_le_max le_rfl hst),
      min_eq_left (show T-s ≤ max T t from tsub_le_self.trans (le_max_left _ _)),
      min_eq_right (show T-t ≤ max T s from tsub_le_self.trans (le_max_left _ _)),
      min_eq_right (tsub_le_tsub_left hst T)]
    rcases le_total s T with hs|hs
    · rw [max_eq_left hs, NNReal.coe_sub hs]; ring
    · rw [max_eq_right hs, tsub_eq_zero_of_le hs]; simp
  filter_upwards [h.cont] with ω hw
  exact (hw.comp (continuous_const.max continuous_id)).sub (hw.comp (continuous_const.sub continuous_id))

lemma measurable_peak {X : ℝ≥0 → Ω → ℝ} (h : ∀ a ∈ F, Measurable (X a)) :
    Measurable (fun ω => peak F fun a => X a ω) := by
  induction F using Finset.induction_on with
  | empty => exact measurable_const
  | @insert a s _ ih =>
    have ha := h a (by simp)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [peak] using (show Measurable (fun ω => peak (insert a ∅) fun b => X b ω) by
        simpa [peak] using ha)
    simp only [peak, dite_eq_left (Finset.insert_nonempty a s), Finset.sup'_insert hs]
    exact ha.sup (by simpa [peak,hs] using ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma shifted_eq {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {Y : ℝ≥0 → Ω' → ℝ}
    (h : IsBrownianReal B μ) (g : IsBrownianReal Y ν) (u : ℝ≥0 → ℝ) :
    (∫ ω, shifted B F u ω ∂μ) = ∫ ω, shifted Y F u ω ∂ν := by
  let I := F.image (fun a => a*2)
  let f := fun (x : ↥I → ℝ) => peak F fun a => if ha : a ∈ F then
    x ⟨a*2,Finset.mem_image_of_mem _ ha⟩ - u a else 0
  have hf : Measurable f := by
    refine measurable_peak (X := fun a (x : ↥I → ℝ) => if ha : a ∈ F then
      x ⟨a*2,Finset.mem_image_of_mem _ ha⟩ - u a else 0) ?_
    intro a ha
    simp only [ha, dite_true]
    fun_prop
  have eq (X : ℝ≥0 → ℝ) :
      (peak F fun a => X (a*2) - u a) = f (I.restrict X) := by
    unfold f peak
    split
    · exact Finset.sup'_congr _ rfl fun a ha => by simp [ha,Finset.restrict]
    rfl
  rw [show shifted B F u = f ∘ (fun ω => I.restrict (B · ω)) from funext fun ω => eq (B · ω),
    show shifted Y F u = f ∘ (fun ω => I.restrict (Y · ω)) from funext fun ω => eq (Y · ω)]
  exact ((h.hasLaw I).integral_comp hf.aestronglyMeasurable).trans
    ((g.hasLaw I).integral_comp hf.aestronglyMeasurable).symm


private lemma remainder_le {x y : ℝ} (h : (0 ≤ x ∧ x ≤ y) ∨ (x ≤ 0 ∧ y ≤ x)) :
    exp x - 1 - x ≤ exp y - 1 - y := by
  have H := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add, sub_add_cancel] at H
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (one_le_exp_iff.mpr hx))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (exp_le_one_iff.mpr hx))]

def baseline (F : Finset ℝ≥0) (u : ℝ≥0 → ℝ) := peak F fun a => -u a

private lemma exp_peak (hne : F.Nonempty) (X u : ℝ≥0 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let r := t * (baseline F u - peak F (fun a => X a - u a))
    exp r ≤ 1 + r + ∑ a ∈ F, (exp (-t * X a) - 1 - (-t * X a)) := by
  intro r
  have nn (a) (_ : a ∈ F) : 0 ≤ exp (-t * X a) - 1 - (-t * X a) := by
    linarith [add_one_le_exp (-t * X a)]
  have aux (a) (ha : a ∈ F) (h : (0 ≤ r ∧ r ≤ -t * X a) ∨ (r ≤ 0 ∧ -t * X a ≤ r)) :=
    (remainder_le h).trans (Finset.single_le_sum nn ha)
  suffices exp r - 1 - r ≤ ∑ a ∈ F, (exp (-t * X a) - 1 - (-t * X a)) by linarith
  rcases le_total 0 r with hr|hr
  · obtain ⟨a,ha,hm⟩ := F.exists_max_image (fun a => -u a) hne
    apply aux a ha (Or.inl ⟨hr,?_⟩)
    have h₁ : baseline F u ≤ -u a := peak_le hne hm
    have h₂ := le_peak ha (fun b => X b - u b)
    unfold r
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  · obtain ⟨a,ha,hm⟩ := F.exists_max_image (fun a => X a - u a) hne
    apply aux a ha (Or.inr ⟨hr,?_⟩)
    have h₁ : -u a ≤ baseline F u := le_peak ha (fun b => -u b)
    have h₂ := peak_le hne (X := fun b => X b - u b) hm
    unfold r
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) ht

def rate (F : Finset ℝ≥0) := ∑ a ∈ F, (a : ℝ) * exp a

lemma rate_nonneg (F : Finset ℝ≥0) : 0 ≤ rate F :=
  Finset.sum_nonneg fun _ _ => by positivity

def loss (B : ℝ≥0 → Ω → ℝ) (F : Finset ℝ≥0) (u : ℝ≥0 → ℝ) (ω : Ω) :=
  baseline F u - shifted B F u ω

/-- A uniform Laplace bound for all deterministic penalties. -/
theorem cell_mgf (h : IsBrownianReal B μ) (hne : F.Nonempty)
    (u : ℝ≥0 → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Integrable (fun ω => exp (t * loss B F u ω)) μ ∧
    mgf (loss B F u) μ t ≤ exp (t * (baseline F u - ∫ ω, shifted B F u ω ∂μ) +
      rate F * t^2) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let R := fun (a : ℝ≥0) ω => exp (-t * B (a*2) ω) - 1 - (-t * B (a*2) ω)
  have he (a : ℝ≥0) : Integrable (fun ω => exp (-t * B (a*2) ω)) μ :=
    mgf_pos_iff.mp (by rw [mgf_gaussianReal (h.hasLaw_eval _)]; positivity)
  have hi (a : ℝ≥0) : Integrable (R a) μ :=
    ((he a).sub (integrable_const _)).sub ((h.integrable_eval _).const_mul _)
  have hr (a : ℝ≥0) : (∫ ω, R a ω ∂μ) ≤ a * exp a * t^2 := by
    have H : Integrable (fun ω => exp (-t * B (a*2) ω) - 1) μ := (he a).sub (integrable_const _)
    unfold R
    rw [integral_sub H ((h.integrable_eval _).const_mul _), integral_sub (he a) (integrable_const _),
      integral_const_mul, h.integral_eval, mul_zero, sub_zero, integral_const, probReal_univ,
      one_smul, ← mgf, mgf_gaussianReal (h.hasLaw_eval _)]
    push_cast
    rw [show 0 * -t + (a : ℝ) * 2 * (-t)^2 / 2 = a*t^2 by ring]
    have hx : (a : ℝ)*t^2 ≤ a := by nlinarith [mul_nonneg a.coe_nonneg (show 0 ≤ 1-t^2 by nlinarith)]
    have H₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-(a*t^2))) (exp_pos (a*t^2)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at H₁
    nlinarith [mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (show 0 ≤ (a : ℝ)*t^2 by positivity)]
  have hL : Integrable (loss B F u) μ := (integrable_const _).sub (integrable_shifted h u)
  have h₁ : Integrable (fun ω => 1 + t * loss B F u ω) μ :=
    (integrable_const _).add (hL.const_mul _)
  have h₂ : Integrable (fun ω => ∑ a ∈ F, R a ω) μ := integrable_finsetSum _ fun a _ => hi a
  have h₃ : Integrable (fun ω => 1 + t * loss B F u ω + ∑ a ∈ F, R a ω) μ := h₁.add h₂
  have hm (ω) : exp (t * loss B F u ω) ≤ 1 + t * loss B F u ω + ∑ a ∈ F, R a ω :=
    exp_peak hne (fun a => B (a*2) ω) u ht
  have hi' : Integrable (fun ω => exp (t * loss B F u ω)) μ :=
    h₃.mono' (hL.aemeasurable.const_mul t).exp.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa using hm ω)
  refine ⟨hi', (integral_mono hi' h₃ hm).trans (le_trans ?_ (add_one_le_exp _))⟩
  rw [integral_add h₁ h₂, integral_add (integrable_const _) (hL.const_mul _), integral_const_mul,
    integral_finsetSum _ (fun a _ => hi a)]
  unfold loss
  rw [integral_sub (integrable_const _)
      (integrable_shifted h u), integral_const, integral_const, probReal_univ, one_smul, one_smul]
  have H : ∑ a ∈ F, ∫ ω, R a ω ∂μ ≤ rate F * t^2 := by
    rw [rate, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => hr a
  linarith


set_option maxHeartbeats 350000 in
theorem fixed_penalty {ν : Measure (Driver k)}
    (h : RawBM ν (fun t w => w t)) (hB : IsBrownianReal B μ)
    (hk : 0 < k) (hne : F.Nonempty) (v : ℝ≥0) (hv : ∀ a ∈ F, a ≤ v)
    (u : Cell k → ℝ≥0 → ℝ) (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ν {w | rawAvg F (fun s => w s) v u + δ < expected μ B F u} ≤
      ENNReal.ofReal (exp (-(t * δ - rate F * t^2) * (k : ℝ)^2)) := by
  have := h.indep.isProbabilityMeasure
  let X := fun (p : Cell k) => revBM (fun s (w : Driver k) => w (s/2) p) (v*2)
  have hx (p) : IsBrownianReal (X p) ν := rev_brownian (h.standard p) _
  let Y := fun p => loss (X p) F (u p)
  let f := fun (p : Cell k) (g : ℝ≥0 → ℝ) => baseline F (u p) -
    peak F (fun a => (g v - g (v-a)) - u p a)
  have eq (p) (w : Driver k) : Y p w = f p (fun s => w s p) := by
    unfold Y loss shifted f
    congr 1
    rw [peak, peak, dite_eq_left hne, dite_eq_left hne]
    refine Finset.sup'_congr _ rfl fun a ha => ?_
    have e : (v*2-a*2)/2 = v-a := by
      rw [← tsub_mul, mul_div_cancel_right₀ _ (by norm_num)]
    simp [X,revBM,max_eq_left (mul_le_mul_of_nonneg_right (hv a ha) (by norm_num : (0 : ℝ≥0) ≤ 2)),e]
  have hf (p) : Measurable (f p) := by
    refine measurable_const.sub (measurable_peak (F := F)
      (X := fun a (g : ℝ≥0 → ℝ) => g v - g (v-a) - u p a) ?_)
    intro a _
    fun_prop
  have ey : Y = fun p (w : Driver k) => f p (fun s => w s p) := funext fun p => funext (eq p)
  have hy : iIndepFun Y ν := by rw [ey]; exact h.indep.comp f hf
  have my (p) : Measurable (Y p) := by
    rw [ey]
    change Measurable (fun w : Driver k => baseline F (u p) -
      peak F (fun a => w v p - w (v-a) p - u p a))
    refine measurable_const.sub (measurable_peak (F := F)
      (X := fun a (w : Driver k) => w v p - w (v-a) p - u p a) ?_)
    intro a _
    exact Continuous.measurable (by fun_prop)
  let m := fun p => baseline F (u p) - ∫ ω, shifted B F (u p) ω ∂μ
  let r := (∑ p, m p) + δ * (k : ℝ)^2
  have sub : {w : Driver k | rawAvg F (fun s => w s) v u + δ < expected μ B F u} ⊆
      {w | r ≤ (∑ p, Y p) w} := by
    intro w hw
    rw [mem_ofPred, Finset.sum_apply]
    simp_rw [eq]
    rw [mem_ofPred,rawAvg,expected] at hw
    unfold r m f
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hp : 0 < (k : ℝ)^2 := by positivity
    change (∑ p, peak F fun a => w v p - w (v-a) p - u p a) / (k : ℝ)^2 + δ < _ at hw
    field_simp at hw
    linarith
  have hi := hy.integrable_exp_mul_sum my (s := Finset.univ)
    (fun p _ => (cell_mgf (hx p) hne (u p) ht ht').1)
  have H := measure_ge_le_exp_mul_mgf r ht hi
  rw [hy.mgf_sum my] at H
  have J : (∏ p, mgf (Y p) ν t) ≤ ∏ p, exp (t * m p + rate F * t^2) := by
    refine Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun p _ => ?_
    have H' := (cell_mgf (hx p) hne (u p) ht ht').2
    rw [shifted_eq (hx p) hB] at H'
    exact H'
  refine (measure_mono sub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  apply ENNReal.ofReal_le_ofReal
  refine H.trans ((mul_le_mul_of_nonneg_left J (exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_sum, ← exp_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cells]
  unfold r
  congr 1
  ring


section Result
variable {S : ℕ → Type*} {P : (k : ℕ) → S k → HeatKernel k}
  {ν : (k : ℕ) → S k → Measure (Driver k)}
  {z : (k : ℕ) → S k → E k}
  {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}
  {V : ℕ → Finset ℝ≥0} {C : ℝ}

theorem fixed_tail (h : ∀ k x, RawBM (ν k x) (fun t w => w t))
    (hB : IsBrownianReal B μ) (hne : F.Nonempty)
    (hv : ∀ k, ∀ v ∈ V k, ∀ a ∈ F, a ≤ v) : FixedTail μ B F ν V := by
  intro δ hd
  have hr := rate_nonneg F
  let t := min 1 (δ / (rate F + 1))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have he : t * (rate F + 1) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < rate F + 1)).mp (min_le_right _ _)
  have hb : 0 < t * δ - rate F * t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left he ht.le, sq_pos_of_pos ht]
  refine ⟨_,hb,?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk x v hV u
  exact (fixed_penalty (h k x) hB hk hne v (hv k v hV) u δ ht.le (min_le_left _ _)).trans
    (ENNReal.ofReal_le_ofReal (by linarith [exp_pos (-(t * δ - rate F * t^2) * (k : ℝ)^2)]))

/-- Lemma global. The law of the fresh scalar Brownian motion is common to all
dimensions and starting points. No independence between different endpoints is used. -/
theorem all_grid_lower (h : ∀ (k : ℕ) x, ReflectedRealization k (P k x) (ν k x)
      (z k x) (Z k x) (L k x)) (hB : IsBrownianReal B μ) (hne : F.Nonempty)
    (hcard : ∀ k, ((V k).card : ℝ) ≤ C*k) (hv : ∀ k, ∀ v ∈ V k, v ≤ 3*k)
    (ha : ∀ k, ∀ v ∈ V k, ∀ a ∈ F, a ≤ v) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    HighProb ν (fun k x => {w | AllGridLower μ B F (V k) c ε (fun t => w t)
      (fun t => L k x w t)}) :=
  global_of_fixed h hB hne (fixed_tail (fun k x => (h k x).noise) hB hne ha)
    hcard hv c he


/-- Positive multiples of the mesh spacing in [H+1,3k]. -/
def endpoints (ρ H : ℝ≥0) (k : ℕ) : Finset ℝ≥0 :=
  ((Finset.range ⌊(3*k : ℝ≥0) / ρ⌋₊).image
    (fun n => ((n+1 : ℕ) : ℝ≥0) * ρ)).filter (fun v => H+1 ≤ v)

lemma mem_endpoints {ρ H v : ℝ≥0} (hr : 0 < ρ) :
    v ∈ endpoints ρ H k ↔ H+1 ≤ v ∧ v ≤ 3*k ∧ ∃ n : ℕ, v = n*ρ := by
  rw [endpoints, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨n,hn,rfl⟩,hl⟩
    rw [Finset.mem_range] at hn
    exact ⟨hl,(le_div_iff₀ hr).mp (Nat.le_floor_iff (by positivity) |>.mp
      (show n+1 ≤ _ from hn)),n+1,rfl⟩
  rintro ⟨hl,hu,⟨n,rfl⟩⟩
  refine ⟨?_,hl⟩
  cases n with
  | zero => simp at hl
  | succ n =>
    exact ⟨n,Finset.mem_range.mpr (Nat.le_floor ((le_div_iff₀ hr).mpr hu)),rfl⟩

theorem global_grid (h : ∀ (k : ℕ) x, ReflectedRealization k (P k x) (ν k x)
      (z k x) (Z k x) (L k x)) (hB : IsBrownianReal B μ) (hne : F.Nonempty)
    {ρ H : ℝ≥0} (hr : 0 < ρ) (ha : ∀ a ∈ F, a ≤ H) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    HighProb ν (fun k x => {w | AllGridLower μ B F (endpoints ρ H k) c ε (fun t => w t)
      (fun t => L k x w t)}) := by
  refine all_grid_lower h hB hne (C := 3 / (ρ : ℝ)) ?_
    (fun _ _ hv => ((mem_endpoints hr).mp hv).2.1)
    (fun _ _ hv a ha' => (ha a ha').trans ((le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ 1 by norm_num)).trans
      ((mem_endpoints hr).mp hv).1)) c he
  intro k
  have hc : (endpoints ρ H k).card ≤ ⌊(3*k : ℝ≥0) / ρ⌋₊ := by
    unfold endpoints
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  have hn : ((endpoints ρ H k).card : ℝ≥0) ≤ 3*k/ρ :=
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  rw [div_mul_eq_mul_div]
  exact_mod_cast hn

end Result
end BirkhoffMix.Global
