module
public import BirkhoffMix.Walk
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Finset Filter Real
open scoped Classical Topology

namespace Obstruction
variable {k : ℕ}

def tr (x : Table k k) : ℝ := ∑ i, (x.entry i i : ℝ)
def cost (x : Table k k) : ℝ := k + (k : ℝ)^2 - tr x
def support (x : Table k k) := univ.filter fun c : Cell k => 0 < x.entry c.1 c.2

lemma support_le (x : Table k k) : ((support x).card : ℝ) ≤ cost x := by
  unfold support cost tr
  rw [← sum_boole, Fintype.sum_prod_type]
  have h (i : Fin k) :
      (∑ j : Fin k, if 0 < x.entry i j then (1 : ℝ) else 0) ≤
        1 + k - (x.entry i i : ℝ) := by
    have e : ∑ j, (x.entry i j : ℝ) = k := by exact_mod_cast x.row i
    calc
      _ ≤ ∑ j, ((if i = j then 1 - (x.entry i i : ℝ) else 0) + x.entry i j) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl, sub_add_cancel]
          split <;> norm_num
        rw [ite_eq_right hij, zero_add]
        split
        · rename_i hp
          exact_mod_cast (show (1 : ℤ) ≤ x.entry i j by omega)
        exact_mod_cast x.nonneg i j
      _ = _ := by rw [sum_add_distrib, e]; simp; ring
  simpa [sum_sub_distrib, mul_add, sq] using sum_le_sum (s := univ) (fun i _ => h i)

def dec (x : Table k k) (i : Fin k) :=
  (neighbors x).filter fun y => y.entry i i < x.entry i i

lemma witness (x y : Table k k) (i : Fin k) (hy : y ∈ dec x i) :
    y.entry i i = x.entry i i - 1 ∧
    ∃ c ∈ support x, y.entry = x.entry + rect i c.1 c.2 i := by
  obtain ⟨hy,lt⟩ := mem_filter.mp hy
  obtain ⟨q,e⟩ := (mem_filter.mp hy).2
  have pos := (legal_iff x q).mpr ⟨y,e⟩
  rcases q with ⟨⟨⟨a,b⟩,h⟩,⟨⟨l,m⟩,g⟩⟩
  change a < b at h
  change l ≠ m at g
  change 0 < x.entry a m ∧ 0 < x.entry b l at pos
  change y.entry = x.entry + rect a b l m at e
  have cases : (i = a ∧ i = m) ∨ (i = b ∧ i = l) := by
    simp only [e, Pi.add_apply, rect, line] at lt
    split_ifs at lt <;> simp_all only [sub_zero, sub_self, zero_mul, mul_zero,
      add_zero, mul_one, lt_self_iff_false] <;> first | omega | tauto
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨?_, (b,l), mem_filter.mpr ⟨mem_univ _,pos.2⟩,e⟩
    simp [e, rect, line, h.ne, g.symm, sub_eq_add_neg]
  · refine ⟨?_, (a,m), mem_filter.mpr ⟨mem_univ _,pos.1⟩,e.trans ?_⟩
    · simp [e, rect, line, h.ne', g, sub_eq_add_neg]
    rw [rect_swap]

lemma dec_card (x : Table k k) (i : Fin k) : (dec x i).card ≤ (support x).card := by
  choose f hf he using fun y : ↥(dec x i) => (witness x y i y.property).2
  have inj : Function.Injective (fun y => (⟨f y, hf y⟩ : ↥(support x))) := by
    intro y z eq
    have e : f y = f z := congrArg Subtype.val eq
    exact Subtype.ext (Table.ext (by rw [he y, he z, e]))
  simpa using Fintype.card_le_of_injective _ inj

lemma drift (hk : 2 ≤ k) (x : Table k k) :
    ∑ y, K k k x y * cost y ≤ cost x * Real.exp (k * p k) := by
  have hp := p_pos hk
  have bound (i : Fin k) :
      ∑ y, K k k x y * ((x.entry i i : ℝ) - y.entry i i) ≤ cost x * p k := by
    calc
      _ ≤ ∑ y, if y ∈ dec x i then p k else 0 := by
        refine sum_le_sum fun y _ => ?_
        split
        · rename_i h
          rw [K_move (mem_filter.mp (mem_filter.mp h).1).2, (witness x y i h).1]
          push_cast
          simp
        rename_i h
        by_cases hxy : x.entry i i ≤ y.entry i i
        · exact mul_nonpos_of_nonneg_of_nonpos (K_nonneg hk x y)
            (sub_nonpos.mpr (by exact_mod_cast hxy))
        have hn : ¬ Move x y := fun hm =>
          h (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hm⟩,lt_of_not_ge hxy⟩)
        have ne : x ≠ y := by rintro rfl; exact hxy le_rfl
        simp [K, ne, hn]
      _ = ((dec x i).card : ℝ) * p k := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_trans (Nat.cast_le.mpr (dec_card x i)) (support_le x)) hp.le
  have hc := (Nat.cast_nonneg (α := ℝ) _).trans (support_le x)
  calc
    _ = cost x + ∑ i, ∑ y, K k k x y * ((x.entry i i : ℝ) - y.entry i i) := by
      rw [sum_comm (s := (univ : Finset (Fin k))), ← one_mul (cost x), ← K_sum x,
        sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_sum, sum_sub_distrib]
      unfold cost tr
      ring
    _ ≤ cost x + ∑ _ : Fin k, cost x * p k :=
      add_le_add_right (sum_le_sum fun i _ => bound i) _
    _ = cost x * (k * p k + 1) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc

lemma power (hk : 2 ≤ k) (m : ℕ) (x : Table k k) :
    (∀ y, 0 ≤ (K k k ^ m) x y) ∧ (∑ y, (K k k ^ m) x y) = 1 ∧
    ∑ y, (K k k ^ m) x y * cost y ≤ cost x * Real.exp (m * (k * p k)) := by
  induction m with
  | zero =>
    simp [Matrix.one_apply, ite_mul]
    intro y
    split <;> norm_num
  | succ m ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    refine ⟨fun y => sum_nonneg fun z _ => mul_nonneg (ih.1 z) (K_nonneg hk z y), ?_, ?_⟩
    · rw [sum_comm]
      simp [← mul_sum, K_sum, ih.2.1]
    simp only [sum_mul, mul_assoc]
    rw [sum_comm, Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.2.2 (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (drift hk z) (ih.1 z)


def perm (e : Equiv.Perm (Fin k)) : Table k k ≃ Table k k where
  toFun x := ⟨fun i j => x.entry i (e j), fun i j => x.nonneg i _,
    fun i => (Equiv.sum_comp e (x.entry i)).trans (x.row i), fun j => x.col _⟩
  invFun x := ⟨fun i j => x.entry i (e.symm j), fun i j => x.nonneg i _,
    fun i => (Equiv.sum_comp e.symm (x.entry i)).trans (x.row i), fun j => x.col _⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

lemma stationary : ∑ x : Table k k, uniformMass x * tr x = k := by
  have row (i : Fin k) : ∑ x : Table k k, uniformMass x * (x.entry i i : ℝ) = 1 := by
    have eq (j : Fin k) : ∑ x : Table k k, uniformMass x * (x.entry i j : ℝ) =
        ∑ x : Table k k, uniformMass x * (x.entry i i : ℝ) := by
      simpa [perm, uniformMass] using Equiv.sum_comp (perm (Equiv.swap i j))
        (fun x => uniformMass x * (x.entry i i : ℝ))
    have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
    apply mul_left_cancel₀ (show (k : ℝ) ≠ 0 by positivity)
    calc
      _ = ∑ j, ∑ x : Table k k, uniformMass x * (x.entry i j : ℝ) := by simp [eq]
      _ = _ := by
        rw [sum_comm]
        simp only [← mul_sum, ← Int.cast_sum, Table.row, Int.cast_natCast]
        rw [← sum_mul, uniform_sum, one_mul, mul_one]
  unfold tr
  simp only [mul_sum]
  rw [sum_comm]
  simp [row]

lemma tr_bounds (x : Table k k) : 0 ≤ tr x ∧ tr x ≤ (k : ℝ)^2 := by
  refine ⟨sum_nonneg fun i _ => by exact_mod_cast x.nonneg i i, ?_⟩
  simpa [tr, sq] using sum_le_sum (s := univ) (f := fun i => (x.entry i i : ℝ))
    (g := fun _ => (k : ℝ)) (fun i _ => by exact_mod_cast x.le i i)


lemma tv_bounds (hk : 2 ≤ k) (m : ℕ) :
    (k : ℝ)^2 - k * Real.exp (m * (k * p k)) ≤
      (k : ℝ)^2 * discTV (vertex k k) m ∧ discTV (vertex k k) m ≤ 1 := by
  let P := fun y => (K k k ^ m) (vertex k k) y
  obtain ⟨hn,hs,hc⟩ := power hk m (vertex k k)
  change (∑ y, P y) = 1 at hs
  change ∑ y, P y * cost y ≤ _ at hc
  have cv : cost (vertex k k) = k := by simp [cost, tr, vertex, sq]
  rw [cv] at hc
  simp only [cost, mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul] at hc
  change _ ≤ _ * ((∑ y, |P y - uniformMass y|) / 2) ∧
    (∑ y, |P y - uniformMass y|) / 2 ≤ 1
  constructor
  · have h (y : Table k k) :
        2 * (P y * tr y - uniformMass y * tr y) ≤
        (k : ℝ)^2 * (|P y - uniformMass y| + (P y - uniformMass y)) := by
      obtain ⟨a,b⟩ := tr_bounds y
      rcases le_total 0 (P y - uniformMass y) with e|e
      · rw [abs_of_nonneg e]
        nlinarith [mul_nonneg e (sub_nonneg.mpr b)]
      rw [abs_of_nonpos e]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg e a]
    have H := sum_le_sum (s := univ) fun y _ => h y
    rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_sub_distrib, stationary,
      sum_sub_distrib, hs, uniform_sum, sub_self, add_zero] at H
    linarith
  · have H := sum_le_sum (s := univ) fun y =>
      fun _ => (abs_sub (P y) (uniformMass y)).trans_eq
        (by rw [abs_of_nonneg (show 0 ≤ P y from hn y),
          abs_of_nonneg (show 0 ≤ uniformMass y by unfold uniformMass; positivity)] :
          |P y| + |uniformMass y| = P y + uniformMass y)
    rw [sum_add_distrib, hs, uniform_sum] at H
    linarith


def horizon (δ : ℝ) (k : ℕ) := (1 - δ) * (k : ℝ)^3 * Real.log k

lemma exponent {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hk : 2 ≤ k)
    (hl : 4 / δ ≤ (k : ℝ)) {m : ℕ} (hm : (m : ℝ) ≤ horizon δ k) :
    (m : ℝ) * (k * p k) ≤ (1 - δ / 2) * Real.log k := by
  have h := hδ.1
  have h' := hδ.2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) - 1 := by linarith
  have hs : (1 - δ) * (k : ℝ)^2 ≤ (1 - δ/2) * ((k : ℝ)-1)^2 := by
    have H := (div_le_iff₀ h).mp hl
    nlinarith [mul_le_mul_of_nonneg_right H (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg h.le (Nat.cast_nonneg (α := ℝ) k)]
  refine le_trans (mul_le_mul_of_nonneg_right hm (mul_nonneg (Nat.cast_nonneg _) (p_pos hk).le)) ?_
  unfold horizon
  rw [p_formula, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have H := mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by linarith : (1 : ℝ) ≤ k))
  have hk0 : 0 < (k : ℝ) := by positivity
  field_simp
  linarith

lemma separation {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {a : ℝ} (ha : a < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ horizon δ k →
      a < discTV (vertex k k) m := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := hδ.1
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4 / δ)),
    ht.eventually (eventually_gt_atTop (-Real.log (1-a) / (δ/2)))] with k hk hl hb
  intro m hm
  change -Real.log (1-a) / (δ/2) < Real.log k at hb
  have H := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp hb
  have e : Real.exp (m * (k * p k)) < (1-a) * k := by
    rw [show (1-a) * (k : ℝ) = Real.exp (Real.log (1-a) + Real.log k) by
      rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1-a), Real.exp_log (by positivity : 0 < (k : ℝ))], Real.exp_lt_exp]
    linarith [exponent hδ hk hl hm]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (k : ℝ))
  nlinarith [(tv_bounds hk m).1, mul_lt_mul_of_pos_left e (show 0 < (k : ℝ) by positivity)]

end Obstruction
open Obstruction

def DiagonalTV (δ : ℝ) : Prop :=
  Tendsto (fun k => discTV (vertex k k) ⌊horizon δ k⌋₊) atTop (𝓝 1)

/-- Uniform lower bound for every crossing time, including the first crossing. -/
def DiagonalDiverges : Prop :=
  ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
    (discTV (vertex k k) m ≤ a ∨ (∀ x : Table k k, discTV x m ≤ a)) →
      C < (m : ℝ) / (k : ℝ)^3

theorem obstruction (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    DiagonalTV δ ∧ DiagonalDiverges := by
  constructor
  · apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [separation hδ ha, eventually_ge_atTop 2] with k h hk
      have hl : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      have hd := sub_pos.mpr hδ.2
      exact h _ (Nat.floor_le (by unfold horizon; positivity))
    intro b hb
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact lt_of_le_of_lt (tv_bounds hk _).2 hb
  intro a ha C
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [separation (δ := 1/2) (by constructor <;> norm_num) ha.2,
    ht.eventually (eventually_ge_atTop (2*C)), eventually_ge_atTop 2] with k h hl hk
  intro m hm
  change 2*C ≤ Real.log k at hl
  have e : discTV (vertex k k) m ≤ a := hm.elim id fun g => g _
  apply (lt_div_iff₀ (by positivity : 0 < (k : ℝ)^3)).mpr
  refine lt_of_le_of_lt ?_ (lt_of_not_ge fun hh => (h m hh).not_ge e)
  unfold horizon
  nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (k : ℝ)^3 by positivity)]

/-- Applies to the vertex profile and any dominating profile, in particular
the maximum over starting tables. Only eventual crossings are needed. -/
theorem diagonal_hitStep (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (f : ℕ → ℕ → ℝ) (dom : ∀ k m, discTV (vertex k k) m ≤ f k m)
    (t : ℕ → ℕ) (hit : ∀ᶠ k in atTop, ∃ h : ∃ m, f k m ≤ a, t k = hitStep (f k) a h) :
    Tendsto (fun k => (t k : ℝ) / (k : ℝ)^3) atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  filter_upwards [(obstruction (1/2) (by constructor <;> norm_num)).2 a ha C, hit]
    with k bound ht
  obtain ⟨h,e⟩ := ht
  rw [e]
  exact (bound _ (Or.inl ((dom k _).trans (hitStep_spec _ _ h)))).le

end BirkhoffMix
