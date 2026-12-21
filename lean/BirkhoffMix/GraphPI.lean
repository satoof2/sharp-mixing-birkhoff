module

public import BirkhoffMix.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Volume and local energy on the lattice of tables

Closed balls have real radii in units of legal rectangle moves. All estimates
are for counting measure. The constants are chosen before the margin, center,
radius and test function. Only the geometric results of ticket 44 are needed.

We round segments using the covering radius in `Body k 1`. A common subdivision
controls the multiplicity at each step. To reduce the dilation, we average over
all possible small-ball centers in a slightly larger ball.

`graphPI_spec` collects the volume, doubling and Poincaré estimates.
`graphEnergy_eq_edge_sum` identifies the unordered sum in the paper, and
`localPI2_weighted` uses the ordered kernel sum for the product walk.
-/

@[expose] public section
noncomputable section
namespace BirkhoffMix

open Finset
open scoped Classical

variable {k n : ℕ} {r : ℝ}

/-- Closed graph ball in unscaled units. -/
def graphBall (x : Table k n) (r : ℝ) : Finset (Table k n) :=
  univ.filter fun y => ((graph k n).dist x y : ℝ) ≤ r

@[simp] lemma mem_graphBall {x y : Table k n} :
    y ∈ graphBall x r ↔ ((graph k n).dist x y : ℝ) ≤ r := by
  simp [graphBall]

/-- Volume is the number of vertices, including the center for nonnegative radii. -/
def graphVolume (x : Table k n) (r : ℝ) : ℝ := (graphBall x r).card

lemma mem_graphBall_self (x : Table k n) (hr : 0 ≤ r) : x ∈ graphBall x r := by
  simpa using hr

lemma graphVolume_one_le (x : Table k n) (hr : 0 ≤ r) : 1 ≤ graphVolume x r := by
  unfold graphVolume
  exact_mod_cast card_pos.mpr (show (graphBall x r).Nonempty from ⟨x, mem_graphBall_self x hr⟩)

lemma graphBall_mono (x : Table k n) {s : ℝ} (h : r ≤ s) :
    graphBall x r ⊆ graphBall x s :=
  fun _ hy => mem_graphBall.mpr ((mem_graphBall.mp hy).trans h)

lemma graphBall_singleton (x : Table k n) (hr : 0 ≤ r) (hr' : r < 1) :
    graphBall x r = {x} := by
  ext y
  rw [mem_graphBall, mem_singleton]
  constructor
  · intro hy
    have h : (graph k n).dist x y < 1 := by exact_mod_cast hy.trans_lt hr'
    exact ((graph_connected k n).dist_eq_zero_iff.mp (by omega)).symm
  · rintro rfl
    simpa using hr

lemma graphVolume_eq_one (x : Table k n) (hr : 0 ≤ r) (hr' : r < 1) :
    graphVolume x r = 1 := by
  rw [graphVolume, graphBall_singleton x hr hr', card_singleton, Nat.cast_one]

lemma graphBall_eq_univ (x : Table k n) (hr : ((graph k n).diam : ℝ) ≤ r) :
    graphBall x r = univ := by
  apply eq_univ_of_forall
  intro y
  have h := SimpleGraph.connected_iff_ediam_ne_top.mp (graph_connected k n)
  exact mem_graphBall.mpr ((Nat.cast_le.mpr (SimpleGraph.dist_le_diam h)).trans hr)

lemma graphVolume_eq_card (x : Table k n) (hr : ((graph k n).diam : ℝ) ≤ r) :
    graphVolume x r = Fintype.card (Table k n) := by
  rw [graphVolume, graphBall_eq_univ x hr, card_univ]

lemma graph_diam_le (k n : ℕ) : (graph k n).diam ≤ k * n := by
  obtain ⟨x,y,h⟩ := (graph k n).exists_dist_eq_diam
  have hb : gap x y ≤ 2 * ((k : ℤ) * n) := by
    calc
      _ ≤ ∑ i, ∑ j, (x.entry i j + y.entry i j) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [abs_le]
        constructor <;> linarith [x.nonneg i j, y.nonneg i j]
      _ = _ := by simp [sum_add_distrib, x.row, y.row]; ring
  have hd := (Lattice.path_gap x y).trans hb
  rw [h] at hd
  exact_mod_cast (le_of_mul_le_mul_left hd (by norm_num : (0 : ℤ) < 2))

namespace GraphPI

lemma inside {o x : Table k n} {s t : ℝ} (hx : x ∈ graphBall o r) (h : r + s ≤ t) :
    graphBall x s ⊆ graphBall o t := by
  intro y hy
  have htri : ((graph k n).dist o y : ℝ) ≤ (graph k n).dist o x + ((graph k n).dist x y : ℝ) :=
    by exact_mod_cast (graph_connected k n).dist_triangle
  exact mem_graphBall.mpr
    (htri.trans ((add_le_add (mem_graphBall.mp hx) (mem_graphBall.mp hy)).trans h))

variable {X : Type*}

/-- Arithmetic mean for counting measure. -/
def avg (S : Finset X) (f : X → ℝ) : ℝ := (∑ x ∈ S, f x) / S.card

/-- Sum of squared deviations, without division by the volume. -/
def varSum (S : Finset X) (f : X → ℝ) : ℝ := ∑ x ∈ S, (f x - avg S f)^2

def rowEnergy (S : Finset (Table k n)) (f : Table k n → ℝ) (x : Table k n) : ℝ :=
  ∑ y ∈ S, if Move x y then (f x - f y)^2 else 0

end GraphPI

open GraphPI

/-- Each unoriented internal nonloop edge contributes once. -/
def graphEnergy (S : Finset (Table k n)) (f : Table k n → ℝ) : ℝ :=
  (∑ x ∈ S, rowEnergy S f x) / 2

def BallGrowth (k : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (x : Table k n) (r : ℝ), 1 ≤ r →
    c * min r (n : ℝ) ^ d k ≤ graphVolume x r ∧ graphVolume x r ≤ C * min r (n : ℝ) ^ d k

def GraphDoubling (k : ℕ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → ∀ (x : Table k n) (r : ℝ), 0 < r →
    graphVolume x (2 * r) ≤ D * graphVolume x r

def LargePI (k : ℕ) : Prop :=
  ∃ A C : ℝ, 2 ≤ A ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (x : Table k n) (r : ℝ), 1 ≤ r →
    ∀ f : Table k n → ℝ,
      varSum (graphBall x r) f ≤ C * r^2 * graphEnergy (graphBall x (A * r)) f

def LocalPI2 (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (x : Table k n) (r : ℝ), 0 ≤ r →
    ∀ f : Table k n → ℝ,
      varSum (graphBall x r) f ≤ C * r^2 * graphEnergy (graphBall x (2 * r)) f

namespace GraphPI

/-! ## Lattice counting -/

lemma entry_le_dist (x y : Table k n) (i j : Fin k) :
    |(y.entry i j : ℝ) - x.entry i j| ≤ dist (raw y) (raw x) := by
  rw [dist_eq_norm]
  simpa [raw] using PiLp.norm_apply_le (raw y - raw x) (i,j)

/-- The upper-left block determines the table. Each of its integer
coordinates has at most `2 ⌊R⌋ + 1` choices in a box of radius `R`. -/
lemma card_le_box (hk : 1 ≤ k) (hn : 1 ≤ n) (x : Table k n)
    (S : Finset (Table k n)) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ y ∈ S, ∀ i j, |(y.entry i j : ℝ) - x.entry i j| ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 1) ^ d k := by
  cases k with
  | zero => omega
  | succ k =>
    let I := Icc (-⌊R⌋) ⌊R⌋
    let code (y : ↥S) (p : Cell k) : ↥I :=
      ⟨y.val.entry p.1.castSucc p.2.castSucc - x.entry p.1.castSucc p.2.castSucc, by
        apply mem_Icc.mpr
        apply abs_le.mp
        apply Int.le_floor.mpr
        simpa only [Int.cast_abs, Int.cast_sub] using hb y.val y.property p.1.castSucc p.2.castSucc⟩
    have hinj : Function.Injective code := by
      intro y z e
      apply Subtype.ext
      apply (Lattice.gridEquiv k hn).injective
      apply Subtype.ext
      funext p
      have h : y.val.entry p.1.castSucc p.2.castSucc = z.val.entry p.1.castSucc p.2.castSucc :=
        sub_left_inj.mp (congrArg Subtype.val (congrFun e p))
      simp only [Lattice.grid_apply, Lattice.block, embed, h]
    have hi : (I.card : ℝ) ≤ 2 * R + 1 := by
      have h0 : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
      rw [show I = Icc (-⌊R⌋) ⌊R⌋ from rfl, Int.card_Icc, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      linarith [Int.floor_le R]
    have hc := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Lattice.cell_card] at hc
    exact (show (S.card : ℝ) ≤ (I.card : ℝ) ^ d (k+1) by exact_mod_cast hc).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hi _)

/-- A diameter bound also works for a set with no specified center. -/
lemma card_le_of_raw_diam (hk : 1 ≤ k) (hn : 1 ≤ n)
    (S : Finset (Table k n)) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist (raw x) (raw y) ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 1) ^ d k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp only [card_empty, Nat.cast_zero]
    positivity
  exact card_le_box hk hn x S hR fun y hy i j =>
    (entry_le_dist x y i j).trans (hb y hy x hx)

lemma raw_dist_le {x y : Table k n} (h : y ∈ graphBall x r) :
    dist (raw x) (raw y) ≤ 2 * r := by
  linarith [(pathMetric k n x y).1, mem_graphBall.mp h]

lemma volume_upper (hk : 1 ≤ k) (hn : 1 ≤ n) (x : Table k n) (hr : 1 ≤ r) :
    graphVolume x r ≤ 5 ^ d k * min r (n : ℝ) ^ d k := by
  have hs : 1 ≤ min r (n : ℝ) := le_min hr (by exact_mod_cast hn)
  rw [← mul_pow]
  refine (card_le_box hk hn x (graphBall x r) (R := 2 * min r (n : ℝ)) (by linarith) ?_).trans
    (pow_le_pow_left₀ (by linarith) (by linarith) _)
  intro y hy i j
  have hd := entry_le_dist x y i j
  rw [dist_comm] at hd
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_min (hd.trans (raw_dist_le hy)) ?_
  have hx : (x.entry i j : ℝ) ≤ n := by exact_mod_cast x.le i j
  have hy' : (y.entry i j : ℝ) ≤ n := by exact_mod_cast y.le i j
  have hx0 : (0 : ℝ) ≤ x.entry i j := by exact_mod_cast x.nonneg i j
  have hy0 : (0 : ℝ) ≤ y.entry i j := by exact_mod_cast y.nonneg i j
  rw [abs_le]
  constructor <;> linarith

/-! ## Rounding a common segment -/

def chord (a b : Table k n) (t : ℝ) : E k := (1 - t) • raw a + t • raw b

@[simp] lemma chord_zero (a b : Table k n) : chord a b 0 = raw a := by simp [chord]
@[simp] lemma chord_one (a b : Table k n) : chord a b 1 = raw b := by simp [chord]

lemma chord_left (a b c : Table k n) {t : ℝ} (ht : t ≤ 1) :
    dist (chord a b t) (chord c b t) = (1 - t) * dist (raw a) (raw c) := by
  rw [chord, chord, dist_add_right, dist_smul₀, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht)]

lemma chord_right (a b c : Table k n) {t : ℝ} (ht : 0 ≤ t) :
    dist (chord a b t) (chord a c t) = t * dist (raw b) (raw c) := by
  rw [chord, chord, dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht]

@[simp] lemma chord_self (a : Table k n) (t : ℝ) : chord a a t = raw a := by
  rw [chord, ← add_smul, sub_add_cancel, one_smul]

lemma chord_dist (a b : Table k n) (s t : ℝ) :
    dist (chord a b s) (chord a b t) = |t - s| * dist (raw a) (raw b) := by
  rw [dist_eq_norm, show chord a b s - chord a b t = (t - s) • (raw a - raw b) by
    simp only [chord, sub_smul, one_smul, smul_sub]; abel,
    norm_smul, Real.norm_eq_abs, dist_eq_norm]

lemma raw_eq_smul (hn : 1 ≤ n) (x : Table k n) : raw x = (n : ℝ) • embed x := by
  ext ⟨i,j⟩
  change (x.entry i j : ℝ) = n * ((x.entry i j : ℝ) / n)
  rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]

lemma raw_diam (hn : 1 ≤ n) (x y : Table k n) :
    dist (raw x) (raw y) ≤ (n : ℝ) * (k + 1 : ℝ) := by
  rw [raw_eq_smul hn, raw_eq_smul hn, dist_smul₀, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  exact (body_dist_sq_le (embed_mem x hn) (embed_mem y hn)).trans (by nlinarith)

/-- Uniform error in unscaled units, with the prescribed endpoints. -/
structure Rounds (W : ℝ) (z : Table k n → Table k n → ℝ → Table k n) : Prop where
  left : ∀ a b, z a b 0 = a
  right : ∀ a b, z a b 1 = b
  near : ∀ a b t, 0 ≤ t → t ≤ 1 → dist (raw (z a b t)) (chord a b t) ≤ W

lemma rounded_segments (hk : 1 ≤ k) :
    ∃ W : ℝ, 0 < W ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ z : Table k n → Table k n → ℝ → Table k n, Rounds W z := by
  obtain ⟨W,hW,hcov⟩ := coverRadius hk
  refine ⟨W,hW,?_⟩
  intro n hn
  have h (a b : Table k n) (t : ℝ) : ∃ y : Table k n,
      (t = 0 → y = a) ∧ (t = 1 → y = b) ∧
      (0 ≤ t → t ≤ 1 → dist (raw y) (chord a b t) ≤ W) := by
    by_cases h0 : t = 0
    · exact ⟨a, by simp [h0, hW.le]⟩
    by_cases h1 : t = 1
    · exact ⟨b, by simp [h1, hW.le]⟩
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · obtain ⟨y,hy⟩ := hcov n hn _ (convex_body k 1 (embed_mem a hn) (embed_mem b hn)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
      refine ⟨y, by simp [h0], by simp [h1], fun _ _ => ?_⟩
      rw [chord, raw_eq_smul hn, raw_eq_smul hn, raw_eq_smul hn,
        smul_comm (1-t) (n : ℝ), smul_comm t (n : ℝ), ← smul_add, dist_smul₀,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    · exact ⟨a, by simp [h0], by simp [h1], fun hl hu => (ht ⟨hl,hu⟩).elim⟩
  choose z hz using h
  exact ⟨z, fun a b => (hz a b 0).1 rfl, fun a b => (hz a b 1).2.1 rfl,
    fun a b t => (hz a b t).2.2⟩

/-! ## Lower volume bound -/

variable {W : ℝ} {z : Table k n → Table k n → ℝ → Table k n}

lemma contract_into_ball (hn : 1 ≤ n) (hW : 0 < W) (hz : Rounds W z) (x : Table k n)
    {t B : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (htn : 1 ≤ (n : ℝ) * t)
    (hB : k * (W + (k + 1 : ℝ)) ≤ B) (hr : B * (n * t) ≤ r) (y : Table k n) :
    z x y t ∈ graphBall x r := by
  have hd : dist (raw x) (raw (z x y t)) ≤ (W + (k + 1 : ℝ)) * (n * t) := by
    refine (dist_triangle_right _ _ (chord x y t)).trans ?_
    have he := chord_right x x y ht.le
    rw [chord_self] at he
    rw [he]
    calc
      _ ≤ t * (n * (k + 1 : ℝ)) + W * (n * t) :=
        add_le_add (mul_le_mul_of_nonneg_left (raw_diam hn x y) ht.le)
          ((hz.near x y t ht.le ht').trans (le_mul_of_one_le_right hW.le htn))
      _ = _ := by ring
  apply mem_graphBall.mpr
  calc
    _ ≤ k / 2 * dist (raw x) (raw (z x y t)) := (pathMetric k n x _).2
    _ ≤ (k : ℝ) * ((W + (k + 1 : ℝ)) * (n * t)) :=
      mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) hd dist_nonneg (Nat.cast_nonneg _)
    _ ≤ B * (n * t) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    _ ≤ r := hr

/-- Fibers of the rounded contraction have raw diameter at most `2 W / t`. -/
lemma count_contraction (hk : 1 ≤ k) (hn : 1 ≤ n) (hW : 0 < W) (hz : Rounds W z)
    (x : Table k n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hin : ∀ y, z x y t ∈ graphBall x r) :
    (Fintype.card (Table k n) : ℝ) * t ^ d k ≤ graphVolume x r * (4 * W + 1) ^ d k := by
  let g := fun y => z x y t
  have hm : Set.MapsTo g ↑(univ : Finset (Table k n)) ↑(graphBall x r) := fun y _ => hin y
  rw [← card_univ, card_eq_sum_card_fiberwise hm, Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ _u ∈ graphBall x r, (4 * W + 1) ^ d k := by
      apply sum_le_sum
      intro u _
      let S := univ.filter fun a => g a = u
      have h (a) (ha : a ∈ S) : dist (raw u) (chord x a t) ≤ W := by
        rw [← (mem_filter.mp ha).2]
        exact hz.near x a t ht.le ht'
      have hdiam (a) (ha : a ∈ S) (b) (hb : b ∈ S) :
          dist (raw a) (raw b) ≤ 2 * W / t := by
        rw [le_div_iff₀' ht, ← chord_right x a b ht.le]
        exact (dist_triangle_left _ _ (raw u)).trans
          ((add_le_add (h a ha) (h b hb)).trans_eq (two_mul W).symm)
      refine (mul_le_mul_of_nonneg_right
        (card_le_of_raw_diam hk hn S (by positivity) hdiam) (by positivity : 0 ≤ t ^ d k)).trans ?_
      rw [← mul_pow, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ht.ne']
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [sum_const, nsmul_eq_mul, graphVolume]

/-- Use a contraction by `min(r,n) / (B n)` above the fixed threshold
`B + N`, where the total count is bounded below by the lattice asymptotic.
Below that threshold the center alone suffices. -/
lemma volume_lower (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ (x : Table k n) (r : ℝ), 1 ≤ r →
      c * min r (n : ℝ) ^ d k ≤ graphVolume x r := by
  obtain ⟨W,hW,hround⟩ := rounded_segments hk
  obtain ⟨v,hv,hlim⟩ := cardGrowth hk
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_const_lt (half_lt_self hv))
  let B := k * (W + (k + 1 : ℝ)) + 1
  let T := B + N
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hT : 0 < T := by unfold T; positivity
  let c := v / 2 / (B ^ d k * (4 * W + 1) ^ d k)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min (1 / T ^ d k) c, by positivity, ?_⟩
  intro n hn x r hr
  let s := min r (n : ℝ)
  have hs : 0 < s := lt_min (by linarith) (by positivity)
  have hsn : s ≤ n := min_le_right ..
  by_cases h : s ≤ T
  · refine le_trans ?_ (graphVolume_one_le x (by linarith))
    exact (mul_le_mul (min_le_left _ c) (pow_le_pow_left₀ hs.le h _) (by positivity)
      (by positivity)).trans_eq (one_div_mul_cancel (by positivity))
  have hlarge : B + (N : ℝ) ≤ s := le_of_not_ge h
  have hn' : N ≤ n := by exact_mod_cast (show (N : ℝ) ≤ n by linarith)
  have hcard : v / 2 * (n : ℝ) ^ d k ≤ Fintype.card (Table k n) :=
    (le_div_iff₀ (by positivity)).mp (hN n hn').le
  let t := s / B / n
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    rw [show t = s / B / n from rfl, div_le_one (by positivity : 0 < (n : ℝ)), div_le_iff₀ hB0]
    exact hsn.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hB)
  have he : (n : ℝ) * t = s / B := mul_div_cancel₀ _ (by positivity)
  have he' : B * (n * t) = s := by rw [he, mul_div_cancel₀ _ hB0.ne']
  have htn : 1 ≤ (n : ℝ) * t := by
    rw [he, le_div_iff₀ hB0]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨z,hz⟩ := hround n hn
  have hin := contract_into_ball hn hW hz x ht ht' htn
    (show k * (W + (k + 1 : ℝ)) ≤ B from le_add_of_nonneg_right zero_le_one)
    (he'.trans_le (min_le_left r (n : ℝ)))
  have hcount := count_contraction hk hn hW hz x ht ht' hin
  refine (mul_le_mul_of_nonneg_right (min_le_right _ c) (by positivity : 0 ≤ s ^ d k)).trans ?_
  unfold c
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    v / 2 * s ^ d k = B ^ d k * (v / 2 * (n : ℝ) ^ d k * t ^ d k) := by
      rw [← he', mul_pow, mul_pow]; ring
    _ ≤ B ^ d k * (graphVolume x r * (4 * W + 1) ^ d k) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hcount)
        (by positivity)
    _ = _ := by ring

end GraphPI

/-- Lemma `balls`, with both constants independent of the margin. -/
theorem ballGrowth (hk : 2 ≤ k) : BallGrowth k := by
  obtain ⟨c,hc,hl⟩ := volume_lower (show 1 ≤ k by omega)
  exact ⟨c, 5 ^ d k, hc, by positivity, fun n hn x r hr =>
    ⟨hl n hn x r hr, volume_upper (by omega) hn x hr⟩⟩

/-- A comparison between arbitrary centers. Including the unit scale deals
with radii below one, even when the larger ball is no longer a singleton. -/
theorem graphVolume_compare (hk : 2 ≤ k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (A : ℝ), 1 ≤ A → ∀ n : ℕ, 1 ≤ n →
      ∀ (x y : Table k n) (r s : ℝ), 0 ≤ r → 0 ≤ s → r ≤ A * s →
        graphVolume x r ≤ M * A ^ d k * graphVolume y s := by
  obtain ⟨c,C,hc,hC,hvol⟩ := ballGrowth hk
  let l := min c 1
  let u := max C 1
  have hl : 0 < l := lt_min hc zero_lt_one
  have hu : 1 ≤ u := le_max_right ..
  have hcomp (n : ℕ) (hn : 1 ≤ n) (x : Table k n) (r : ℝ) (hr : 0 ≤ r) :
      l * min (max 1 r) (n : ℝ) ^ d k ≤ graphVolume x r ∧
      graphVolume x r ≤ u * min (max 1 r) (n : ℝ) ^ d k := by
    rcases le_or_gt 1 r with hr1 | hr1
    · rw [max_eq_right hr1]
      obtain ⟨ha,hb⟩ := hvol n hn x r hr1
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans ha,
        hb.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))⟩
    · rw [max_eq_left hr1.le, min_eq_left (by exact_mod_cast hn),
        graphVolume_eq_one x hr hr1, one_pow, mul_one, mul_one]
      exact ⟨min_le_right .., hu⟩
  refine ⟨u / l, (one_le_div hl).mpr ((min_le_right c 1).trans hu), ?_⟩
  intro A hA n hn x y r s hr hs hrs
  have hA0 := zero_le_one.trans hA
  have hscale : min (max 1 r) (n : ℝ) ≤ A * min (max 1 s) (n : ℝ) := by
    rw [mul_min_of_nonneg _ _ hA0, mul_max_of_nonneg _ _ hA0, mul_one]
    exact min_le_min (max_le_max hA hrs) (le_mul_of_one_le_left (Nat.cast_nonneg _) hA)
  have hu0 := zero_le_one.trans hu
  refine (hcomp n hn x r hr).2.trans ?_
  calc
    _ ≤ u * (A * min (max 1 s) (n : ℝ)) ^ d k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale _) hu0
    _ = u / l * A ^ d k * (l * min (max 1 s) (n : ℝ) ^ d k) := by
      rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcomp n hn y s hs).1 (by positivity)

theorem graphDoubling (hk : 2 ≤ k) : GraphDoubling k := by
  obtain ⟨M,hM,h⟩ := graphVolume_compare hk
  refine ⟨M * 2 ^ d k, one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (by norm_num)), ?_⟩
  intro n hn x r hr
  exact h 2 (by norm_num) n hn x x (2*r) r (by positivity) hr.le le_rfl

/-! ## Variance and edge normalizations -/

namespace GraphPI

variable {X : Type*}

lemma sum_sub_avg (S : Finset X) (f : X → ℝ) : ∑ x ∈ S, (f x - avg S f) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, avg, mul_div_cancel₀ _ hc, sub_self]

/-- Square completion, also valid for the empty set. -/
lemma sum_sq_sub (S : Finset X) (f : X → ℝ) (b : ℝ) :
    ∑ x ∈ S, (f x - b)^2 = varSum S f + S.card * (avg S f - b)^2 := by
  have he (x) : (f x - b)^2 = (f x - avg S f)^2 +
      2 * (avg S f - b) * (f x - avg S f) + (avg S f - b)^2 := by ring
  simp_rw [he, sum_add_distrib, ← mul_sum, sum_sub_avg, mul_zero, add_zero, sum_const,
    nsmul_eq_mul, varSum]

lemma varSum_nonneg (S : Finset X) (f : X → ℝ) : 0 ≤ varSum S f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma varSum_le (S : Finset X) (f : X → ℝ) (b : ℝ) :
    varSum S f ≤ ∑ x ∈ S, (f x - b)^2 := by
  rw [sum_sq_sub]
  exact le_add_of_nonneg_right (by positivity)

lemma subset_estimates {S T : Finset X} (h : S ⊆ T) (f : X → ℝ) :
    varSum S f ≤ varSum T f ∧ S.card * (avg S f - avg T f)^2 ≤ varSum T f := by
  have hb : (∑ x ∈ S, (f x - avg T f)^2) ≤ varSum T f :=
    sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _
  rw [sum_sq_sub] at hb
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans hb,
    (le_add_of_nonneg_left (varSum_nonneg S f)).trans hb⟩

lemma pair_sum (S : Finset X) (f : X → ℝ) :
    ∑ a ∈ S, ∑ b ∈ S, (f a - f b)^2 = 2 * S.card * varSum S f := by
  have he (a) : (∑ b ∈ S, (f a - f b)^2) =
      varSum S f + S.card * (f a - avg S f)^2 := by
    simp_rw [sub_sq_comm (f a), sum_sq_sub S f (f a)]
  simp_rw [he, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  unfold varSum
  ring

lemma rowEnergy_nonneg (S : Finset (Table k n)) (f : Table k n → ℝ) (x : Table k n) :
    0 ≤ rowEnergy S f x :=
  sum_nonneg fun _ _ => by split <;> positivity

lemma rowEnergy_edge {S : Finset (Table k n)} {x y : Table k n}
    (hy : y ∈ S) (hxy : Move x y) (f : Table k n → ℝ) :
    (f x - f y)^2 ≤ rowEnergy S f x := by
  unfold rowEnergy
  simpa only [ite_eq_left hxy] using single_le_sum
    (f := fun b => if Move x b then (f x - f b)^2 else 0)
    (fun b _ => by split <;> positivity) hy

end GraphPI

lemma graphEnergy_nonneg (S : Finset (Table k n)) (f : Table k n → ℝ) :
    0 ≤ graphEnergy S f :=
  div_nonneg (sum_nonneg fun _ _ => rowEnergy_nonneg ..) (by norm_num)

lemma graphEnergy_mono {S T : Finset (Table k n)} (h : S ⊆ T) (f : Table k n → ℝ) :
    graphEnergy S f ≤ graphEnergy T f := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (sum_le_sum (g := rowEnergy T f) fun x _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => rowEnergy_nonneg ..)
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by split <;> positivity

/-- The squared difference is well defined on unordered pairs. -/
def GraphPI.edgeSquare {X : Type*} (f : X → ℝ) : Sym2 X → ℝ :=
  Sym2.lift ⟨fun x y => (f x - f y)^2, fun x y => sub_sq_comm (f x) (f y)⟩

/-- The half-sum over ordered pairs is precisely the sum over the internal
edges of the simple graph, with no choices of orientations. -/
lemma graphEnergy_eq_edge_sum (S : Finset (Table k n)) (f : Table k n → ℝ) :
    graphEnergy S f = ∑ e ∈ S.sym2 with e ∈ (graph k n).edgeSet, edgeSquare f e := by
  let E := S.sym2.filter fun e => e ∈ (graph k n).edgeSet
  let q := fun p : Table k n × Table k n => s(p.1, p.2)
  rw [graphEnergy, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm, mul_sum]
  calc
    _ = ∑ p ∈ S ×ˢ S with q p ∈ E, edgeSquare f (q p) := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      simp only [E, q, mem_filter, mk_mem_sym2_iff, hx, hy, and_self, true_and,
        SimpleGraph.mem_edgeSet]
      rfl
    _ = _ := by
      rw [← sum_fiberwise_eq_sum_filter' (S ×ˢ S) E q (edgeSquare f)]
      refine sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hs,he⟩ := mem_filter.mp he
        obtain ⟨hx,hy⟩ := mk_mem_sym2_iff.mp hs
        have hne := (show (graph k n).Adj x y from he).ne
        have hf : ((S ×ˢ S).filter fun p => q p = s(x,y)) = {(x,y),(y,x)} := by
          ext ⟨a,b⟩
          simp only [q, mem_filter, mem_product, Sym2.eq_iff, mem_insert, mem_singleton,
            Prod.mk.injEq]
          refine ⟨And.right, fun h => ⟨?_, h⟩⟩
          rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption, by assumption⟩
        rw [hf, sum_const, card_pair (by simp [hne]), nsmul_eq_mul, Nat.cast_ofNat]

/-- Ordered pairs with the walk weights give exactly twice the single-edge
probability times the undirected energy. Holding steps contribute zero. -/
lemma K_energy_eq (S : Finset (Table k n)) (f : Table k n → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, K k n x y * (f y - f x)^2) = 2 * p k * graphEnergy S f := by
  rw [graphEnergy, show ∀ a : ℝ, 2 * p k * (a / 2) = p k * a by intro; ring, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [rowEnergy, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Move x y
  · rw [K_move h, ite_eq_left h, sub_sq_comm]
  by_cases e : x = y
  · subst y; simp
  simp [K, e, h]

namespace GraphPI

/-! ## Comparison along a shortest walk -/

/-- Group a shortest walk into at most `N` pieces of length at most `m`.
Every intermediate endpoint stays in the original ball. The same argument
will apply to point values and to averages over balls. -/
lemma chain (o : Table k n) (g : Table k n → ℝ) {v H : ℝ} (hv : 0 ≤ v)
    (m : ℕ) (step : ∀ x ∈ graphBall o r, ∀ y ∈ graphBall o r, (graph k n).dist x y ≤ m →
      v * (g x - g y)^2 ≤ H) (N : ℕ) (x : Table k n) (hx : x ∈ graphBall o r)
    (hn : (graph k n).dist o x ≤ N*m) :
    v * (g x - g o)^2 ≤ (N : ℝ)^2 * H := by
  have h := graph_connected k n
  induction N generalizing x with
  | zero =>
    have e := h.dist_eq_zero_iff.mp (show (graph k n).dist o x = 0 by simpa using hn)
    simp [e]
  | succ N ih =>
    obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist o x
    let y := p.getVert (N*m)
    have hy : (graph k n).dist o y ≤ min (N*m) ((graph k n).dist o x) := by
      simpa only [SimpleGraph.Walk.take_length, hp] using SimpleGraph.dist_le (p.take (N*m))
    have hyo : y ∈ graphBall o r := mem_graphBall.mpr
      ((Nat.cast_le.mpr (hy.trans (min_le_right ..))).trans (mem_graphBall.mp hx))
    have hd : (graph k n).dist x y ≤ m := by
      rw [SimpleGraph.dist_comm]
      refine (SimpleGraph.dist_le (p.drop (N*m))).trans ?_
      rw [SimpleGraph.Walk.drop_length, hp]
      rw [Nat.succ_mul] at hn
      omega
    have h₁ := step x hx y hyo hd
    have h₂ := ih y hyo (hy.trans (min_le_left ..))
    by_cases he : N = 0
    · subst N
      have e := h.dist_eq_zero_iff.mp (show (graph k n).dist o y = 0 by simpa using hy)
      simpa [← e] using h₁
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero he
    push_cast
    apply le_of_mul_le_mul_left _ hN
    linear_combination ((N : ℝ) + 1) * h₂ + ((N : ℝ) * (N + 1)) * h₁ +
      v * (sq_nonneg ((N : ℝ) * (g x - g y) - (g y - g o)))

/-- The cost of one bounded piece is paid by rows in a neighborhood of
its starting vertex, with both endpoints of every edge in `U`. -/
lemma short_path {x y : Table k n} {U : Finset (Table k n)} (hy : y ∈ graphBall x r)
    (hU : graphBall x r ⊆ U) (f : Table k n → ℝ) :
    (f y - f x)^2 ≤ r^2 * ∑ u ∈ graphBall x r, rowEnergy U f u := by
  let H := ∑ u ∈ graphBall x r, rowEnergy U f u
  have hH : 0 ≤ H := sum_nonneg fun _ _ => rowEnergy_nonneg ..
  have hstep (u) (hu : u ∈ graphBall x r) (v) (hv : v ∈ graphBall x r)
      (h : (graph k n).dist u v ≤ 1) : 1 * (f u - f v)^2 ≤ H := by
    rw [one_mul]
    rcases h.eq_or_lt with h | h
    · have e : Move u v := SimpleGraph.dist_eq_one_iff_adj.mp h
      exact (rowEnergy_edge (hU hv) e f).trans
        (single_le_sum (f := rowEnergy U f) (fun _ _ => rowEnergy_nonneg ..) hu)
    · have e := (graph_connected k n).dist_eq_zero_iff.mp
        (show (graph k n).dist u v = 0 by omega)
      simpa [e] using hH
  have hr := (Nat.cast_nonneg _).trans (mem_graphBall.mp hy)
  have h := chain x f zero_le_one 1 hstep ⌊r⌋₊ y hy
    (by rw [mul_one]; exact Nat.le_floor (mem_graphBall.mp hy))
  rw [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr) _) hH)

/-- Double counting rows of a family of finite sets. -/
lemma sum_membership {X Y : Type*} [DecidableEq Y] (S : Finset X) (U : Finset Y)
    (F : X → Finset Y) (hF : ∀ x ∈ S, F x ⊆ U) (w : Y → ℝ) :
    ∑ x ∈ S, ∑ y ∈ F x, w y =
      ∑ y ∈ U, ((S.filter fun x => y ∈ F x).card : ℝ) * w y := by
  calc
    _ = ∑ x ∈ S, ∑ y ∈ U, if y ∈ F x then w y else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hF x hx)]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma sum_overlap {X Y : Type*} [DecidableEq Y] (S : Finset X) (U : Finset Y)
    (F : X → Finset Y) (hF : ∀ x ∈ S, F x ⊆ U) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    {M : ℝ} (hM : ∀ y ∈ U, ((S.filter fun x => y ∈ F x).card : ℝ) ≤ M) :
    ∑ x ∈ S, ∑ y ∈ F x, w y ≤ M * ∑ y ∈ U, w y := by
  rw [sum_membership S U F hF, mul_sum]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hM y hy) (hw y)

/-! ## Common subdivision and multiplicity at a fixed index -/

variable {o a b : Table k n} {W L A : ℝ} {z : Table k n → Table k n → ℝ → Table k n}

lemma chord_inside (ha : a ∈ graphBall o r) (hb : b ∈ graphBall o r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (raw o) (chord a b t) ≤ 2 * r := by
  have h := dist_triangle (chord o o t) (chord a o t) (chord a b t)
  rw [chord_left o o a ht', chord_right a o b ht, chord_self] at h
  exact h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (raw_dist_le ha) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (raw_dist_le hb) ht)).trans_eq (by ring))

/-- A common parameter increment of at most `1/r` gives bounded graph steps. -/
lemma piece_length (hz : Rounds W z) (ha : a ∈ graphBall o r) (hb : b ∈ graphBall o r)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) (hstep : (s - t) * r ≤ 1)
    (hL : (k : ℝ) / 2 * (2 * W + 4) ≤ L) :
    z a b s ∈ graphBall (z a b t) L := by
  have hd : dist (raw a) (raw b) ≤ 4 * r :=
    (dist_triangle_left _ _ (raw o)).trans (by linarith [raw_dist_le ha, raw_dist_le hb])
  have he : dist (chord a b t) (chord a b s) ≤ 4 := by
    rw [chord_dist, abs_of_nonneg (sub_nonneg.mpr hts)]
    refine (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hts)).trans ?_
    linarith
  apply mem_graphBall.mpr
  refine (pathMetric k n _ _).2.trans (le_trans ?_ hL)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (dist_triangle4 _ (chord a b t) (chord a b s) _).trans ?_
  rw [dist_comm (chord a b s)]
  linarith [hz.near a b t ht (hts.trans hs), hz.near a b s (ht.trans hts) hs]

/-- All rows used by one piece lie in the expanded energy ball. -/
lemma piece_inside (hW : 0 < W) (hz : Rounds W z) (hr : 1 ≤ r)
    (ha : a ∈ graphBall o r) (hb : b ∈ graphBall o r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L)
    (hA : (k : ℝ) / 2 * (2 + W) + L ≤ A) :
    graphBall (z a b t) L ⊆ graphBall o (A*r) := by
  have he : z a b t ∈ graphBall o (k / 2 * ((2 + W) * r)) := by
    apply mem_graphBall.mpr
    refine (pathMetric k n _ _).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (dist_triangle_right _ _ (chord a b t)).trans ?_
    linarith [chord_inside ha hb ht ht', hz.near a b t ht ht',
      le_mul_of_one_le_right hW.le hr]
  refine inside he (le_trans ?_ (mul_le_mul_of_nonneg_right hA (zero_le_one.trans hr)))
  rw [add_mul _ L r, mul_assoc]
  exact add_le_add le_rfl (le_mul_of_one_le_right hL hr)

/-- Number of possible varying endpoints in a box of radius `4 (W + 2 L)`. -/
def pieceMultiplicity (k : ℕ) (W L : ℝ) := (2 * (4 * (W + 2 * L)) + 1) ^ d k

/-- If the varying endpoint has coefficient at least one half, all
candidates using a fixed row fit in one bounded box. -/
lemma piece_count (hk : 1 ≤ k) (hn : 1 ≤ n) (hW : 0 < W) (hL : 0 ≤ L)
    (Q : Finset (Table k n)) (c : Table k n → Table k n) (F : Table k n → E k)
    (hnear : ∀ a, dist (raw (c a)) (F a) ≤ W)
    (hsep : ∀ a b, dist (raw a) (raw b) / 2 ≤ dist (F a) (F b)) (u : Table k n) :
    ((Q.filter fun a => u ∈ graphBall (c a) L).card : ℝ) ≤
      pieceMultiplicity k W L := by
  unfold pieceMultiplicity
  refine card_le_of_raw_diam hk hn _ (by positivity) ?_
  have h (a) (ha : u ∈ graphBall (c a) L) : dist (F a) (raw u) ≤ W + 2*L :=
    (dist_triangle_left _ _ (raw (c a))).trans (add_le_add (hnear a) (raw_dist_le ha))
  intro a ha b hb
  linarith [hsep a b, dist_triangle_right (F a) (F b) (raw u),
    h a (mem_filter.mp ha).2, h b (mem_filter.mp hb).2]

/-- Before the midpoint, fix the right endpoint. After the midpoint,
fix the left one. Each piece index costs only a single factor of `|Q|`. -/
lemma piece_load (hk : 1 ≤ k) (hn : 1 ≤ n) (hW : 0 < W) (hz : Rounds W z) (hL : 0 ≤ L)
    (Q U : Finset (Table k n)) (w : Table k n → ℝ) (hw : ∀ u, 0 ≤ w u)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hin : ∀ a ∈ Q, ∀ b ∈ Q, graphBall (z a b t) L ⊆ U) :
    ∑ a ∈ Q, ∑ b ∈ Q, ∑ u ∈ graphBall (z a b t) L, w u ≤
      Q.card * (pieceMultiplicity k W L * ∑ u ∈ U, w u) := by
  rw [← nsmul_eq_mul, ← sum_const]
  rcases le_total t (1/2) with h | h
  · rw [sum_comm]
    refine sum_le_sum fun b hb => sum_overlap Q U (fun a => graphBall (z a b t) L)
      (fun a ha => hin a ha b hb) w hw (fun u _ => ?_)
    apply piece_count hk hn hW hL Q (fun a => z a b t) (fun a => chord a b t)
      (fun a => hz.near a b t ht ht')
    intro a c
    rw [chord_left a b c ht', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · refine sum_le_sum fun a ha => sum_overlap Q U (fun b => graphBall (z a b t) L)
      (hin a ha) w hw (fun u _ => ?_)
    apply piece_count hk hn hW hL Q (fun b => z a b t) (fun b => chord a b t)
      (fun b => hz.near a b t ht ht')
    intro b c
    rw [chord_right a b c ht, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

/-- Cauchy–Schwarz on a common subdivision. The factor `m^2` comes
from the path length and the number of different indices. -/
lemma subdivision {X : Type*} (Q : Finset X) (f : X → ℝ) (m : ℕ)
    (g : X → X → ℕ → ℝ) (h₀ : ∀ a b, g a b 0 = f a) (h₁ : ∀ a b, g a b m = f b)
    {H : ℝ} (h : ∀ i < m, ∑ a ∈ Q, ∑ b ∈ Q, (g a b (i+1) - g a b i)^2 ≤ H) :
    2 * Q.card * varSum Q f ≤ (m : ℝ)^2 * H := by
  have hpair (a b : X) : (f a - f b)^2 ≤
      m * ∑ i ∈ range m, (g a b (i+1) - g a b i)^2 := by
    rw [sub_sq_comm]
    have hc := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ))
      (fun i => g a b (i+1) - g a b i)
    simpa only [one_mul, one_pow, sum_range_sub (g a b), h₀, h₁, sum_const,
      card_range, nsmul_eq_mul, mul_one] using hc
  rw [← pair_sum]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hpair a b).trans ?_
  simp_rw [← mul_sum, sum_comm (s := Q) (t := range m)]
  rw [sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [card_range, nsmul_eq_mul] using
    sum_le_card_nsmul (range m)
      (fun i => ∑ a ∈ Q, ∑ b ∈ Q, (g a b (i+1) - g a b i)^2) H
      (fun i hi => h i (mem_range.mp hi))

lemma piece_energy (hk : 1 ≤ k) (hn : 1 ≤ n) (hW : 0 < W) (hz : Rounds W z)
    (hr : 1 ≤ r) (o : Table k n) (f : Table k n → ℝ)
    (hL : 0 ≤ L) (hstepL : (k : ℝ) / 2 * (2 * W + 4) ≤ L)
    (hA : (k : ℝ) / 2 * (2 + W) + L ≤ A)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) (hstep : (s - t) * r ≤ 1) :
    ∑ a ∈ graphBall o r, ∑ b ∈ graphBall o r, (f (z a b s) - f (z a b t))^2 ≤
      L^2 * (graphVolume o r * (pieceMultiplicity k W L *
        (2 * graphEnergy (graphBall o (A*r)) f))) := by
  let Q := graphBall o r
  let U := graphBall o (A*r)
  have hin (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) : graphBall (z a b t) L ⊆ U :=
    piece_inside hW hz hr ha hb ht (hts.trans hs) hL hA
  have he (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) :=
    short_path (piece_length hz ha hb ht hts hs hstep hstepL) (hin a ha b hb) f
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => he a ha b hb).trans ?_
  simp_rw [← mul_sum]
  rw [graphEnergy, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left
    (piece_load hk hn hW hz hL Q U (rowEnergy U f) (fun u => rowEnergy_nonneg ..)
      ht (hts.trans hs) hin) (sq_nonneg _)

lemma mesh {m i : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) (hi : i < m) :
    0 ≤ (i : ℝ) / m ∧ (i : ℝ) / m ≤ ((i+1 : ℕ) : ℝ) / m ∧
    ((i+1 : ℕ) : ℝ) / m ≤ 1 ∧ (((i+1 : ℕ) : ℝ) / m - (i : ℝ) / m) * r ≤ 1 := by
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by linarith) hm
  refine ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) hm0.le,
    (div_le_one hm0).mpr (by exact_mod_cast hi), ?_⟩
  rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, div_mul_eq_mul_div,
    one_mul, div_le_one hm0]
  exact hm

end GraphPI

/-- Lemma `largepi`. A bounded error per piece and a bounded multiplicity
per row give a quadratic, margin-independent estimate. -/
theorem largePI (hk : 2 ≤ k) : LargePI k := by
  obtain ⟨W,hW,hround⟩ := rounded_segments (show 1 ≤ k by omega)
  let L := (k : ℝ) / 2 * (2 * W + 4)
  let A := (k : ℝ) / 2 * (2 + W) + L + 2
  let T := pieceMultiplicity k W L
  have hL : 0 < L := by unfold L; positivity
  have hT : 0 < T := by unfold T pieceMultiplicity; positivity
  refine ⟨A, 4 * L^2 * T, le_add_of_nonneg_left (by positivity), by positivity, ?_⟩
  intro n hn o r hr f
  obtain ⟨z,hz⟩ := hround n hn
  let m := ⌈r⌉₊
  have hm : r ≤ (m : ℝ) := Nat.le_ceil _
  have hm0 : (0 : ℝ) < m := by linarith
  have hm2 : (m : ℝ) ≤ 2*r := by
    have : (m : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  let g := fun a b i => f (z a b ((i : ℕ) / (m : ℝ)))
  let E := graphEnergy (graphBall o (A*r)) f
  have hE : 0 ≤ E := graphEnergy_nonneg ..
  have hv := graphVolume_one_le o (show 0 ≤ r by linarith)
  have hV : 0 < graphVolume o r := zero_lt_one.trans_le hv
  have hpieces (i : ℕ) (hi : i < m) :
      ∑ a ∈ graphBall o r, ∑ b ∈ graphBall o r, (g a b (i+1) - g a b i)^2 ≤
        L^2 * (graphVolume o r * (T * (2 * E))) := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := mesh hr hm hi
    exact piece_energy (by omega) hn hW hz hr o f hL.le le_rfl
      (show (k : ℝ) / 2 * (2 + W) + L ≤ A from le_add_of_nonneg_right (by norm_num))
      h₀ h₁ h₂ h₃
  have h := subdivision (graphBall o r) f m g (by simp [g,hz.left])
    (by simp [g, div_self hm0.ne', hz.right]) hpieces
  apply le_of_mul_le_mul_left _ (show 0 < 2 * graphVolume o r by positivity)
  refine h.trans ?_
  calc
    _ ≤ (2*r)^2 * (L^2 * (graphVolume o r * (T * (2 * E)))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0.le hm2 _) (by positivity)
    _ = 2 * graphVolume o r * (4 * L^2 * T * r^2 * E) := by ring

namespace GraphPI

/-! ## Reducing the dilation to two -/

/-- Paths to the center suffice on bounded scales. We keep the factor
`graphVolume o r` here and bound it only in the small-radius case. -/
lemma center_bound (o : Table k n) (hr : 0 ≤ r) (f : Table k n → ℝ) :
    varSum (graphBall o r) f ≤
      2 * graphVolume o r * r^2 * graphEnergy (graphBall o (2*r)) f := by
  let U := graphBall o (2*r)
  have hU : graphBall o r ⊆ U := graphBall_mono o (by linarith)
  refine (varSum_le _ _ (f o)).trans ?_
  calc
    _ ≤ ∑ _y ∈ graphBall o r, r^2 * (2 * graphEnergy U f) := by
      refine sum_le_sum fun y hy => (short_path hy hU f).trans ?_
      rw [graphEnergy, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => rowEnergy_nonneg ..)) (sq_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, graphVolume]; unfold U; ring

/-- Sum over all centers within `r + s`. Each point of the radius-`r`
ball is then counted exactly as many times as its own radius-`s` volume,
including points on the outer boundary. -/
lemma patch (o : Table k n) {s B H : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hv : ∀ y : Table k n, graphVolume o (r+s) ≤ B * graphVolume y s)
    (w : Table k n → ℝ) (hw : ∀ y, 0 ≤ w y)
    (hloc : ∀ x ∈ graphBall o (r+s), ∑ y ∈ graphBall x s, w y ≤ H) :
    ∑ y ∈ graphBall o r, w y ≤ B * H := by
  let S := graphBall o (r+s)
  let F := fun x : Table k n => graphBall x s
  have he (y) (hy : y ∈ graphBall o r) :
      (S.filter fun x => y ∈ F x) = graphBall y s := by
    have hsub : graphBall y s ⊆ S := inside hy le_rfl
    ext x
    have hsym : y ∈ F x ↔ x ∈ graphBall y s := by
      simp only [F, mem_graphBall, SimpleGraph.dist_comm (u := x) (v := y)]
    rw [mem_filter, hsym]
    exact ⟨And.right, fun hx => ⟨hsub hx, hx⟩⟩
  have hsum : (∑ y ∈ graphBall o r, graphVolume y s * w y) ≤
      ∑ x ∈ S, ∑ y ∈ F x, w y := by
    rw [sum_membership S univ F (fun _ _ => subset_univ _) w]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (graphBall o r))
      (fun y _ _ => mul_nonneg (Nat.cast_nonneg _) (hw y)))
    exact le_of_eq (sum_congr rfl fun y hy => by rw [he y hy, graphVolume])
  have hpos : 0 < graphVolume o (r+s) :=
    zero_lt_one.trans_le (graphVolume_one_le o (add_nonneg hr hs))
  have htotal : (∑ x ∈ S, ∑ y ∈ F x, w y) ≤ graphVolume o (r+s) * H := by
    simpa only [nsmul_eq_mul, graphVolume, S] using
      sum_le_card_nsmul S (fun x => ∑ y ∈ F x, w y) H hloc
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ B * ∑ y ∈ graphBall o r, graphVolume y s * w y := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun y _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hv y) (hw y)
    _ ≤ B * (graphVolume o (r+s) * H) := mul_le_mul_of_nonneg_left (hsum.trans htotal) hB
    _ = _ := by ring

/-- Compare nearby means in a common ball of radius `2s`, chain them
along a shortest walk, then use the covering sum with one common mean. -/
lemma patch_means (o : Table k n) (f : Table k n → ℝ) {s B H : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hv : ∀ x : Table k n, graphVolume o (r+s) ≤ B * graphVolume x s ∧
      graphVolume x s ≤ B * graphVolume o (r+s))
    (N : ℕ) (hN : r+s ≤ (N : ℝ) * ⌊s⌋₊)
    (hloc : ∀ x ∈ graphBall o (r+s), varSum (graphBall x (2*s)) f ≤ H) :
    varSum (graphBall o r) f ≤ B * (H + B * ((N : ℝ)^2 * (4 * B * H))) := by
  let v := graphVolume o (r+s)
  let g := fun x : Table k n => avg (graphBall x s) f
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have hstep (x) (hx : x ∈ graphBall o (r+s)) (y) (_hy : y ∈ graphBall o (r+s))
      (hd : (graph k n).dist x y ≤ ⌊s⌋₊) : v * (g x - g y)^2 ≤ 4 * B * H := by
    let U := graphBall x (2*s)
    have hyx : y ∈ graphBall x s :=
      mem_graphBall.mpr ((Nat.cast_le.mpr hd).trans (Nat.floor_le hs))
    have hb (u) (hu : graphBall u s ⊆ U) : v * (g u - avg U f)^2 ≤ B * H := by
      refine (mul_le_mul_of_nonneg_right (hv u).1 (sq_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((subset_estimates hu f).2.trans (hloc x hx)) hB
    have hx' := hb x (graphBall_mono x (by linarith))
    have hy' := hb y (inside hyx (by linarith))
    linear_combination 2 * hx' + 2 * hy' + v * sq_nonneg (g x + g y - 2 * avg U f)
  refine (varSum_le _ f (g o)).trans
    (patch o hr hs hB (fun y => (hv y).1) _ (fun _ => sq_nonneg _) ?_)
  intro x hx
  have hd : (graph k n).dist o x ≤ N * ⌊s⌋₊ := by
    exact_mod_cast (mem_graphBall.mp hx).trans hN
  have hchain := chain o g hv0 ⌊s⌋₊ hstep N x hx hd
  rw [sum_sq_sub]
  have hsub : graphBall x s ⊆ graphBall x (2*s) := graphBall_mono x (by linarith)
  refine add_le_add ((subset_estimates hsub f).1.trans (hloc x hx))
    ((mul_le_mul_of_nonneg_right (hv x).2 (sq_nonneg _)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hchain hB

lemma chain_length {A s : ℝ} (hA : 2 ≤ A) (hs : 1 ≤ s) (hrs : r+s ≤ 8*A*s) :
    r+s ≤ (⌈16*A⌉₊ : ℝ) * ⌊s⌋₊ := by
  have hfloor : (1 : ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff s).mpr hs
  calc
    _ ≤ 8*A*s := hrs
    _ ≤ 8*A*(2*⌊s⌋₊) :=
      mul_le_mul_of_nonneg_left (by linarith [Nat.lt_floor_add_one s]) (by linarith)
    _ = 16*A*⌊s⌋₊ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

end GraphPI

/-- Proposition `graphpi`. The radius of the energy ball is exactly twice
the original radius, even at zero and above the graph diameter. -/
theorem localPI2 (hk : 2 ≤ k) : LocalPI2 k := by
  obtain ⟨A,C,hA,hC,hweak⟩ := largePI hk
  obtain ⟨M,hM,hcompare⟩ := graphVolume_compare hk
  have hA0 : 0 < A := by linarith
  have hM0 : 0 < M := by linarith
  have hscale : 1 ≤ 8*A := by linarith
  let B := M * (8*A)^d k
  let N := ⌈16*A⌉₊
  let P := max (2*B) (B * (C + B * ((N : ℝ)^2 * (4*B*C))))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨P, lt_of_lt_of_le (by positivity : 0 < 2*B) (le_max_left ..), ?_⟩
  intro n hn o r hr f
  let E := graphEnergy (graphBall o (2*r)) f
  have hE : 0 ≤ E := graphEnergy_nonneg ..
  have hcost (D : ℝ) (hD : D ≤ P) : D * r^2 * E ≤ P * r^2 * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg _)) hE
  have hvol := hcompare (8*A) hscale n hn
  by_cases h : r < 4*A
  · have hv : graphVolume o r ≤ B := by
      have he := hvol o o r (1/2) hr (by norm_num) (by linarith)
      rw [graphVolume_eq_one (r := 1/2) o (by norm_num) (by norm_num), mul_one] at he
      exact he
    exact (center_bound o hr f).trans (hcost _ ((mul_le_mul_of_nonneg_left hv
      (by norm_num : (0 : ℝ) ≤ 2)).trans (le_max_left ..)))
  let s := r / (4*A)
  have hs1 : 1 ≤ s := (one_le_div (by positivity)).mpr (le_of_not_gt h)
  have hs : 0 ≤ s := zero_le_one.trans hs1
  have he : 4*A*s = r := mul_div_cancel₀ _ (by positivity)
  have h₂ : 2*s ≤ r := by nlinarith
  have hrs : r+s ≤ 8*A*s := by linarith
  have hv (x : Table k n) : graphVolume o (r+s) ≤ B * graphVolume x s ∧
      graphVolume x s ≤ B * graphVolume o (r+s) :=
    ⟨hvol o x _ _ (by positivity) hs hrs, hvol x o _ _ hs (by positivity)
      ((le_add_of_nonneg_left hr).trans (le_mul_of_one_le_left (by positivity) hscale))⟩
  have hloc (x) (hx : x ∈ graphBall o (r+s)) :
      varSum (graphBall x (2*s)) f ≤ C * r^2 * E := by
    have hsub : graphBall x (A*(2*s)) ⊆ graphBall o (2*r) := inside hx (by linarith)
    refine (hweak n hn x (2*s) (by linarith) f).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) hC.le)
      (graphEnergy_mono hsub f) (graphEnergy_nonneg ..) (by positivity)
  refine (patch_means o f hr hs hB.le hv N (chain_length hA hs1 hrs) hloc).trans ?_
  exact le_trans (le_of_eq (by ring)) (hcost _ (le_max_right ..))

/-- The ordered-pair convention used by the weighted product estimate.
The factor is independent of the margin since `p` only depends on `k`. -/
theorem localPI2_weighted (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (x : Table k n) (r : ℝ), 0 ≤ r →
      ∀ f : Table k n → ℝ,
        varSum (graphBall x r) f ≤ C * r^2 *
          ∑ a ∈ graphBall x (2*r), ∑ b ∈ graphBall x (2*r), K k n a b * (f b - f a)^2 := by
  obtain ⟨C,hC,h⟩ := localPI2 hk
  have hp := p_pos hk
  refine ⟨C / (2 * p k), by positivity, ?_⟩
  intro n hn x r hr f
  rw [K_energy_eq]
  exact (h n hn x r hr f).trans_eq (by field_simp)

/-- Ticket 45, with uniform constants in all four statements. -/
theorem graphPI_spec (hk : 2 ≤ k) :
    BallGrowth k ∧ GraphDoubling k ∧ LargePI k ∧ LocalPI2 k :=
  ⟨ballGrowth hk, graphDoubling hk, largePI hk, localPI2 hk⟩

end BirkhoffMix
