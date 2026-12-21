module
public import BirkhoffMix.Delmotte.WeightedPI
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
namespace BirkhoffMix
open scoped BigOperators Classical

private lemma chain_square_bound (a : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    (z-a n)^2 ≤ (n+1 : ℕ) * ((z-a 0)^2 + ∑ j ∈ Finset.range n, (a j-a (j+1))^2) := by
  let d : ℕ → ℝ
    | 0 => z-a 0
    | j+1 => a j-a (j+1)
  have hsum : ∀ m, (∑ j ∈ Finset.range (m+1), d j) = z-a m := by
    intro m
    induction m with
    | zero => simp [d]
    | succ m ih => rw [Finset.sum_range_succ, ih]; dsimp [d]; ring
  have hh := sq_sum_le_card_mul_sum_sq (s := Finset.range (n+1)) (f := d)
  rw [hsum] at hh
  simpa only [Finset.card_range, Finset.sum_range_succ', d, add_comm] using hh

private lemma sum_le_finite_cover {V ι : Type*} (B : Finset V) (I : Finset ι)
    (S : ι → Finset V) (v : V → ℝ) (hn : ∀ x, 0 ≤ v x)
    (hsub : ∀ i ∈ I, S i ⊆ B)
    (hcover : ∀ x ∈ B, v x ≠ 0 → ∃ i ∈ I, x ∈ S i) :
    ∑ x ∈ B, v x ≤ ∑ i ∈ I, ∑ x ∈ S i, v x := by
  have hpoint : ∀ x ∈ B, v x ≤ ∑ i ∈ I, if x ∈ S i then v x else 0 := by
    intro x hx
    by_cases hv : v x = 0
    · simp [hv]
    · obtain ⟨i, hi, hxi⟩ := hcover x hx hv
      simpa only [ite_eq_left hxi] using
        (Finset.single_le_sum (s := I) (f := fun j ↦ if x ∈ S j then v x else 0)
          (fun j _ ↦ by split; exact hn x; exact le_rfl) hi)
  calc
    _ ≤ ∑ x ∈ B, ∑ i ∈ I, if x ∈ S i then v x else 0 := Finset.sum_le_sum hpoint
    _ = ∑ i ∈ I, ∑ x ∈ B, if x ∈ S i then v x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hs := Finset.sum_subset (hsub i hi)
        (f := fun x ↦ if x ∈ S i then v x else 0) (fun x _ hx ↦ by simp [hx])
      rw [← hs]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]

namespace DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

def cutoffMassOn (o : V) (R : ℕ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, G.mass x * G.cutoffSq o R x

def cutoffMeanOn (o : V) (R : ℕ) (S : Finset V) (f : V → ℝ) : ℝ :=
  (∑ x ∈ S, G.mass x * G.cutoffSq o R x * f x) / G.cutoffMassOn o R S

def cutoffVarianceOn (o : V) (R : ℕ) (S : Finset V) (f : V → ℝ) : ℝ :=
  ∑ x ∈ S, G.mass x * G.cutoffSq o R x * (f x - G.cutoffMeanOn o R S f)^2

def cutoffEnergyOn (o : V) (R : ℕ) (S : Finset V) (f : V → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S,
    G.weight x y * min (G.cutoffSq o R x) (G.cutoffSq o R y) * (f y-f x)^2

lemma cutoffMassOn_nonneg (o : V) (R : ℕ) (S : Finset V) :
    0 ≤ G.cutoffMassOn o R S :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (G.mass_nonneg x) (sq_nonneg _)

lemma cutoffVarianceOn_nonneg (o : V) (R : ℕ) (S : Finset V) (f : V → ℝ) :
    0 ≤ G.cutoffVarianceOn o R S f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg
    (mul_nonneg (G.mass_nonneg x) (sq_nonneg _)) (sq_nonneg _)

lemma cutoffEnergyOn_nonneg (o : V) (R : ℕ) (S : Finset V) (f : V → ℝ) :
    0 ≤ G.cutoffEnergyOn o R S f :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg
    (mul_nonneg (G.weight_nonneg x y) (le_min (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)

lemma cutoffEnergyOn_mono (o : V) (R : ℕ) {S T : Finset V} (hST : S ⊆ T) (f : V → ℝ) :
    G.cutoffEnergyOn o R S f ≤ G.cutoffEnergyOn o R T f := by
  let e (x y : V) := G.weight x y * min (G.cutoffSq o R x) (G.cutoffSq o R y) * (f y-f x)^2
  have hn : ∀ x y, 0 ≤ e x y := fun x y ↦ mul_nonneg
    (mul_nonneg (G.weight_nonneg x y) (le_min (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
  exact (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hST
    (fun y _ _ ↦ hn x y)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hST (fun x _ _ ↦ Finset.sum_nonneg fun y _ ↦ hn x y))

theorem cutoffMeanOn_minimizes (o : V) (R : ℕ) (S : Finset V) (f : V → ℝ)
    (hS : 0 < G.cutoffMassOn o R S) (a : ℝ) :
    G.cutoffVarianceOn o R S f ≤ ∑ x ∈ S, G.mass x * G.cutoffSq o R x * (f x-a)^2 := by
  let w (x : V) := G.mass x * G.cutoffSq o R x
  let b := G.cutoffMeanOn o R S f
  have hn (x : V) : 0 ≤ w x := mul_nonneg (G.mass_nonneg x) (sq_nonneg _)
  have hz : ∑ x ∈ S, w x * (f x-b) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hS.ne').symm
  calc
    _ ≤ ∑ x ∈ S, (w x * (f x-b)^2 + w x * (b-a)^2) :=
      Finset.sum_le_sum fun x _ ↦ le_add_of_nonneg_right (mul_nonneg (hn x) (sq_nonneg _))
    _ = ∑ x ∈ S, (w x * (f x-b)^2 + w x * (b-a)^2 + 2*(b-a)*(w x*(f x-b))) := by
      conv_rhs => rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]
    _ = _ := Finset.sum_congr rfl fun x _ ↦ by dsimp [w]; ring

/-- The radial weight on a ball whose doubled radius is at most half the
distance to the outer boundary varies by a factor at most nine. -/
theorem cutoffSq_local_comparison {o x y : V} {R : ℕ} (hR : 0 < R)
    {ρ : ℝ} (hρ : 0 < ρ) (hroom : 4*ρ ≤ (R : ℝ)-G.distance o x)
    (hy : y ∈ G.ball x (2*ρ)) :
    y ∈ G.ball o R ∧
      (((R : ℝ)-G.distance o x)/(2*R))^2 ≤ G.cutoffSq o R y ∧
      G.cutoffSq o R y ≤ 9*(((R : ℝ)-G.distance o x)/(2*R))^2 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hxy := G.mem_ball.mp hy
  have htri : (G.distance o y : ℝ) ≤ G.distance o x + (G.distance x y : ℝ) := by
    exact_mod_cast G.connected_graph.dist_triangle (u := o) (v := x) (w := y)
  have htri' : (G.distance o x : ℝ) ≤ G.distance o y + (G.distance x y : ℝ) := by
    have hh := G.connected_graph.dist_triangle (u := o) (v := y) (w := x)
    rw [G.graph.dist_comm (u := y) (v := x)] at hh
    exact_mod_cast hh
  have hdepth : 0 < (R : ℝ)-G.distance o x := by linarith
  have hlo : ((R : ℝ)-G.distance o x)/(2*R) ≤ 1-(G.distance o y : ℝ)/R := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*R)).mpr
    field_simp
    nlinarith only [hroom, hxy, htri]
  have hhi : 1-(G.distance o y : ℝ)/R ≤ 3*(((R : ℝ)-G.distance o x)/(2*R)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2*R)).mpr
    field_simp
    nlinarith only [hroom, hxy, htri']
  have hbase : 0 ≤ ((R : ℝ)-G.distance o x)/(2*R) := by positivity
  refine ⟨G.mem_ball.mpr (by linarith), pow_le_pow_left₀ hbase hlo 2, ?_⟩
  have hh := pow_le_pow_left₀ (hbase.trans hlo) hhi 2
  dsimp [cutoffSq]
  nlinarith only [hh]

lemma cutoffSq_boundary {o y : V} {R : ℕ} (hR : 0 < R) (hy : G.distance o y = R) :
    G.cutoffSq o R y = 0 := by
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  simp [cutoffSq, hy, hR']

/-- The radius-one ball has just one vertex of positive cutoff weight. Its
weighted variance vanishes even when the ball has nontrivial boundary. -/
theorem cutoffVariance_radius_one (o : V) (f : V → ℝ) (ho : 0 < G.weight o o) :
    G.cutoffVarianceOn o 1 (G.ball o 1) f = 0 := by
  have hh := G.cutoffMean_minimizes o 1 f ho (f o)
  simp only [Nat.cast_one] at hh
  have hz : (∑ y ∈ G.ball o 1, G.mass y * G.cutoffSq o 1 y * (f y-f o)^2) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    by_cases he : y = o
    · simp [he]
    · have hd : G.distance o y ≠ 0 := by
        intro hh
        exact he ((G.connected_graph.dist_eq_zero_iff).mp hh).symm
      have hd' : G.distance o y ≤ 1 := by exact_mod_cast G.mem_ball.mp hy
      rw [G.cutoffSq_boundary (by omega : 0 < (1 : ℕ)) (by omega)]
      ring
  rw [hz] at hh
  refine le_antisymm ?_ (G.cutoffVarianceOn_nonneg o 1 _ f)
  simpa only [cutoffVarianceOn, cutoffMeanOn, cutoffMassOn, cutoffMean, Nat.cast_one] using hh

/-- The overlap controls the difference of weighted averages, without any
positivity assumption on the overlap mass or either denominator. -/
theorem cutoffMeanOn_difference (o : V) (R : ℕ) (S T : Finset V) (f : V → ℝ) :
    G.cutoffMassOn o R (S ∩ T) *
        (G.cutoffMeanOn o R S f - G.cutoffMeanOn o R T f)^2 ≤
      2 * (G.cutoffVarianceOn o R S f + G.cutoffVarianceOn o R T f) := by
  let w (x : V) := G.mass x * G.cutoffSq o R x
  let a := G.cutoffMeanOn o R S f
  let b := G.cutoffMeanOn o R T f
  have hn (x : V) : 0 ≤ w x := mul_nonneg (G.mass_nonneg x) (sq_nonneg _)
  have hS : (∑ x ∈ S ∩ T, w x*(f x-a)^2) ≤ G.cutoffVarianceOn o R S f :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      (fun x _ _ ↦ mul_nonneg (hn x) (sq_nonneg _))
  have hT : (∑ x ∈ S ∩ T, w x*(f x-b)^2) ≤ G.cutoffVarianceOn o R T f :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun x _ _ ↦ mul_nonneg (hn x) (sq_nonneg _))
  calc
    _ = ∑ x ∈ S ∩ T, w x*(a-b)^2 := by rw [← Finset.sum_mul]; rfl
    _ ≤ ∑ x ∈ S ∩ T, 2*(w x*(f x-a)^2+w x*(f x-b)^2) := by
      apply Finset.sum_le_sum
      intro x hx
      have hh : (a-b)^2 ≤ 2*((f x-a)^2+(f x-b)^2) := by
        nlinarith only [sq_nonneg ((f x-a)+(f x-b))]
      have hh' := mul_le_mul_of_nonneg_left hh (hn x)
      nlinarith only [hh']
    _ = 2*((∑ x ∈ S ∩ T, w x*(f x-a)^2)+(∑ x ∈ S ∩ T, w x*(f x-b)^2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by linarith only [hS, hT]

/-- Finite-cover gluing before the geometric overlap and descendant estimates.
Each chain starts at its cover element and ends at one common root. -/
theorem cutoff_cover_chain_bound {ι : Type*} (o : V) (R : ℕ) (f : V → ℝ)
    (ho : 0 < G.weight o o) (I : Finset ι) (S : ι → Finset V)
    (root : ι) (chain : ι → ℕ → ι) (depth : ι → ℕ)
    (hsub : ∀ i ∈ I, S i ⊆ G.ball o R)
    (hcover : ∀ x ∈ G.ball o R, G.cutoffSq o R x ≠ 0 → ∃ i ∈ I, x ∈ S i)
    (hfirst : ∀ i ∈ I, chain i 0 = i) (hlast : ∀ i ∈ I, chain i (depth i) = root) :
    G.cutoffVarianceOn o R (G.ball o R) f ≤
      ∑ i ∈ I, (depth i+1 : ℕ) * (G.cutoffVarianceOn o R (S i) f +
        G.cutoffMassOn o R (S i) * ∑ j ∈ Finset.range (depth i),
          (G.cutoffMeanOn o R (S (chain i j)) f -
            G.cutoffMeanOn o R (S (chain i (j+1))) f)^2) := by
  let w (x : V) := G.mass x * G.cutoffSq o R x
  let a (i : ι) := G.cutoffMeanOn o R (S i) f
  have hn (x : V) : 0 ≤ w x := mul_nonneg (G.mass_nonneg x) (sq_nonneg _)
  apply (G.cutoffMean_minimizes o R f ho (a root)).trans
  have hcov : ∀ x ∈ G.ball o R, w x*(f x-a root)^2 ≠ 0 → ∃ i ∈ I, x ∈ S i := by
    intro x hx hh
    apply hcover x hx
    intro he
    exact hh (by simp [w, he])
  apply (sum_le_finite_cover (G.ball o R) I S (fun x ↦ w x*(f x-a root)^2)
    (fun x ↦ mul_nonneg (hn x) (sq_nonneg _)) hsub hcov).trans
  apply Finset.sum_le_sum
  intro i hi
  have hpoint (x : V) := chain_square_bound (fun j ↦ a (chain i j)) (f x) (depth i)
  simp only [hfirst i hi, hlast i hi] at hpoint
  calc
    _ ≤ ∑ x ∈ S i, w x * ((depth i+1 : ℕ) * ((f x-a i)^2 +
        ∑ j ∈ Finset.range (depth i), (a (chain i j)-a (chain i (j+1)))^2)) :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpoint x) (hn x)
    _ = _ := by
      rw [cutoffVarianceOn, cutoffMassOn, Finset.sum_mul, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold w a
      ring

/-- The algebraic part of Lemma 2.3: local variance bounds and positive overlap
masses control the full weighted variance along any finite covering tree. -/
theorem cutoff_cover_bound {ι : Type*} (o : V) (R : ℕ) (f : V → ℝ)
    (ho : 0 < G.weight o o) (I : Finset ι) (S : ι → Finset V)
    (root : ι) (chain : ι → ℕ → ι) (depth : ι → ℕ) (Q : ι → ℝ)
    (hsub : ∀ i ∈ I, S i ⊆ G.ball o R)
    (hcover : ∀ x ∈ G.ball o R, G.cutoffSq o R x ≠ 0 → ∃ i ∈ I, x ∈ S i)
    (hfirst : ∀ i ∈ I, chain i 0 = i) (hlast : ∀ i ∈ I, chain i (depth i) = root)
    (hQ : ∀ i, G.cutoffVarianceOn o R (S i) f ≤ Q i)
    (hover : ∀ i ∈ I, ∀ j < depth i,
      0 < G.cutoffMassOn o R (S (chain i j) ∩ S (chain i (j+1)))) :
    G.cutoffVarianceOn o R (G.ball o R) f ≤
      ∑ i ∈ I, (depth i+1 : ℕ) * (Q i + G.cutoffMassOn o R (S i) *
        ∑ j ∈ Finset.range (depth i),
          2*(Q (chain i j)+Q (chain i (j+1))) /
            G.cutoffMassOn o R (S (chain i j) ∩ S (chain i (j+1)))) := by
  apply (G.cutoff_cover_chain_bound o R f ho I S root chain depth hsub hcover hfirst hlast).trans
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add (hQ i)
  apply mul_le_mul_of_nonneg_left _ (G.cutoffMassOn_nonneg o R _)
  apply Finset.sum_le_sum
  intro j hj
  apply (le_div_iff₀ (hover i hi j (Finset.mem_range.mp hj))).mpr
  have hh := G.cutoffMeanOn_difference o R (S (chain i j)) (S (chain i (j+1))) f
  have h1 := hQ (chain i j)
  have h2 := hQ (chain i (j+1))
  nlinarith only [hh, h1, h2]

end DelmotteGraph

namespace InfiniteGraphHyp
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
include h

/-- Local weighted PI with the original doubled energy ball. The geometric
room condition proves that every energy endpoint is inside the outer ball. -/
theorem weighted_local_poincare (hP : 0 ≤ P) {o x : V} {R : ℕ} (hR : 0 < R)
    {ρ : ℝ} (hρ : 0 < ρ) (hroom : 4*ρ ≤ (R : ℝ)-G.distance o x) (f : V → ℝ) :
    G.cutoffVarianceOn o R (G.ball x ρ) f ≤
      9*P*ρ^2 * G.cutoffEnergyOn o R (G.ball x (2*ρ)) f := by
  let c : ℝ := (((R : ℝ)-G.distance o x)/(2*R))^2
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hd : 0 < (R : ℝ)-G.distance o x := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hcomp := fun y hy ↦ G.cutoffSq_local_comparison hR hρ hroom (y := y) hy
  have hball : G.ball x ρ ⊆ G.ball x (2*ρ) := G.ball_mono (by linarith)
  have hmass : 0 < G.cutoffMassOn o R (G.ball x ρ) := by
    apply Finset.sum_pos' (fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _))
    have hx : x ∈ G.ball x ρ := by simp [DelmotteGraph.distance, hρ.le]
    refine ⟨x, hx, mul_pos (G.mass_pos (h.loops x).1) ?_⟩
    exact hc.trans_le (hcomp x (hball hx)).2.1
  have henergy : c * G.energy (G.ball x (2*ρ)) f ≤
      G.cutoffEnergyOn o R (G.ball x (2*ρ)) f := by
    simp only [DelmotteGraph.energy, DelmotteGraph.cutoffEnergyOn, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    have hmin : c ≤ min (G.cutoffSq o R y) (G.cutoffSq o R z) :=
      le_min (hcomp y hy).2.1 (hcomp z hz).2.1
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmin (G.weight_nonneg y z)) (sq_nonneg (f z-f y))
    simpa only [mul_left_comm, mul_assoc] using hh
  have hvar : G.cutoffVarianceOn o R (G.ball x ρ) f ≤
      (9*c) * (P*ρ^2 * G.energy (G.ball x (2*ρ)) f) := by
    apply (G.cutoffMeanOn_minimizes o R _ f hmass (G.average x ρ f)).trans
    calc
      _ ≤ (9*c) * (∑ y ∈ G.ball x ρ, G.mass y * (f y-G.average x ρ f)^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro y hy
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcomp y (hball hy)).2.2 (G.mass_nonneg y))
          (sq_nonneg (f y-G.average x ρ f))
        simpa only [mul_left_comm, mul_assoc] using hh
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.poincare x ρ f hρ) (by positivity)
  calc
    _ ≤ (9*P*ρ^2) * (c*G.energy (G.ball x (2*ρ)) f) := by
      convert hvar using 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by positivity)

end InfiniteGraphHyp
end BirkhoffMix
