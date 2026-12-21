module
public import BirkhoffMix.ProductWalk

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Finset Real
open scoped Classical
variable {k n m : ℕ}

/-- Counting volume, definitionally equal to graphVolume in GraphPI. -/
abbrev downVolume (z : Table k n) (R : ℝ) : ℝ :=
  (univ.filter fun w => ((graph k n).dist z w : ℝ) ≤ R).card

def ProductGaussian (k : ℕ) : Prop :=
  ∃ (hk : 2 ≤ k) (cl Cl Cr cr : ℝ), 0 < cl ∧ 0 < Cl ∧ 0 < Cr ∧ 0 < cr ∧
    ∀ n : ℕ, 0 < n → Gaussian (liftFamily hk n) cl Cl Cr cr

def FiniteGaussian (k : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m →
    ∀ z w : Table k n,
      let r := (graph k n).dist z w
      let V := downVolume z (sqrt m)
      let q := (r : ℝ)^2 / m
      (r ≤ m → c / V * exp (-C * q) ≤ (K k n ^ m) z w ∧
        (K k n ^ m) z w ≤ C / V * exp (-c * q)) ∧
      (m < r → (K k n ^ m) z w = 0)

namespace GaussianDown

/-- The lazy height walk adds exactly 1/2 to its second moment at each step. -/
theorem height_second (m : ℕ) (i : ℤ) :
    HasSum (fun j : ℤ => LPower m i j * (j : ℝ)^2) ((i : ℝ)^2 + m/2) := by
  induction m generalizing i with
  | zero =>
    have e : (fun j : ℤ => LPower 0 i j * (j : ℝ)^2) =
        fun j => if j = i then (i : ℝ)^2 else 0 := by
      ext j
      by_cases hj : j = i
      · simp [LPower,hj]
      simp [LPower,hj,Ne.symm hj]
    rw [e]
    simpa using hasSum_ite_eq i ((i : ℝ)^2)
  | succ m ih =>
    have h : HasSum (fun j : ℤ => ∑ z ∈ heightRow i, L i z * (LPower m z j * (j : ℝ)^2))
        (∑ z ∈ heightRow i, L i z * ((z : ℝ)^2 + m/2)) :=
      hasSum_sum fun z _ => (ih z).mul_left _
    simp only [LPower, sum_mul, mul_assoc]
    convert h using 1
    rw [heightRow, sum_insert (by simp; omega), sum_insert (by simp), sum_singleton]
    norm_num [L, show i ≠ i-1 by omega, show i ≠ i+1 by omega]
    ring

lemma mem_center (j : ℤ) (m : ℕ) :
    j ∈ heightBall 0 (sqrt m) ↔ (j.natAbs : ℝ) ≤ sqrt m := by
  rw [← Nat.le_floor_iff (sqrt_nonneg _), heightBall, mem_Icc]
  omega

private lemma central_compare {f : ℤ → ℝ} {p : ℝ} (hm : 0 < m)
    (hn : ∀ j, 0 ≤ f j) (h : HasSum f p)
    (h2 : HasSum (fun j => f j * (j : ℝ)^2) (p * (m / 2 : ℝ))) :
    p / 2 ≤ ∑ j ∈ heightBall 0 (sqrt m), f j ∧
      ∑ j ∈ heightBall 0 (sqrt m), f j ≤ p := by
  let S := heightBall 0 (sqrt m)
  let g := fun j => if j ∈ S then f j else 0
  have hg : HasSum g (∑ j ∈ S, f j) := by
    have e : ∑ j ∈ S, f j = ∑ j ∈ S, g j :=
      sum_congr rfl fun j hj => by simp [g,hj]
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun j hj => by simp [g,hj]
  refine ⟨?_, hasSum_le (fun j => by unfold g; split <;> simp [hn]) hg h⟩
  have mp : 0 < (m : ℝ) := by positivity
  have H : (m : ℝ) * p - p * (m / 2 : ℝ) ≤ m * ∑ j ∈ S, f j := by
    refine hasSum_le ?_ ((h.mul_left (m : ℝ)).sub h2) (hg.mul_left (m : ℝ))
    intro j
    change (m : ℝ) * f j - f j * (j : ℝ)^2 ≤ m * g j
    by_cases hj : j ∈ S
    · rw [show g j = f j from ite_eq_left hj]
      exact sub_le_self _ (mul_nonneg (hn j) (sq_nonneg _))
    rw [show g j = 0 from ite_eq_right hj, mul_zero, sub_nonpos, mul_comm (m : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hn j)
    have hx : sqrt m < (j.natAbs : ℝ) := lt_of_not_ge (mt (mem_center j m).mpr hj)
    have he : (j.natAbs : ℝ)^2 = (j : ℝ)^2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    nlinarith [sq_sqrt (show 0 ≤ (m : ℝ) by positivity), sqrt_nonneg (m : ℝ)]
  apply le_of_mul_le_mul_left _ mp
  change _ ≤ (m : ℝ) * ∑ j ∈ S, f j
  linarith

theorem central_mass (hk : 2 ≤ k) (hm : 0 < m) (z w : Table k n) :
    let S := heightBall 0 (sqrt m)
    let f := fun j => (liftFamily hk n).power m (z,0) (w,j)
    (K k n ^ m) z w / 2 ≤ ∑ j ∈ S, f j ∧ ∑ j ∈ S, f j ≤ (K k n ^ m) z w := by
  refine central_compare hm (fun _ => InfiniteGraphHyp.power_nonneg _ _ _ _)
    (lift_marginal hk m (z,0) w) ?_
  simp only [lift_power,mul_assoc]
  simpa using (height_second m 0).mul_left ((K k n ^ m) z w)

theorem unreachable (hk : 2 ≤ k) {z w : Table k n} (hr : m < (graph k n).dist z w) :
    (K k n ^ m) z w = 0 := by
  have H := lift_marginal hk m (z,0) w
  have e (j : ℤ) : (liftFamily hk n).power m (z,0) (w,j) = 0 :=
    (liftFamily hk n).power_eq_zero_of_lt_distance (by
      rw [lift_distance]; exact hr.trans_le (le_max_left _ _))
  simp_rw [e] at H
  exact H.unique hasSum_zero


lemma volume_eq (hk : 2 ≤ k) (z : Table k n) (R : ℝ) :
    (liftFamily hk n).volume (z,0) R = downVolume z R * (heightBall 0 R).card := by
  simp [DelmotteGraph.volume,lift_ball,downVolume]

lemma central_distance (hk : 2 ≤ k) {z w : Table k n} (hr : (graph k n).dist z w ≤ m)
    (hm : 0 < m) {j : ℤ} (hj : j ∈ heightBall 0 (sqrt m)) :
    let d := (liftFamily hk n).distance (z,0) (w,j)
    let q := ((graph k n).dist z w : ℝ)^2 / m
    d ≤ m ∧ q ≤ (d : ℝ)^2/m ∧ (d : ℝ)^2/m ≤ q+1 := by
  simp only [lift_distance, zero_sub, Int.natAbs_neg, Nat.cast_max]
  have hp : 0 < (m : ℝ) := by positivity
  have he := sq_sqrt hp.le
  have hj' := (mem_center j m).mp hj
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hjm : j.natAbs ≤ m := by
    have h : sqrt m ≤ (m : ℝ) := by nlinarith
    exact_mod_cast hj'.trans h
  refine ⟨max_le hr hjm, div_le_div_of_nonneg_right ?_ hp.le, ?_⟩
  · exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
  rcases le_total (j.natAbs : ℝ) ((graph k n).dist z w : ℝ) with h|h
  · rw [max_eq_left h]; linarith
  rw [max_eq_right h]
  exact (pow_le_pow_left₀ (by positivity) hj' 2).trans (by rw [he]; exact le_add_of_nonneg_left (sq_nonneg _))

variable {cl Cl Cr cr : ℝ}

/-- The same central heights suffice on both sides. Their total mass on the
lift is between one half and one times the finite transition probability. -/
theorem bounds (hk : 2 ≤ k) (hg : Gaussian (liftFamily hk n) cl Cl Cr cr)
    (hl : 0 < cl) (hL : 0 < Cl) (hR : 0 < Cr) (hr : 0 < cr)
    (hm : 0 < m) {z w : Table k n} (hd : (graph k n).dist z w ≤ m) :
    let V := downVolume z (sqrt m)
    let q := ((graph k n).dist z w : ℝ)^2 / m
    cl * exp (-Cl) / V * exp (-Cl * q) ≤ (K k n ^ m) z w ∧
    (K k n ^ m) z w ≤ 2 * Cr / V * exp (-cr * q) := by
  intro V q
  let S := heightBall 0 (sqrt m)
  let N : ℝ := S.card
  let f := fun j => (liftFamily hk n).power m (z,0) (w,j)
  have hn : 0 < N := by unfold N S; rw [heightBall_card]; positivity
  have hv : 0 ≤ V := by unfold V downVolume; positivity
  have pt (j) (hj : j ∈ S) :
      cl / (V*N) * exp (-Cl * (q+1)) ≤ f j ∧ f j ≤ Cr / (V*N) * exp (-cr*q) := by
    obtain ⟨hd',h₁,h₂⟩ := central_distance hk hd hm hj
    have H := hg m (z,0) (w,j) hm hd'
    simp only [lift_mass, mul_one,volume_eq] at H
    constructor
    · refine le_trans ?_ H.1
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left h₂ (neg_nonpos.mpr hL.le))) (by positivity)
    · refine H.2.trans ?_
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left h₁ (neg_nonpos.mpr hr.le))) (by positivity)
  have lo := Finset.sum_le_sum (s := S) fun j hj => (pt j hj).1
  have hi := Finset.sum_le_sum (s := S) fun j hj => (pt j hj).2
  rw [sum_const,nsmul_eq_mul] at lo hi
  obtain ⟨ha,hb⟩ := central_mass hk hm z w
  constructor
  · refine le_trans (le_of_eq ?_) (lo.trans hb)
    rw [mul_add, mul_one, exp_add]
    change _ = N * _
    rw [← mul_assoc, show N * (cl / (V*N)) = cl / V by
      rw [← div_div, mul_div_cancel₀ _ hn.ne']]
    ring
  · have H := ha.trans hi
    change _ ≤ N * (Cr / (V*N) * _) at H
    rw [← mul_assoc, ← div_div, mul_div_cancel₀ _ hn.ne'] at H
    rw [mul_div_assoc, mul_assoc]
    linarith

end GaussianDown

/-- The constants are chosen once for the entire family. -/
theorem gaussian_down (h : ProductGaussian k) : FiniteGaussian k := by
  obtain ⟨hk,cl,Cl,Cr,cr,hl,hL,hR,hr,hg⟩ := h
  let c := min (cl * exp (-Cl)) cr
  let C := max Cl (2 * Cr)
  have hc : 0 < c := lt_min (by positivity) hr
  have hC : 0 < C := lt_of_lt_of_le hL (le_max_left _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn m hm z w r V q
  refine ⟨fun hd => ?_,GaussianDown.unreachable hk⟩
  obtain ⟨lo,hi⟩ := GaussianDown.bounds hk (hg n hn) hl hL hR hr hm hd
  have hv : 0 ≤ V := by unfold V downVolume; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  constructor
  · refine le_trans ?_ lo
    exact mul_le_mul (div_le_div_of_nonneg_right (min_le_left _ _) hv)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) hq))
      (exp_pos _).le (by positivity)
  · refine hi.trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_right (le_max_right _ _) hv)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hq))
      (exp_pos _).le (by positivity)

end BirkhoffMix

