module
public import BirkhoffMix.Delmotte.Contracts
public import BirkhoffMix.Delmotte.Volume

@[expose] public section
noncomputable section
namespace BirkhoffMix
open scoped BigOperators Classical

namespace DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

/-- Dirichlet convention of §3.3: the initial delta is retained even on the
boundary, but every positive-time value at a non-interior source is zero. -/
def killed (A : Finset V) : ℕ → V → V → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n+1, x, y => if x ∈ A then
      ∑ z ∈ G.neighbors x, G.transition x z * killed A n z y else 0

def ballInterior (o : V) (R : ℕ) : Finset V :=
  (G.ball o R).filter (fun z ↦ G.distance o z < R)

@[simp] lemma mem_ballInterior {o z : V} {R : ℕ} :
    z ∈ G.ballInterior o R ↔ G.distance o z < R := by
  simp only [ballInterior, Finset.mem_filter, mem_ball]
  constructor
  · exact And.right
  · intro hz
    exact ⟨by exact_mod_cast hz.le, hz⟩

lemma interior_neighbor {o x z : V} {R : ℕ} (hx : x ∈ G.ballInterior o R)
    (hz : z ∈ G.neighbors x) : z ∈ G.ball o R := by
  have ht : G.distance o z ≤ G.distance o x + G.distance x z :=
    G.connected_graph.dist_triangle
  have hstep := G.distance_le_one hz
  have hi := G.mem_ballInterior.mp hx
  exact G.mem_ball.mpr (by exact_mod_cast (show G.distance o z ≤ R by omega))

lemma boundary_distance {o z : V} {R : ℕ} (hz : z ∈ G.ball o R)
    (hout : z ∉ G.ballInterior o R) : G.distance o z = R := by
  have hh : G.distance o z ≤ R := by exact_mod_cast G.mem_ball.mp hz
  rw [G.mem_ballInterior] at hout
  omega

lemma ball_subset_interior {o : V} {r : ℝ} {R : ℕ} (hr : r < R) :
    G.ball o r ⊆ G.ballInterior o R := by
  intro z hz
  rw [G.mem_ballInterior]
  exact_mod_cast (G.mem_ball.mp hz).trans_lt hr

lemma ballInterior_eq_ball_pred (o : V) {R : ℕ} (hR : 0 < R) :
    G.ballInterior o R = G.ball o (R-1 : ℕ) := by
  ext z
  rw [G.mem_ballInterior, G.mem_ball]
  constructor
  · intro hz
    exact_mod_cast (show G.distance o z ≤ R-1 by omega)
  · intro hz
    have : G.distance o z ≤ R-1 := by exact_mod_cast hz
    omega

@[simp] lemma killed_zero (A : Finset V) (x y : V) :
    G.killed A 0 x y = if x = y then 1 else 0 := rfl

lemma killed_of_not_mem {A : Finset V} {x y : V} (hx : x ∉ A) {n : ℕ} (hn : 0 < n) :
    G.killed A n x y = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [killed, hx]

lemma killed_nonneg (A : Finset V) (n : ℕ) (x y : V) : 0 ≤ G.killed A n x y := by
  induction n generalizing x with
  | zero => simp only [killed_zero]; split <;> norm_num
  | succ n ih =>
    simp only [killed]
    split
    · exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
        (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x)) (ih z)
    · exact le_rfl

lemma killed_le_power (A : Finset V) (n : ℕ) (x y : V) :
    G.killed A n x y ≤ G.power n x y := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [killed]
    split
    · exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z)
        (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x))
    · exact InfiniteGraphHyp.power_nonneg G _ _ _

lemma killed_eq_zero_of_lt_distance {A : Finset V} {n : ℕ} {x y : V}
    (hd : n < G.distance x y) : G.killed A n x y = 0 := by
  have hh := G.killed_le_power A n x y
  rw [G.power_eq_zero_of_lt_distance hd] at hh
  exact le_antisymm hh (G.killed_nonneg A n x y)

lemma killed_error_step {A : Finset V} {x : V} (hx : x ∈ A) (n : ℕ) (y : V) :
    G.power (n+1) x y - G.killed A (n+1) x y =
      ∑ z ∈ G.neighbors x, G.transition x z * (G.power n z y - G.killed A n z y) := by
  simp [power, killed, hx, mul_sub, Finset.sum_sub_distrib]

/-- First exit at time zero is allowed; the correction to the Dirichlet kernel
uses only exits strictly before the terminal time. -/
def firstExit (A : Finset V) : ℕ → V → V → ℝ
  | 0, x, z => if x ∈ A then 0 else if x = z then 1 else 0
  | n+1, x, z => if x ∈ A then
      ∑ w ∈ G.neighbors x, G.transition x w * firstExit A n w z else 0

lemma firstExit_nonneg (A : Finset V) (n : ℕ) (x z : V) :
    0 ≤ G.firstExit A n x z := by
  induction n generalizing x with
  | zero => simp only [firstExit]; split <;> (try split) <;> norm_num
  | succ n ih =>
    simp only [firstExit]
    split
    · exact Finset.sum_nonneg fun w _ ↦ mul_nonneg
        (div_nonneg (G.weight_nonneg x w) (G.mass_nonneg x)) (ih w)
    · exact le_rfl

lemma firstExit_sum_step {A : Finset V} {x : V} (hx : x ∈ A)
    (n : ℕ) (S : Finset V) (f : ℕ → V → ℝ) :
    (∑ t ∈ Finset.range (n+1), ∑ z ∈ S, G.firstExit A t x z * f t z) =
      ∑ w ∈ G.neighbors x, G.transition x w *
        ∑ t ∈ Finset.range n, ∑ z ∈ S, G.firstExit A t w z * f (t+1) z := by
  rw [Finset.sum_range_succ']
  simp only [firstExit, ite_eq_left hx, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_comm]

/-- Exact first-exit decomposition. The sum stops at `n-1`, because the initial
delta at a boundary point is retained at time zero. -/
theorem killed_exit_decomposition {A B : Finset V}
    (hstep : ∀ x ∈ A, G.neighbors x ⊆ B) (n : ℕ) (x y : V) (hx : x ∈ B) :
    G.power n x y - G.killed A n x y =
      ∑ t ∈ Finset.range n, ∑ z ∈ B \ A,
        G.firstExit A t x z * G.power (n-t) z y := by
  induction n generalizing x with
  | zero => simp [power]
  | succ n ih =>
    by_cases hi : x ∈ A
    · rw [G.killed_error_step hi,
        G.firstExit_sum_step hi n (B \ A) (fun t z ↦ G.power (n+1-t) z y)]
      simp only [Nat.add_sub_add_right]
      apply Finset.sum_congr rfl
      intro w hw
      rw [ih w (hstep x hi hw)]
    · simp [killed, firstExit, hi, Finset.sum_range_succ', hx]

end DelmotteGraph

namespace InfiniteGraphHyp
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
include h

theorem firstExit_mass_le {A B : Finset V} (hstep : ∀ x ∈ A, G.neighbors x ⊆ B)
    (n : ℕ) {x : V} (hx : x ∈ B) :
    (∑ t ∈ Finset.range n, ∑ z ∈ B \ A, G.firstExit A t x z) ≤ 1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    by_cases hi : x ∈ A
    · have he := G.firstExit_sum_step hi n (B \ A) (fun _ _ ↦ 1)
      simp only [mul_one] at he
      rw [he]
      apply le_trans _ (G.sum_transition x (h.loops x).1).le
      apply Finset.sum_le_sum
      intro w hw
      exact mul_le_of_le_one_right
        (div_nonneg (G.weight_nonneg x w) (G.mass_nonneg x)) (ih (hstep x hi hw))
    · simp [DelmotteGraph.firstExit, hi, Finset.sum_range_succ', hx]

/-- The first-exit correction is bounded by the boundary return envelope,
because its nonnegative coefficients have total mass at most one. -/
theorem killed_error_le {A B : Finset V} (hstep : ∀ x ∈ A, G.neighbors x ⊆ B)
    {M : ℝ} (hM : 0 ≤ M) {n : ℕ} {y : V}
    (hboundary : ∀ t, 0 < t → t ≤ n → ∀ z ∈ B, z ∉ A → G.power t z y ≤ M)
    {x : V} (hx : x ∈ B) : G.power n x y - G.killed A n x y ≤ M := by
  rw [G.killed_exit_decomposition hstep n x y hx]
  calc
    _ ≤ ∑ t ∈ Finset.range n, ∑ z ∈ B \ A, G.firstExit A t x z * M := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro z hz
      have htn := Finset.mem_range.mp ht
      have hz' := Finset.mem_sdiff.mp hz
      exact mul_le_mul_of_nonneg_left
        (hboundary (n-t) (by omega) (Nat.sub_le n t) z hz'.1 hz'.2)
        (G.firstExit_nonneg A t x z)
    _ = (∑ t ∈ Finset.range n, ∑ z ∈ B \ A, G.firstExit A t x z) * M := by
      simp only [Finset.sum_mul]
    _ ≤ 1*M := mul_le_mul_of_nonneg_right (h.firstExit_mass_le hstep n hx) hM
    _ = M := one_mul M

theorem gaussian_boundary_upper {cl Cl Cr cr b ε T : ℝ} (hD : 0 < D)
    (hCr : 0 < Cr) (hcr : 0 < cr) (hb : 0 ≤ b)
    (hg : Gaussian G cl Cl Cr cr) {ν : ℕ} (hν : D ≤ (2 : ℝ)^ν)
    (hε : 0 < ε) (hε' : ε ≤ 1/8) (hT : 1 ≤ T) (hεT : 2*ε*T ≤ 1)
    (htail : ∀ u : ℝ, T ≤ u → Cr * 6^ν * u^ν * Real.exp (-(cr/4)*u) ≤ b)
    {o z y : V} {R t : ℕ} (hR : 0 < R) (ht : 0 < t)
    (htR : (t : ℝ) ≤ (2*ε*R)^2) (hz : G.distance o z = R)
    (hy : y ∈ G.ball o (2*ε*R)) :
    G.power t z y ≤ b * G.mass y / G.volume o (2*ε*R) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
  have hsr : Real.sqrt t ≤ 2*ε*R := (Real.sqrt_le_iff).mpr ⟨by positivity, htR⟩
  have hsr' : Real.sqrt t ≤ (R : ℝ) := by nlinarith
  let u : ℝ := R / Real.sqrt t
  have hu : u * Real.sqrt t = R := div_mul_cancel₀ _ hs.ne'
  have hTu : T ≤ u := by
    apply (le_div_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left hsr (by linarith : 0 ≤ T)
    have hh' := mul_le_mul_of_nonneg_right hεT hR'.le
    nlinarith
  have hu1 : 1 ≤ u := hT.trans hTu
  have hu0 : 0 ≤ u := by linarith
  have hmass : 0 ≤ G.mass y := G.mass_nonneg y
  have hv0 := G.volume_pos (by positivity : 0 ≤ 2*ε*R) (h.loops o).1
  have hvz := G.volume_pos hs.le (h.loops z).1
  by_cases hreach : G.distance z y ≤ t
  · have hzo : G.distance z o = R := by rw [show G.distance z o = G.distance o z from G.graph.dist_comm, hz]
    have hv := h.doubling.volume_compare hD.le hν z o hs (by positivity : 0 ≤ 2*ε*R)
    rw [hzo] at hv
    have hratio : 1 + (2*ε*R + R) / Real.sqrt t ≤ 3*u := by
      have hh : (2*ε*R + R) / Real.sqrt t ≤ 2*u := by
        apply (div_le_iff₀ hs).mpr
        nlinarith
      linarith
    have hvc : G.volume o (2*ε*R) ≤ (6 : ℝ)^ν * u^ν * G.volume z (Real.sqrt t) := by
      apply hv.trans
      calc
        _ ≤ (2 : ℝ)^ν * (3*u)^ν * G.volume z (Real.sqrt t) := by gcongr
        _ = _ := by rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    have hfrac : G.mass y / G.volume z (Real.sqrt t) ≤
        ((6 : ℝ)^ν*u^ν) * G.mass y / G.volume o (2*ε*R) := by
      apply (div_le_div_iff₀ hvz hv0).mpr
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hvc (G.mass_nonneg y)
    have hd : (R : ℝ) ≤ 2 * G.distance z y := by
      have htri := G.connected_graph.dist_triangle (u := o) (v := y) (w := z)
      have htri' : (G.distance o z : ℝ) ≤ G.distance o y + (G.distance z y : ℝ) := by
        simpa only [DelmotteGraph.distance, G.graph.dist_comm (u := y) (v := z), Nat.cast_add]
          using (show (G.distance o z : ℝ) ≤ (G.distance o y + G.distance y z : ℕ) by exact_mod_cast htri)
      rw [hz] at htri'
      have hyy := G.mem_ball.mp hy
      nlinarith
    have hut : u * t = (R : ℝ) * Real.sqrt t := by
      calc
        _ = u * (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht'.le]
        _ = _ := by rw [← mul_assoc, hu]
    have hq : u/4 ≤ (G.distance z y : ℝ)^2 / t := by
      apply (le_div_iff₀ ht').mpr
      have hh := pow_le_pow_left₀ hR'.le hd 2
      have hh' := mul_le_mul_of_nonneg_left hsr' hR'.le
      nlinarith
    have he : Real.exp (-cr*((G.distance z y : ℝ)^2/t)) ≤ Real.exp (-(cr/4)*u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    apply (hg t z y ht hreach).2.trans
    calc
      _ ≤ (Cr * (((6 : ℝ)^ν*u^ν)*G.mass y/G.volume o (2*ε*R))) *
          Real.exp (-(cr/4)*u) := by
        rw [mul_div_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac hCr.le) he
          (Real.exp_pos _).le (by positivity)
      _ = (Cr*6^ν*u^ν*Real.exp (-(cr/4)*u)) * (G.mass y/G.volume o (2*ε*R)) := by ring
      _ ≤ _ := by
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right (htail u hTu)
          (div_nonneg (G.mass_nonneg y) hv0.le)
  · rw [G.power_eq_zero_of_lt_distance (lt_of_not_ge hreach)]
    exact div_nonneg (mul_nonneg hb (G.mass_nonneg y)) hv0.le

theorem gaussian_inner_lower {cl Cl Cr cr ε : ℝ} (hD : 0 < D)
    (hcl : 0 < cl) (hCl : 0 < Cl) (hg : Gaussian G cl Cl Cr cr) (hε : 0 < ε)
    {o x y : V} {R n : ℕ} (hR : 0 < R) (hn : 0 < n)
    (hnlo : (ε*R)^2 ≤ (n : ℝ)) (hnhi : (n : ℝ) ≤ (2*ε*R)^2)
    (hx : x ∈ G.ball o (ε*R)) (hy : y ∈ G.ball o (2*ε*R))
    (hreach : G.distance x y ≤ n) :
    (cl / D * Real.exp (-9*Cl)) * G.mass y / G.volume o (2*ε*R) ≤ G.power n x y := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≤ 2*ε*R := Real.sqrt_le_iff.mpr ⟨by positivity, hnhi⟩
  have hv0 := G.volume_pos (by positivity : 0 ≤ 2*ε*R) (h.loops o).1
  have hvx := G.volume_pos (Real.sqrt_nonneg (n : ℝ)) (h.loops x).1
  have hvol : G.volume x (Real.sqrt n) ≤ D * G.volume o (2*ε*R) := by
    have hh := h.doubling.volume_compare_dyadic hD.le o x (R := Real.sqrt (n : ℝ))
      (by positivity : 0 < 2*ε*R) 1
    apply (by simpa using hh : Real.sqrt n + G.distance o x ≤ 2*(2*ε*R) → _)
    linarith [G.mem_ball.mp hx]
  have hd : (G.distance x y : ℝ) ≤ 3*ε*R := by
    have ht : (G.distance x y : ℝ) ≤ G.distance o x + (G.distance o y : ℝ) := by
      have hh := G.connected_graph.dist_triangle (u := x) (v := o) (w := y)
      simpa only [DelmotteGraph.distance, G.graph.dist_comm (u := x) (v := o), Nat.cast_add]
        using (show (G.distance x y : ℝ) ≤ (G.distance x o + G.distance o y : ℕ) by exact_mod_cast hh)
    linarith [G.mem_ball.mp hx, G.mem_ball.mp hy]
  have hq : (G.distance x y : ℝ)^2 / n ≤ 9 := by
    apply (div_le_iff₀ hn').mpr
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ G.distance x y) hd 2
    nlinarith
  have hf : cl * G.mass y / (D*G.volume o (2*ε*R)) ≤
      cl * G.mass y / G.volume x (Real.sqrt n) :=
    div_le_div_of_nonneg_left (mul_nonneg hcl.le (G.mass_nonneg y)) hvx hvol
  apply le_trans _ (hg n x y hn hreach).1
  calc
    _ = (cl*G.mass y/(D*G.volume o (2*ε*R))) * Real.exp (-9*Cl) := by ring
    _ ≤ _ := mul_le_mul hf (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le (div_nonneg (mul_nonneg hcl.le (G.mass_nonneg y)) hvx.le)

end InfiniteGraphHyp

open Filter Topology in
private theorem polynomial_exp_tail (A b c : ℝ) (hb : 0 < b) (hc : 0 < c) (ν : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ u : ℝ, T ≤ u → A*u^ν*Real.exp (-b*u) ≤ c := by
  have ht : Tendsto (fun u : ℝ ↦ A*u^ν*Real.exp (-b*u)) atTop (𝓝 0) := by
    have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero ν).comp
      (tendsto_id.const_mul_atTop hb)).const_mul (A / b^ν)
    convert hh using 1
    · funext u
      simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
      field_simp
    · simp
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  exact ⟨max T 1, le_max_right _ _, fun u hu ↦ (hT u ((le_max_left _ _).trans hu)).le⟩

universe u

/-- Interior Dirichlet lower bound with constants selected before the graph.
The doubling constant is explicit, as used in the volume comparison. Real
radii `εR` need no rounding; the killing set is the strict integer-radius ball.
The reachability condition is essential and is not inferred from the time window. -/
theorem killed_lower_of_gaussian (D P α cl Cl Cr cr : ℝ)
    (hD : 0 < D) (hcl : 0 < cl) (hCl : 0 < Cl) (hCr : 0 < Cr) (hcr : 0 < cr) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 0 < c ∧
      ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
        Gaussian G cl Cl Cr cr → ∀ (o x y : V) (R n : ℕ), 0 < R →
          (ε*R)^2 ≤ (n : ℝ) → (n : ℝ) ≤ (2*ε*R)^2 →
          x ∈ G.ball o (ε*R) → y ∈ G.ball o (2*ε*R) → G.distance x y ≤ n →
          c * G.mass y / G.volume o (2*ε*R) ≤ G.killed (G.ballInterior o R) n x y := by
  obtain ⟨j, _, hj⟩ := exists_nat_pow_near (le_max_left 1 D)
    (by norm_num : (1 : ℝ) < 2)
  let ν := j+1
  have hν : D ≤ (2 : ℝ)^ν := (le_max_right 1 D).trans hj.le
  let c := (cl/D * Real.exp (-9*Cl))/2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨T, hT, htail⟩ := polynomial_exp_tail (Cr*6^ν) (cr/4) c (by positivity) hc ν
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  let ε := 1/(8*T)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : ε*T = 1/8 := by dsimp [ε]; field_simp
  have hε' : ε ≤ 1/8 := by nlinarith
  have hεT : 2*ε*T ≤ 1 := by nlinarith
  refine ⟨ε, c, hε, hε', hc, ?_⟩
  intro V G h hg o x y R n hR hnlo hnhi hx hy hreach
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hn' : (0 : ℝ) < n := (sq_pos_of_pos (mul_pos hε hR')).trans_le hnlo
  have hn : 0 < n := by exact_mod_cast hn'
  let M := c * G.mass y / G.volume o (2*ε*R)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hc.le (G.mass_nonneg y)) (G.volume_nonneg _ _)
  have hxB : x ∈ G.ball o R := G.ball_mono (by nlinarith : ε*R ≤ (R : ℝ)) hx
  have herr : G.power n x y - G.killed (G.ballInterior o R) n x y ≤ M := by
    apply h.killed_error_le (A := G.ballInterior o R) (B := G.ball o R)
      (fun a ha z hz ↦ G.interior_neighbor ha hz) hM _ hxB
    intro t ht htn z hz hout
    apply h.gaussian_boundary_upper hD hCr hcr hc.le hg hν hε hε' hT hεT htail hR ht
      (le_trans (by exact_mod_cast htn) hnhi) (G.boundary_distance hz hout) hy
  have hlower := h.gaussian_inner_lower hD hcl hCl hg hε hR hn hnlo hnhi hx hy hreach
  have heq : (cl/D * Real.exp (-9*Cl)) * G.mass y / G.volume o (2*ε*R) = 2*M := by
    dsimp [M, c]
    ring
  rw [heq] at hlower
  change M ≤ _
  linarith

end BirkhoffMix
