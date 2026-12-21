module
public import BirkhoffMix.Delmotte.Contracts
public import BirkhoffMix.Delmotte.Volume

@[expose] public section
noncomputable section
namespace BirkhoffMix
open scoped BigOperators Classical

/-- Integer spatial and temporal scales for the intermediate-distance regime. -/
private theorem chain_scales {m d : ℕ} (hm : 0 < m) (hfar : 128*d < m)
    (hnear : m < d^2) :
    ∃ L k n r : ℕ, 0 < L ∧ 0 < k ∧ r < k ∧ n*k+r = m ∧
      9*L^2 ≤ n ∧ n+1 ≤ 256*L^2 ∧ d ≤ k*L ∧ k*m ≤ 256*d^2 ∧ L^2 ≤ m := by
  have hd : 0 < d := by nlinarith
  let L := m / (64*d)
  have hden : 0 < 64*d := by positivity
  have hL2 : 2 ≤ L := (Nat.le_div_iff_mul_le hden).mpr (by omega)
  have hL : 0 < L := by omega
  have hlow : 64*d*L ≤ m := Nat.mul_div_le m (64*d)
  have hu : m < (L+1)*(64*d) :=
    (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_self L)
  have hLd : L ≤ d := by nlinarith
  let k := d/L+1
  have hk : 0 < k := Nat.zero_lt_succ _
  have hku : k*L ≤ 2*d := by
    have hb := Nat.div_mul_le_self d L
    dsimp [k]
    nlinarith
  have hkl : d < k*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (d/L))
  have hu' : m < 128*d*L := by nlinarith
  have hnlow : 9*L^2 ≤ m/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    have hh := Nat.mul_le_mul_right (9*L) hku
    nlinarith
  have hnup : m/k+1 ≤ 256*L^2 := by
    have hh := Nat.mul_le_mul_right (128*L) hkl.le
    have : m < (256*L^2)*k := by nlinarith
    have := (Nat.div_lt_iff_lt_mul hk).mpr this
    omega
  have hcount : k*m ≤ 256*d^2 := by
    have h1 := Nat.mul_le_mul_left k hu'.le
    have h2 := Nat.mul_le_mul_right (128*d) hku
    nlinarith
  refine ⟨L, k, m/k, m%k, hL, hk, Nat.mod_lt m hk, ?_, hnlow, hnup,
    hkl.le, hcount, ?_⟩
  · simpa [Nat.mul_comm] using Nat.div_add_mod m k
  · have := Nat.div_le_self m k
    nlinarith

/-- Quotient/remainder allocation: every increment is `n` or `n+1`. -/
def chainTime (n r i : ℕ) : ℕ := i*n + min i r

private lemma chainTime_step (n r i : ℕ) :
    chainTime n r (i+1) = chainTime n r i + n + (if i < r then 1 else 0) := by
  unfold chainTime
  split_ifs with hi
  · rw [min_eq_left (by omega : i+1 ≤ r), min_eq_left hi.le]
    ring
  · rw [min_eq_right (by omega : r ≤ i+1), min_eq_right (by omega : r ≤ i)]
    ring

namespace InfiniteGraphHyp
variable {V : Type*} {G : DelmotteGraph V} {D P α c : ℝ}
    (h : InfiniteGraphHyp G D P α)
include h

/-- Near-diagonal bounds on consecutive relay balls, with a fixed denominator. -/
theorem nearLower_relay (hD : 0 < D) (_hc : 0 < c) (hnear : DiscreteNearLower G c)
    {q : ℝ} (hq : 0 ≤ q) (hqc : q * D^5 ≤ c) {L s : ℕ}
    (hL : 0 < L) (hs : 9*L^2 ≤ s) (hs' : s ≤ 256*L^2)
    {a b z w : V} (hab : G.distance a b ≤ L)
    (hz : z ∈ G.ball a L) (hw : w ∈ G.ball b L) :
    q * G.mass w / G.volume a L ≤ G.power s z w := by
  have hz' : G.distance a z ≤ L := by exact_mod_cast G.mem_ball.mp hz
  have hw' : G.distance b w ≤ L := by exact_mod_cast G.mem_ball.mp hw
  have hza : G.distance z a = G.distance a z := G.graph.dist_comm
  have hd : G.distance z w ≤ 3*L := by
    have h1 := G.connected_graph.dist_triangle (u := z) (v := a) (w := w)
    have h2 := G.connected_graph.dist_triangle (u := a) (v := b) (w := w)
    change G.distance z w ≤ G.distance z a + G.distance a w at h1
    change G.distance a w ≤ G.distance a b + G.distance b w at h2
    omega
  have htime : 0 < s := by nlinarith
  have hdist : G.distance z w ^ 2 ≤ s := by nlinarith
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsqrt : Real.sqrt s ≤ 16*L := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · exact_mod_cast (show s ≤ (16*L)^2 by nlinarith)
  have hvol : G.volume z (Real.sqrt s) ≤ D^5 * G.volume a L := by
    apply h.doubling.volume_compare_dyadic hD.le a z hL' 5
    have hz'' : (G.distance a z : ℝ) ≤ L := by exact_mod_cast hz'
    norm_num
    linarith
  have hva := G.volume_pos hL'.le (h.loops a).1
  have hvz := G.volume_pos (Real.sqrt_nonneg (s : ℝ)) (h.loops z).1
  apply le_trans _ (hnear s z w htime hdist)
  apply (div_le_div_iff₀ hva hvz).mpr
  have hh : q * G.volume z (Real.sqrt s) ≤ c * G.volume a L :=
    (mul_le_mul_of_nonneg_left hvol hq).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hqc hva.le)
  nlinarith [mul_le_mul_of_nonneg_left hh (G.mass_nonneg w)]

/-- Finite relay-ball convolution; all volume factors except the initial one cancel. -/
theorem nearLower_chain (hD : 0 < D) (hc : 0 < c) (hnear : DiscreteNearLower G c)
    {q : ℝ} (hq : 0 ≤ q) (hqc : q * D^5 ≤ c)
    {L k n r : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hn : 9*L^2 ≤ n) (hn' : n+1 ≤ 256*L^2)
    (v : ℕ → V) (hv : ∀ i < k, G.distance (v i) (v (i+1)) ≤ L) :
    q^k * G.mass (v k) / G.volume (v 0) L ≤
      G.power (chainTime n r k) (v 0) (v k) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hvol (i : ℕ) := G.volume_pos hL'.le (h.loops (v i)).1
  have local_bound (i : ℕ) (hi : i < k) (z w : V)
      (hz : z ∈ G.ball (v i) L) (hw : w ∈ G.ball (v (i+1)) L) :
      q * G.mass w / G.volume (v i) L ≤
        G.power (n + if i < r then 1 else 0) z w :=
    h.nearLower_relay hD hc hnear hq hqc hL (by split_ifs <;> omega)
      (by split_ifs <;> omega) (hv i hi) hz hw
  have hind : ∀ i, i < k → ∀ w ∈ G.ball (v (i+1)) L,
      q^(i+1) * G.mass w / G.volume (v 0) L ≤
        G.power (chainTime n r (i+1)) (v 0) w := by
    intro i
    induction i with
    | zero =>
      intro hi w hw
      have hh := local_bound 0 hi (v 0) w
        (G.mem_ball.mpr (by simp [DelmotteGraph.distance])) hw
      rw [chainTime_step]
      simpa [chainTime] using hh
    | succ i ih =>
      intro hi w hw
      let B := G.ball (v (i+1)) L
      have hsum : (∑ z ∈ B,
          (q^(i+1) * G.mass z / G.volume (v 0) L) *
            (q * G.mass w / G.volume (v (i+1)) L)) =
          q^(i+1+1) * G.mass w / G.volume (v 0) L := by
        calc
          _ = ((q^(i+1) / G.volume (v 0) L) *
              (q * G.mass w / G.volume (v (i+1)) L)) * G.volume (v (i+1)) L := by
            change _ = ((q^(i+1) / G.volume (v 0) L) *
              (q * G.mass w / G.volume (v (i+1)) L)) * ∑ z ∈ B, G.mass z
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z hz
            ring
          _ = _ := by
            field_simp [(hvol 0).ne', (hvol (i+1)).ne']
            ring
      rw [chainTime_step]
      rw [show chainTime n r (i+1) + n + (if i+1 < r then 1 else 0) =
        chainTime n r (i+1) + (n + if i+1 < r then 1 else 0) by omega]
      rw [power_add (chainTime n r (i+1)) (n + if i+1 < r then 1 else 0)
        (v 0) w (Finset.subset_union_left (s₂ := B))]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun z _ _ ↦ mul_nonneg (power_nonneg G _ _ _) (power_nonneg G _ _ _)))
      rw [← hsum]
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul (ih (by omega) z hz) (local_bound (i+1) hi z w hz hw)
        (div_nonneg (mul_nonneg hq (G.mass_nonneg w)) (hvol (i+1)).le)
        (power_nonneg G _ _ _)
  have hh := hind (k-1) (by omega) (v k)
  simpa only [Nat.sub_add_cancel hk] using
    hh (by simpa only [Nat.sub_add_cancel hk] using
      (G.mem_ball.mpr (by simp [DelmotteGraph.distance]) : v k ∈ G.ball (v k) L))

omit h in
private lemma exp_neg_recip_le {q : ℝ} (hq : 0 < q) : Real.exp (-(1/q)) ≤ q := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hb : 1/q ≤ Real.exp (1/q) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  simpa only [mul_comm] using (div_le_iff₀ hq).mp hb

/-- The intermediate regime uses at most `256 d²/m` relay steps. -/
theorem gaussian_lower_middle (hD : 0 < D) (hc : 0 < c)
    (hnear : DiscreteNearLower G c) {q : ℝ} (hq : 0 < q) (hqc : q*D^5 ≤ c)
    {m : ℕ} {x y : V} (hm : 0 < m) (hfar : 128 * G.distance x y < m)
    (hnotnear : m < G.distance x y ^ 2) :
    G.mass y / G.volume x (Real.sqrt m) *
      Real.exp (-(256/q) * ((G.distance x y : ℝ)^2 / m)) ≤ G.power m x y := by
  obtain ⟨L, k, n, r, hL, hk, hr, htime, hn, hn', hdist, hcount, hLm⟩ :=
    chain_scales hm hfar hnotnear
  obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist x y
  let v : ℕ → V := fun i ↦ p.getVert (i*L)
  have hv0 : v 0 = x := by simp [v]
  have hvk : v k = y := p.getVert_of_length_le (hp.trans_le hdist)
  have hv : ∀ i < k, G.distance (v i) (v (i+1)) ≤ L := by
    intro i hi
    have hh := SimpleGraph.dist_le ((p.drop (i*L)).take L)
    have hh' := hh.trans (show ((p.drop (i*L)).take L).length ≤ L by simp)
    simpa [v, DelmotteGraph.distance, Nat.add_mul] using hh'
  have ht : chainTime n r k = m := by
    unfold chainTime
    rw [min_eq_right hr.le, Nat.mul_comm k n, htime]
  have hh := h.nearLower_chain hD hc hnear hq.le hqc hL hk hn hn' (r := r) v hv
  rw [hv0, hvk, ht] at hh
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsqrt : (L : ℝ) ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (by exact_mod_cast hLm)
  have hvol := G.volume_mono hsqrt (x := x)
  have hvsmall := G.volume_pos hL'.le (h.loops x).1
  have hcountr : (k : ℝ) ≤ 256 * (G.distance x y : ℝ)^2 / m := by
    apply (le_div_iff₀ hm').mpr
    exact_mod_cast hcount
  have he : Real.exp (-(256/q) * ((G.distance x y : ℝ)^2 / m)) ≤ q^k := by
    have hb := pow_le_pow_left₀ (Real.exp_pos (-(1/q))).le (exp_neg_recip_le hq) k
    rw [← Real.exp_nat_mul] at hb
    apply le_trans _ hb
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hcountr (inv_nonneg.mpr hq.le)
    convert neg_le_neg hh using 1 <;> ring
  apply le_trans _ hh
  calc
    _ ≤ (G.mass y / G.volume x (Real.sqrt m)) * q^k :=
      mul_le_mul_of_nonneg_left he (div_nonneg (G.mass_nonneg y) (G.volume_nonneg _ _))
    _ ≤ (G.mass y / G.volume x L) * q^k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (G.mass_nonneg y) hvsmall hvol)
        (pow_nonneg hq.le k)
    _ = _ := by ring

end InfiniteGraphHyp

private lemma lower_expression_mono {a b C E M Q : ℝ} (hab : a ≤ b) (hCE : E ≤ C)
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hQ : 0 ≤ Q) :
    a*M*Real.exp (-C*Q) ≤ b*M*Real.exp (-E*Q) := by
  apply mul_le_mul (mul_le_mul_of_nonneg_right hab hM)
    (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (mul_nonneg hb hM)

universe u

/-- Constants are chosen before the vertex type and graph: `cl = min c 1` and
`Cl = max (256 / (c / D^5)) (32768 / α)`. The only analytic input is
`DiscreteNearLower`; the distant region uses ellipticity. -/
theorem gaussianLower_of_discreteNearLower (D P α c : ℝ)
    (hD : 0 < D) (hα : 0 < α) (hc : 0 < c) :
    ∃ cl Cl : ℝ, 0 < cl ∧ 0 < Cl ∧
      ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
        DiscreteNearLower G c → GaussianLower G cl Cl := by
  let q := c / D^5
  have hq : 0 < q := by dsimp [q]; positivity
  have hqc : q * D^5 ≤ c := by dsimp [q]; rw [div_mul_cancel₀ _ (by positivity)]
  let cl := min c 1
  let Cl := max (256/q) (2 * (128 : ℝ)^2 / α)
  have hcl : 0 < cl := lt_min hc zero_lt_one
  have hCl : 0 < Cl := lt_of_lt_of_le (by positivity : 0 < 256/q) (le_max_left _ _)
  refine ⟨cl, Cl, hcl, hCl, ?_⟩
  intro V G h hnear m x y hm hreach
  let M := G.mass y / G.volume x (Real.sqrt m)
  let Q := (G.distance x y : ℝ)^2 / m
  have hM : 0 ≤ M := div_nonneg (G.mass_nonneg y) (G.volume_nonneg _ _)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  rw [mul_div_assoc]
  change cl*M*Real.exp (-Cl*Q) ≤ _
  by_cases hne : G.distance x y ^ 2 ≤ m
  · have hh := lower_expression_mono (min_le_left c 1) hCl.le hM hc.le hQ
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hh
    exact hh.trans (by simpa [M, mul_div_assoc] using hnear m x y hm hne)
  · by_cases hf : m ≤ 128 * G.distance x y
    · have hh := lower_expression_mono (min_le_right c 1)
        (le_max_right (256/q) (2*(128:ℝ)^2/α)) hM
        (show (0 : ℝ) ≤ 1 by norm_num) hQ
      simp only [one_mul] at hh
      apply hh.trans
      exact h.gaussian_lower_far hα hm hreach (by exact_mod_cast hf)
    · have hh := lower_expression_mono (min_le_right c 1)
        (le_max_left (256/q) (2*(128:ℝ)^2/α)) hM
        (show (0 : ℝ) ≤ 1 by norm_num) hQ
      simp only [one_mul] at hh
      exact hh.trans (h.gaussian_lower_middle hD hc hnear hq hqc hm
        (lt_of_not_ge hf) (lt_of_not_ge hne))

end BirkhoffMix
