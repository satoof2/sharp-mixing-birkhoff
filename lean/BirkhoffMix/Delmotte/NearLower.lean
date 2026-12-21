module
public import BirkhoffMix.Delmotte.LazyComparison
public import BirkhoffMix.Delmotte.Volume

@[expose] public section
noncomputable section
namespace BirkhoffMix

/-- Exponential tilting changes the time of the same Poisson kernel. -/
theorem lazyPoisson_tilt {β q t a : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) (hq : |q| ≤ 1) (hscale : t * q^2 ≤ 1)
    (k : ℕ) (hk : a ≤ q * (k - (1-β)*t)) :
    lazyPoisson β t k ≤ Real.exp (1-a) * lazyPoisson β (t * Real.exp q) k := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hq)).2
  have hb : (1-β)*t*(Real.exp q - 1 - q) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left he (mul_nonneg (sub_nonneg.mpr hβ1) ht)).trans ?_
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (by linarith : 1-β ≤ 1)).trans hscale
  have hex : -(1-β)*t ≤ (1-a) + (-(1-β)*(t * Real.exp q)) + k*q := by
    linarith
  rw [lazyPoisson_eq, lazyPoisson_eq, mul_pow, ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex)
    (by positivity : 0 ≤ t^k / (k.factorial : ℝ))).trans_eq ?_
  rw [Real.exp_add, Real.exp_add]
  ring

namespace InfiniteGraphHyp
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ}
    (h : InfiniteGraphHyp G D P α)
include h

theorem poisson_window_bound {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hhold : ∀ x, β ≤ G.transition x x) {n : ℕ} (hn : 1 ≤ (n : ℝ))
    (hscale : a^2/β^2 ≤ n) (x y : V) :
    G.poisson n x y ≤ Real.exp (1 + a^2/β) * G.power n x y +
      Real.exp (1-a) * (G.poisson (n * Real.exp (1 / Real.sqrt n)) x y +
        G.poisson (n * Real.exp (-(1 / Real.sqrt n))) x y) := by
  let q := 1 / Real.sqrt n
  have hn' : 0 < n := by exact_mod_cast hn
  have hr : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn
  have hq : 0 < q := by unfold q; positivity
  have hql : |q| ≤ 1 := by
    rw [abs_of_pos hq]
    exact (div_le_one (by positivity)).mpr hr
  have hsq : (n : ℝ) * q^2 ≤ 1 := by
    unfold q
    rw [div_pow, Real.sq_sqrt (by positivity), one_pow, mul_one_div, div_self (by positivity)]
  have hb : β ≤ 1 := by
    have hh := hhold x
    rw [DelmotteGraph.transition, le_div_iff₀ (G.mass_pos (h.loops x).1)] at hh
    apply (mul_le_mul_iff_of_pos_right (G.mass_pos (h.loops x).1)).mp
    rw [one_mul]
    exact hh.trans (Finset.single_le_sum (fun z _ ↦ G.weight_nonneg x z)
      (G.mem_neighbors.mpr (h.loops x).1))
  let S := (Finset.range (n+1)).filter (fun k : ℕ ↦ |(k : ℝ) - (1-β)*n| ≤ a * Real.sqrt n)
  let f (t : ℝ) (k : ℕ) := lazyPoisson β t k * G.residualPower β k x y
  let b := (n : ℝ) * Real.exp q
  let c := (n : ℝ) * Real.exp (-q)
  have hf (t : ℝ) (ht : 0 ≤ t) : Summable (f t) :=
    h.residual_poisson_summable hβ.le hhold ht x y
  have hl (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : 0 ≤ lazyPoisson β t k := by
    rw [lazyPoisson_eq]; positivity
  have hb' : 0 ≤ b := by unfold b; positivity
  have hc' : 0 ≤ c := by unfold c; positivity
  have hsum : HasSum (fun k ↦ if k ∈ S then f n k else 0) (∑ k ∈ S, f n k) := by
    simpa using (hasSum_sum_of_ne_finset_zero (s := S)
      (f := fun k ↦ if k ∈ S then f n k else 0) (fun k hk ↦ by simp [hk]))
  have htail := ((hf b hb').hasSum.add (hf c hc').hasSum).mul_left (Real.exp (1-a))
  have hall := hsum.add htail
  have hu : (∑' k, f n k) ≤ (∑ k ∈ S, f n k) +
      Real.exp (1-a) * ((∑' k, f b k) + ∑' k, f c k) := by
    refine ((hf n (by positivity)).tsum_le_tsum ?_ hall.summable).trans_eq hall.tsum_eq
    intro k
    have hk0 := G.residualPower_nonneg (fun z ↦ (h.loops z).1) hhold k x y
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte, f]
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (add_nonneg
        (mul_nonneg (hl b hb' k) hk0) (mul_nonneg (hl c hc' k) hk0)))
    simp only [hk, ↓reduceIte, zero_add, f, ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hk0
    have ho : a * Real.sqrt n < |(k : ℝ) - (1-β)*n| := by
      by_contra! hw
      exact hk (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (lazy_window_supported hβ ha hscale hw)), hw⟩)
    have ha' : a ≤ q * |(k : ℝ) - (1-β)*n| := by
      unfold q
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact ho.le
    rcases le_total 0 ((k : ℝ) - (1-β)*n) with hpos | hneg
    · rw [abs_of_nonneg hpos] at ha'
      exact (lazyPoisson_tilt hβ.le hb (by positivity) hql hsq k ha').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hl c hc' k)) (Real.exp_pos _).le)
    · rw [abs_of_nonpos hneg, mul_neg, ← neg_mul] at ha'
      exact (lazyPoisson_tilt hβ.le hb (by positivity) (by rwa [abs_neg] : |-q| ≤ 1)
        (by rwa [neg_sq]) k ha').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hl b hb' k)) (Real.exp_pos _).le)
  have he (t : ℝ) (ht : 0 ≤ t) : G.poisson t x y = ∑' k, f t k :=
    h.poisson_eq_residual_sum hβ.le hhold ht x y
  rw [he n (by positivity), he b hb', he c hc']
  exact hu.trans (add_le_add (h.residual_poisson_window_le_power hβ ha hhold hn' x y) le_rfl)

private theorem shifted_upper {C b : ℝ} (hC : 0 < C) (hb : 0 < b)
    (hu : ContinuousGaussianUpper G G.poisson C b)
    {n : ℕ} (hn : 4 ≤ (n : ℝ)) (x y : V) (hd : G.distance x y ^ 2 ≤ n)
    {q : ℝ} (hq : -(1/2) ≤ q) :
    G.poisson (n * Real.exp q) x y ≤
      D * C * (G.mass y / G.volume x (Real.sqrt n)) := by
  have ht : (n : ℝ)/2 ≤ n * Real.exp q := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp q]) (by positivity)
  have ht' : 0 < (n : ℝ) * Real.exp q := by linarith
  have hd' : (G.distance x y : ℝ)^2 ≤ n := by exact_mod_cast hd
  have hd'' : (G.distance x y : ℝ) ≤ n * Real.exp q := by
    nlinarith [sq_nonneg ((G.distance x y : ℝ) - 2)]
  have hv := G.volume_pos (Real.sqrt_pos.mpr ht').le (h.loops x).1
  have hw := G.volume_pos (Real.sqrt_nonneg (n : ℝ)) (h.loops x).1
  have hsub : Real.sqrt n ≤ 2 * Real.sqrt (n * Real.exp q) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt ht'.le]
    exact ⟨by positivity, by linarith⟩
  have hvol := (G.volume_mono (x := x) hsub).trans
    (h.doubling x _ (Real.sqrt_pos.mpr ht'))
  have hm := G.mass_nonneg y
  refine (hu _ x y ht' hd'').trans ((mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)))).trans ?_)
  rw [← mul_div_assoc, div_le_div_iff₀ hv hw]
  exact (mul_le_mul_of_nonneg_left hvol (mul_nonneg hC.le hm)).trans_eq (by ring)

theorem near_from_window {β a C b c : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hhold : ∀ x, β ≤ G.transition x x) (hC : 0 < C) (hb : 0 < b)
    (hu : ContinuousGaussianUpper G G.poisson C b)
    (hl : ContinuousNearLower G G.poisson c)
    (htail : Real.exp (1-a) * (2*D*C) ≤ c/2)
    {n : ℕ} (hn : 4 ≤ (n : ℝ)) (hscale : a^2/β^2 ≤ n)
    (x y : V) (hd : G.distance x y ^ 2 ≤ n) :
    (c/2 / Real.exp (1+a^2/β)) * G.mass y / G.volume x (Real.sqrt n) ≤ G.power n x y := by
  have hr : 2 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hq : 1 / Real.sqrt n ≤ 1/2 :=
    (div_le_iff₀ (by linarith : 0 < Real.sqrt n)).mpr (by linarith)
  have h1 := h.shifted_upper hC hb hu hn x y hd (q := 1 / Real.sqrt n)
    ((by norm_num : -((1:ℝ)/2) ≤ 0).trans (by positivity))
  have h2 := h.shifted_upper hC hb hu hn x y hd (q := -(1 / Real.sqrt n)) (by linarith)
  have hl' := hl n x y (by linarith) (by exact_mod_cast hd)
  have hw := h.poisson_window_bound hβ ha hhold (by linarith : 1 ≤ (n : ℝ)) hscale x y
  have he := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.exp_pos (1-a)).le
  have hm := mul_le_mul_of_nonneg_right htail
    (div_nonneg (G.mass_nonneg y) (G.volume_nonneg x (Real.sqrt n)))
  rw [mul_div_assoc] at hl'
  rw [mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hl', hw, he, hm]

end InfiniteGraphHyp

universe u

theorem discreteNearLower_of_continuous (D P α c C b : ℝ)
    (hD : 0 < D) (_hP : 0 < P) (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) :
    ∃ k : ℝ, 0 < k ∧ ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
      ContinuousNearLower G G.poisson c → ContinuousGaussianUpper G G.poisson C b →
      DiscreteNearLower G k := by
  let β := α/2
  have hβ : 0 < β := by unfold β; positivity
  let a := 1 + 4*D*C/c
  have ha : 0 ≤ a := by unfold a; positivity
  have htail : Real.exp (1-a) * (2*D*C) ≤ c/2 := by
    rw [show 1-a = -(4*D*C/c) by unfold a; ring, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)]
    have he := (div_le_iff₀ hc).mp (show 4*D*C/c ≤ Real.exp (4*D*C/c) by
      linarith [Real.add_one_le_exp (4*D*C/c)])
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (a^2/β^2))
  let k := min (α^N * α^N) (c/2 / Real.exp (1+a^2/β))
  refine ⟨k, by unfold k; positivity, ?_⟩
  intro V G h hl hu n x y hn hd
  have hhold (z : V) : β ≤ G.transition z z := by
    have he : α ≤ G.transition z z :=
      (le_div_iff₀ (G.mass_pos (h.loops z).1)).mpr (h.loops z).2
    unfold β
    linarith
  have hm := G.mass_nonneg y
  have hv := G.volume_nonneg x (Real.sqrt n)
  rcases le_or_gt n N with hsmall | hlarge
  · have hreach : G.distance x y ≤ n := by nlinarith
    refine le_trans ?_ (h.power_lower hα hreach)
    obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist x y
    have hm' : α^N * G.mass y ≤ G.volume x (Real.sqrt n) :=
      (h.mass_along_walk hα p N (hp.trans_le (hreach.trans hsmall))).trans
        (Finset.single_le_sum (fun z _ ↦ G.mass_nonneg z)
          (G.mem_ball.mpr (by simp [DelmotteGraph.distance])))
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) hm) hv).trans
    rw [mul_assoc, mul_div_assoc]
    exact (mul_le_of_le_one_right (pow_nonneg hα.le N)
      ((div_le_one (G.volume_pos (Real.sqrt_nonneg _) (h.loops x).1)).mpr hm')).trans
        (pow_le_pow_of_le_one hα.le (h.alpha_le_one x) hsmall)
  · have hh := hN.trans (show (N : ℝ) < n by exact_mod_cast hlarge)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right _ _) hm) hv).trans (h.near_from_window hβ ha hhold hC hb hu hl htail
        ((le_max_left _ _).trans hh.le) ((le_max_right _ _).trans hh.le) x y hd)

end BirkhoffMix
