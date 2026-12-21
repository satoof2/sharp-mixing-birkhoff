module
public import BirkhoffMix.Delmotte.WeightedShort

@[expose] public section
noncomputable section
namespace BirkhoffMix

open DelmotteGraph
open scoped Classical
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ}

namespace DelmotteGraph

theorem energy_nonneg (G : DelmotteGraph V) (B : Finset V) (f : V → ℝ) :
    0 ≤ G.energy B f := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
  mul_nonneg (G.weight_nonneg x y) (sq_nonneg _)

/-- Compare averages by putting both small balls in a single Poincaré
ball. Only edges in the fourfold enlargement of the first ball occur. -/
theorem Poincare.shifted_step (hp : G.Poincare P) (hl : ∀ x, 0 < G.weight x x)
    {c d : V} {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) (hs' : s ≤ 3*r/2)
    (hcd : (G.distance c d : ℝ) ≤ r/2) (f : V → ℝ) :
    G.volume c (r/2) * (G.average c r f - G.average d s f)^2 ≤
      16*P*r^2 * G.energy (G.ball c (4*r)) f := by
  let m := G.average c (2*r) f
  have hpi := hp c (2*r) f (by positivity)
  rw [show 2*(2*r) = 4*r by ring] at hpi
  have bound (y : V) (t : ℝ) (ht : 0 ≤ t)
      (hsub : G.ball c (r/2) ⊆ G.ball y t) (hsup : G.ball y t ⊆ G.ball c (2*r)) :
      G.volume c (r/2) * (G.average y t f - m)^2 ≤
        P * (2*r)^2 * G.energy (G.ball c (4*r)) f := by
    have hv : G.volume c (r/2) ≤ G.volume y t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ ↦ G.mass_nonneg z)
    exact (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans
      ((G.average_deviation _ ht (hl y) f m).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hsup
          (fun z _ _ ↦ mul_nonneg (G.mass_nonneg z) (sq_nonneg _))).trans hpi))
  have ha := bound c r hr.le (G.ball_mono (by linarith)) (G.ball_mono (by linarith))
  have hb := bound d s (hr.le.trans hs)
    ((G.ball_subset_shift d c (r/2)).trans (G.ball_mono (by
      rw [show G.distance d c = G.distance c d from SimpleGraph.dist_comm]
      linarith)))
    ((G.ball_subset_shift c d s).trans (G.ball_mono (by linarith)))
  linarith only [ha, hb, mul_nonneg (G.volume_nonneg c (r/2))
    (sq_nonneg (G.average c r f + G.average d s f - 2*m))]

theorem Doubling.shifted_level (h : G.Doubling D) (hD : 0 ≤ D) (hp : G.Poincare P)
    (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x) (B : Finset V)
    {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) (hs' : s ≤ 3*r/2) (c d : V → V)
    (hc : ∀ x ∈ B, (G.distance x (c x) : ℝ) ≤ 16*r)
    (hsub : ∀ x ∈ B, G.ball (c x) (4*r) ⊆ B)
    (hcd : ∀ x ∈ B, (G.distance (c x) (d x) : ℝ) ≤ r/2) (f : V → ℝ) :
    (∑ x ∈ B, G.mass x * (G.average (c x) r f - G.average (d x) s f)^2) ≤
      16*P*D^6 * G.energy B f * r^2 := by
  have he := h.moving_ball_energy hD hl B B c hr hc hsub f
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 16*P*r^2)).trans_eq (by ring))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hv := G.volume_pos (show 0 ≤ r/2 by positivity) (hl (c x))
  have ht := hp.shifted_step hl hr hs hs' (hcd x hx) f
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_left ht (G.mass_nonneg x)]

end DelmotteGraph

namespace InfiniteGraphHyp
variable (h : InfiniteGraphHyp G D P α)
include h

/-- On the first eight layers the cutoff of radius sixteen is at least
one quarter. This removes the weight in the existing short path estimate. -/
theorem short_unweighted (hD : 0 ≤ D) (ha : 0 < α) {c x : V}
    (hx : x ∈ G.ball c 8) (f : V → ℝ) :
    G.volume c 1 * (f x - f c)^2 ≤
      256 * (D^5 / α) * G.energy (G.ball c 8) f := by
  have hx' : G.distance x c ≤ 8 := by
    rw [show G.distance x c = G.distance c x from SimpleGraph.dist_comm]
    exact_mod_cast G.mem_ball.mp hx
  have hs : G.ball c 8 ⊆ G.ball c (16 : ℕ) := G.ball_mono (by norm_num)
  have hu := h.short_path hD ha (by decide : 0 < (16:ℕ)) (hs hx) hx'
    (by simp [DelmotteGraph.distance]) f
  rw [Finset.inter_eq_left.mpr hs] at hu
  have hb (y : V) (hy : y ∈ G.ball c 8) :
      1/4 ≤ G.cutoffSq c 16 y ∧ G.cutoffSq c 16 y ≤ 1 := by
    have hl := G.mem_ball.mp hy
    have hn := Nat.cast_nonneg (α := ℝ) (G.distance c y)
    unfold cutoffSq
    norm_num only [Nat.cast_ofNat]
    constructor
    · exact (show (1:ℝ)/4 = (1/2)^2 by norm_num).le.trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    · exact (pow_le_pow_left₀ (by linarith) (by linarith : 1 - (G.distance c y : ℝ)/16 ≤ 1) 2).trans
        (by norm_num)
  have he : G.cutoffEnergyOn c 16 (G.ball c 8) f ≤ G.energy (G.ball c 8) f := by
    refine Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun z _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (G.weight_nonneg y z)
      ((min_le_left _ _).trans (hb y hy).2)) (sq_nonneg _)
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb x hx).1 (G.volume_nonneg c 1)) (sq_nonneg (f x - f c))
  linarith only [hw, hu, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ D^5 / α)]

/-- Initial comparison between a boundary vertex and its first inner ball. -/
theorem short_average (hD : 0 ≤ D) (ha : 0 < α) {c x : V}
    (hx : x ∈ G.ball c 8) (f : V → ℝ) :
    G.volume c 1 * (f x - G.average c 2 f)^2 ≤
      1024 * (D^5 / α) * G.energy (G.ball c 8) f := by
  let A := 256 * (D^5 / α) * G.energy (G.ball c 8) f
  have ht : G.volume c 1 * (G.average c 2 f - f c)^2 ≤ A := by
    apply (mul_le_mul_iff_left₀ (G.volume_pos (by norm_num : (0:ℝ) ≤ 2) (h.loops c).1)).mp
    rw [mul_assoc, mul_comm ((G.average c 2 f - f c)^2)]
    apply (mul_le_mul_of_nonneg_left (G.average_deviation c (by norm_num : (0:ℝ) ≤ 2)
      (h.loops c).1 f (f c)) (G.volume_nonneg c 1)).trans
    rw [Finset.mul_sum]
    conv_rhs => rw [volume, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [mul_left_comm, mul_comm A]
    exact mul_le_mul_of_nonneg_left (h.short_unweighted hD ha
      (G.ball_mono (by norm_num : (2:ℝ) ≤ 8) hy) f) (G.mass_nonneg y)
  unfold A at ht
  linarith only [ht, h.short_unweighted hD ha hx f, mul_nonneg (G.volume_nonneg c 1)
    (sq_nonneg (f x + G.average c 2 f - 2*f c))]

theorem short_level (hD : 0 ≤ D) (ha : 0 < α) (B : Finset V) (c : V → V)
    (hc : ∀ x, G.distance x (c x) ≤ 8)
    (hsub : ∀ x ∈ B, G.ball (c x) 8 ⊆ B) (f : V → ℝ) :
    (∑ x ∈ B, G.mass x * (f x - G.average (c x) 2 f)^2) ≤
      1024 * (D^5 / α) * (D^6 * G.energy B f) := by
  have he := h.doubling.moving_ball_energy hD (fun x ↦ (h.loops x).1) B B c
    (by norm_num : (0:ℝ) < 2) (fun x _ ↦ by
      have : (G.distance x (c x) : ℝ) ≤ 8 := by exact_mod_cast hc x
      linarith) (by norm_num; exact hsub) f
  norm_num at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hx : x ∈ G.ball (c x) 8 := G.mem_ball.mpr (by
    rw [show G.distance (c x) x = G.distance x (c x) from SimpleGraph.dist_comm]
    exact_mod_cast hc x)
  have hv := G.volume_pos (by norm_num : (0:ℝ) ≤ 1) (h.loops (c x)).1
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_left (h.short_average hD ha hx f) (G.mass_nonneg x)]

omit h in
def ballErrorConstant (D P α : ℝ) : ℝ :=
  2 * (1024 * (D^5 / α) * D^6 + 16*P*D^6 * (18/4)^2)

omit h in
theorem ballErrorConstant_nonneg (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < α) :
    0 ≤ ballErrorConstant D P α := by
  unfold ballErrorConstant
  positivity

/-- Stop the inward path at depth N, possibly well before reaching o.
The terminal average is local, and both estimates use only the original ball. -/
theorem inward_average_error (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < α)
    (o : V) {R : ℝ} {N : ℕ} (hN : 8 ≤ N) (hR : (N : ℝ) ≤ R) (f : V → ℝ) :
    ∃ c : V → V, (∀ x ∈ G.ball o R, (N : ℝ) + G.distance o (c x) ≤ R) ∧
      (∑ x ∈ G.ball o R, G.mass x * (f x - G.average (c x) ((N:ℝ)/4) f)^2) ≤
        ballErrorConstant D P α * G.energy (G.ball o R) f * (N:ℝ)^2 := by
  obtain ⟨c, h₀, _, hdepth, hdist⟩ := inward_centers G o
  let B := G.ball o R
  have hc (k : ℕ) (x : V) : G.distance x (c k x) ≤ k := by
    simpa [h₀] using hdist 0 k x (Nat.zero_le k)
  have room (k : ℕ) (hk : k ≤ N) (x : V) (hx : x ∈ B) :
      (k : ℝ) + G.distance o (c k x) ≤ R := by
    have ht := hdepth k x
    by_cases hh : k ≤ G.distance o x
    · apply le_trans _ (G.mem_ball.mp hx)
      exact_mod_cast (show k + G.distance o (c k x) ≤ G.distance o x by omega)
    · apply le_trans _ hR
      exact_mod_cast (show k + G.distance o (c k x) ≤ N by omega)
  have sub (k : ℕ) (hk : k ≤ N) (x : V) (hx : x ∈ B) :
      G.ball (c k x) (4*((k:ℝ)/4)) ⊆ B :=
    (G.ball_subset_shift o _ _).trans (G.ball_mono (by linarith [room k hk x hx]))
  refine ⟨c N, room N le_rfl, ?_⟩
  let a (i : ℕ) (x : V) := G.average (c i x) ((i:ℝ)/4) f
  let K := 16*P*D^6 * G.energy B f
  have he := G.energy_nonneg B f
  have hk : 0 ≤ K := by unfold K; positivity
  have hb : (∑ x ∈ B, G.mass x * (a 8 x - a N x)^2) ≤ K * (18*(N:ℝ)/4)^2 := by
    refine inward_chain B G.mass (fun x _ ↦ G.mass_nonneg x) a hN hk ?_
    intro i j hp hl hu hm
    have hp' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hl' : (i : ℝ) ≤ j := by exact_mod_cast hl
    have hm' : 8 * (j : ℝ) ≤ 9 * i := by
      exact_mod_cast (show 8 * j ≤ 9 * i by omega)
    refine h.doubling.shifted_level hD h.poincare hP (fun x ↦ (h.loops x).1) B
      (by positivity) (by linarith) (by linarith)
      (c i) (c j) ?_ (sub _ (hl.trans hu)) ?_ f
    · intro x _
      have hh : (G.distance x (c i x) : ℝ) ≤ i := by exact_mod_cast hc i x
      linarith
    · intro x _
      have hh := hdist _ _ x hl
      have ht : 8 * (G.distance (c i x) (c j x) : ℝ) ≤ i := by
        exact_mod_cast (show 8 * G.distance (c i x) (c j x) ≤ i by omega)
      linarith
  have ht : (∑ x ∈ B, G.mass x * (f x - a 8 x)^2) ≤
      1024 * (D^5 / α) * (D^6 * G.energy B f) := by
    have hs := sub 8 hN
    norm_num at hs
    simpa [a, show (8:ℝ)/4 = 2 by norm_num] using h.short_level hD ha B (c 8) (hc 8) hs f
  calc
    _ ≤ ∑ x ∈ B, 2 * (G.mass x * (f x - a 8 x)^2 + G.mass x * (a 8 x - a N x)^2) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      change G.mass x * (f x - a N x)^2 ≤ _
      linarith only [mul_nonneg (G.mass_nonneg x) (sq_nonneg (f x - 2*a 8 x + a N x))]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hn : (8:ℝ) ≤ N := by exact_mod_cast hN
      have hh := le_mul_of_one_le_right
        (by positivity : 0 ≤ 1024 * (D^5 / α) * (D^6 * G.energy B f))
        (by nlinarith : 1 ≤ (N:ℝ)^2)
      unfold ballErrorConstant
      unfold K at hb
      unfold B at *
      linarith only [ht, hb, hh]

/-- Tail bound with no extension of f outside the ball. Once the
resolution drops below eight, the atom bound makes the tail empty. -/
theorem ball_square_tail (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < α)
    (o : V) {R : ℝ} (hR : 0 < R) (f : V → ℝ) (k : ℕ) :
    (∑ x ∈ (G.ball o R).filter (fun x ↦
      4 * D^(k+5) * (∑ y ∈ G.ball o R, G.mass y * (f y)^2) <
        G.volume o R * (f x)^2), G.mass x * (f x)^2) ≤
      4 * ballErrorConstant D P α * G.energy (G.ball o R) f * (R / 2^k)^2 := by
  let r := R / 2^k
  let B := G.ball o R
  let M := ∑ y ∈ B, G.mass y * (f y)^2
  have hM : 0 ≤ M := Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  have hC := ballErrorConstant_nonneg hD hP ha
  have hE := G.energy_nonneg (G.ball o R) f
  by_cases hs : r < 8
  · have hsmall : 4*R ≤ 2^(k+5) := by
      rw [pow_add]
      linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)).mp hs]
    apply le_trans (b := 0) _ (by positivity)
    refine Finset.sum_nonpos fun x hx ↦ ?_
    obtain ⟨hx, ht⟩ := Finset.mem_filter.mp hx
    have hv := h.doubling.atom_bound hD hsmall hx
    have hm : G.mass x * (f x)^2 ≤ M :=
      Finset.single_le_sum (f := fun y ↦ G.mass y * (f y)^2)
        (fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)) hx
    change 4 * D^(k+5) * M < _ at ht
    exfalso
    linarith only [ht, mul_le_mul_of_nonneg_right hv (sq_nonneg (f x)),
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ D^(k+5)),
      mul_nonneg (by positivity : 0 ≤ D^(k+5)) hM]
  let N := ⌊r⌋₊
  have hn : (N:ℝ) ≤ r := Nat.floor_le hr.le
  have hn' : r < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hN : 8 ≤ N := Nat.le_floor (by simpa using le_of_not_gt hs)
  have hN' : (8:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c, hc, he⟩ := h.inward_average_error hD hP ha o hN (hn.trans hr') f
  let s := (N:ℝ)/4
  have hp : 0 < s := by unfold s; linarith
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg N) hn 2
  have ht := he.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg hC hE))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by unfold r; ring))
  conv_rhs => rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (g := fun x ↦ 4 * (G.mass x *
    (f x - G.average (c x) s f)^2)) ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun x _ _ ↦ mul_nonneg (by norm_num)
        (mul_nonneg (G.mass_nonneg x) (sq_nonneg _))))
  intro x hx
  obtain ⟨hxo, ht⟩ := Finset.mem_filter.mp hx
  have hv : G.volume o R ≤ D^(k+5) * G.volume (c x) s := by
    apply h.doubling.volume_compare_dyadic hD _ _ hp
    rw [show G.distance (c x) o = G.distance o (c x) from SimpleGraph.dist_comm, pow_add]
    have hh := mul_le_mul_of_nonneg_left (show r ≤ 2*(N:ℝ) by linarith)
      (by positivity : 0 ≤ (2:ℝ)^k)
    rw [show 2^k * r = R from mul_div_cancel₀ _ (by positivity)] at hh
    unfold s
    linarith [hc x hxo]
  have hsub : G.ball (c x) s ⊆ B :=
    (G.ball_subset_shift o _ _).trans (G.ball_mono (by unfold s; linarith [hc x hxo]))
  have ha' : G.volume (c x) s * (G.average (c x) s f)^2 ≤ M := by
    have hu := G.average_deviation (c x) hp.le (h.loops _).1 f 0
    simp only [sub_zero] at hu
    exact hu.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun y _ _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)))
  have hh : 4 * (G.average (c x) s f)^2 ≤ (f x)^2 := by
    apply (mul_le_mul_iff_right₀ (G.volume_pos hR.le (h.loops o).1)).mp
    change 4 * D^(k+5) * M < _ at ht
    linarith only [ht, mul_le_mul_of_nonneg_right hv (sq_nonneg (G.average (c x) s f)),
      mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ D^(k+5))]
  rw [mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (G.mass_nonneg x)
  linarith only [hh, sq_nonneg (f x - 2*G.average (c x) s f)]

/-- Proposition 2.4 on the original ball. The exponent only uses doubling.
There is no support or boundary condition on f. -/
theorem ball_sobolev {q : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : 0 < α)
    (hq : 0 < q) (hd : D ^ q ≤ 2) (o : V) {R : ℝ} (hR : 0 < R) (f : V → ℝ) :
    let S := 1 + 4 * D^5 + 8 * ballErrorConstant D P α
    ((∑ x ∈ G.ball o R, G.mass x * ((f x)^2)^(1+q)) / G.volume o R)^((1+q)⁻¹) ≤
      S / G.volume o R *
        (R^2 * G.energy (G.ball o R) f + ∑ x ∈ G.ball o R, G.mass x * (f x)^2) := by
  intro S
  let M := ∑ x ∈ G.ball o R, G.mass x * (f x)^2
  let E := G.energy (G.ball o R) f
  let K := ballErrorConstant D P α
  let T := S * (R^2 * E + M)
  have hv := G.volume_pos hR.le (h.loops o).1
  have hM : 0 ≤ M := Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  have hE : 0 ≤ E := G.energy_nonneg _ _
  have hK : 0 ≤ K := ballErrorConstant_nonneg hD hP ha
  have hS : 0 ≤ S := by change 0 ≤ 1 + 4 * D^5 + 8*K; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hc : 4*D^5*M ≤ T := by
    apply mul_le_mul (by change 4*D^5 ≤ 1 + 4*D^5 + 8*K; linarith)
      (le_add_of_nonneg_left (by positivity)) hM hS
  have hc' : M + 2*(4*K*E*R^2) ≤ T := by
    change _ ≤ (1 + 4 * D^5 + 8*K) * (R^2*E + M)
    linarith only [mul_nonneg (sq_nonneg R) hE,
      mul_nonneg (by positivity : 0 ≤ 4*D^5) (add_nonneg (mul_nonneg (sq_nonneg R) hE) hM),
      mul_nonneg hK hM]
  have hh := h.doubling.sobolev_of_tail hD hq hd o (R := R) (Finset.Subset.refl _) f 5
    (by positivity : 0 ≤ 4*K*E*R^2) (fun k ↦ by
      rw [mul_div_assoc, ← div_pow]
      exact h.ball_square_tail hD hP ha o hR f k)
  have hL : 0 ≤ ∑ x ∈ G.ball o R, G.mass x * ((f x)^2)^(1+q) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (G.mass_nonneg x) (by positivity)
  rw [div_mul_eq_mul_div]
  change _ ≤ T / G.volume o R
  rw [Real.rpow_inv_le_iff_of_pos (div_nonneg hL hv.le) (div_nonneg hT hv.le) (by positivity),
    Real.rpow_add_of_nonneg (div_nonneg hT hv.le) zero_le_one hq.le, Real.rpow_one,
    mul_comm (T / _), Real.div_rpow hT hv.le, ← mul_div_assoc, div_le_div_iff_of_pos_right hv,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_trans _ (hh.trans (mul_le_mul (Real.rpow_le_rpow (by positivity) hc hq.le)
    hc' (by positivity) (by positivity)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ le_of_eq ?_
  rw [Real.rpow_add_of_nonneg (sq_nonneg _) zero_le_one hq.le, Real.rpow_one,
    Real.mul_rpow hv.le (sq_nonneg _)]
  ring

end InfiniteGraphHyp

universe u

/-- Quantifier order for the Sobolev-Poincaré inequality. The exponent is
fixed by D before P and α are given. -/
theorem uniform_ball_sobolev (D : ℝ) (hD : 0 < D) :
    ∃ ν : ℝ, 1 < ν ∧ ∀ P α : ℝ, 0 < P → 0 < α →
      ∃ S : ℝ, 0 < S ∧ ∀ (V : Type u) (G : DelmotteGraph V),
        InfiniteGraphHyp G D P α → ∀ (o : V) (R : ℝ), 0 < R → ∀ f : V → ℝ,
          ((∑ x ∈ G.ball o R, G.mass x * ((f x)^2)^ν) / G.volume o R)^ν⁻¹ ≤
            S / G.volume o R *
              (R^2 * G.energy (G.ball o R) f + ∑ x ∈ G.ball o R, G.mass x * (f x)^2) := by
  obtain ⟨q, hq, _, hd⟩ := sobolev_exponent D hD.le
  refine ⟨1+q, by linarith, ?_⟩
  intro P α hP ha
  have hk := InfiniteGraphHyp.ballErrorConstant_nonneg hD.le hP.le ha
  exact ⟨1 + 4 * D^5 + 8 * InfiniteGraphHyp.ballErrorConstant D P α, by positivity,
    fun _ _ h o _ hr f ↦ h.ball_sobolev hD.le hP.le ha hq hd o hr f⟩

end BirkhoffMix
