module
public import BirkhoffMix.Delmotte.Volume
public import BirkhoffMix.Delmotte.WeightedOverlap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph
variable {V : Type*} {G : DelmotteGraph V} {D : ℝ}

/-- At bounded radii doubling alone controls each atom of the normalized
ball. The exponent k depends only on the chosen upper bound on the radius. -/
theorem Doubling.atom_bound (h : G.Doubling D) (hD : 0 ≤ D)
    {x y : V} {r : ℝ} {k : ℕ} (hr : 4*r ≤ 2^k) (hy : y ∈ G.ball x r) :
    G.volume x r ≤ D^k * G.mass y := by
  have hd := G.mem_ball.mp hy
  have he : G.distance y x = G.distance x y := SimpleGraph.dist_comm
  have hs := h.volume_compare_dyadic hD y x (r := 1/2) (R := r) (by norm_num) k
    (by rw [he]; linarith)
  have hball : G.ball y (1/2) = {y} := by
    ext z
    rw [G.mem_ball, Finset.mem_singleton]
    constructor
    · intro hz
      by_contra hne
      have hl : (1 : ℝ) ≤ G.distance y z := by
        exact_mod_cast (G.connected_graph.pos_dist_of_ne (Ne.symm hne) : 1 ≤ G.distance y z)
      linarith
    · rintro rfl
      simp [distance]
  have hm : G.volume y (1/2) = G.mass y := by rw [volume, hball, Finset.sum_singleton]
  exact hm ▸ hs

/-- Squared form of the normalized L⁴ estimate on small balls. -/
theorem Doubling.small_sobolev (h : G.Doubling D) (hD : 0 ≤ D)
    (x : V) {r : ℝ} {k : ℕ} (hr : 4*r ≤ 2^k) (f : V → ℝ) :
    G.volume x r * (∑ y ∈ G.ball x r, G.mass y * f y ^ 4) ≤
      D^k * (∑ y ∈ G.ball x r, G.mass y * f y ^ 2)^2 := by
  let M := ∑ y ∈ G.ball x r, G.mass y * f y ^ 2
  change _ ≤ D^k * M^2
  rw [sq M, ← mul_assoc]
  conv_rhs => rhs; unfold M
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  have hm : G.mass y * f y ^ 2 ≤ M := Finset.single_le_sum
    (fun z _ ↦ mul_nonneg (G.mass_nonneg z) (sq_nonneg (f z))) hy
  calc
    _ = (G.volume x r * f y ^ 2) * (G.mass y * f y ^ 2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (G.mass_nonneg y) (sq_nonneg _))
      refine (mul_le_mul_of_nonneg_right (h.atom_bound hD hr hy) (sq_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (pow_nonneg hD _)

/-- Jensen's inequality for the squared deviation from a constant. -/
theorem average_deviation (x : V) {r : ℝ} (hr : 0 ≤ r)
    (hx : 0 < G.weight x x) (f : V → ℝ) (b : ℝ) :
    G.volume x r * (G.average x r f - b)^2 ≤
      ∑ y ∈ G.ball x r, G.mass y * (f y - b)^2 := by
  let a := G.average x r f
  have hz : (∑ y ∈ G.ball x r, G.mass y * (f y - a)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (G.volume_pos hr hx).ne').symm
  calc
    _ = ∑ y ∈ G.ball x r, (G.mass y * (a-b)^2 +
          2*(a-b) * (G.mass y * (f y - a))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
        ← Finset.sum_mul]
      rfl
    _ ≤ _ := Finset.sum_le_sum fun y _ ↦ by
      linarith only [mul_nonneg (G.mass_nonneg y) (sq_nonneg (f y - a))]

/-- A single dyadic step in the telescoping estimate, valid at all radii. -/
theorem Poincare.average_step {P : ℝ} (h : G.Poincare P)
    (x : V) (hx : 0 < G.weight x x) {r : ℝ} (hr : 0 < r) (f : V → ℝ) :
    G.volume x r * (G.average x r f - G.average x (2*r) f)^2 ≤
      P * (2*r)^2 * G.energy (G.ball x (4*r)) f := by
  rw [show 4*r = 2*(2*r) by ring]
  apply (G.average_deviation x hr.le hx f _).trans
  apply le_trans _ (h x (2*r) f (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg (G.ball_mono (by linarith))
    fun y _ _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)

/-- The moving overlap estimate applies to the ordinary energy even when
the set of centers is shifted inwards to keep all edges inside B. -/
theorem Doubling.moving_ball_energy (h : G.Doubling D) (hD : 0 ≤ D)
    (hl : ∀ x, 0 < G.weight x x) (S B : Finset V) (c : V → V)
    {r : ℝ} (hr : 0 < r) (hc : ∀ x ∈ S, (G.distance x (c x) : ℝ) ≤ 16*r)
    (hs : ∀ x ∈ S, G.ball (c x) (4*r) ⊆ B) (f : V → ℝ) :
    (∑ x ∈ S, G.mass x / G.volume (c x) (r/2) * G.energy (G.ball (c x) (4*r)) f) ≤
      D^6 * G.energy B f := by
  classical
  let w (x : V) := G.mass x / G.volume (c x) (r/2)
  let e (y z : V) := G.weight y z * (f z - f y)^2
  let E (y : V) := ∑ z ∈ B, e y z
  have hn (y z : V) : 0 ≤ e y z := mul_nonneg (G.weight_nonneg y z) (sq_nonneg _)
  have hw (x : V) : 0 ≤ w x := div_nonneg (G.mass_nonneg x) (G.volume_nonneg _ _)
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ B, (if y ∈ G.ball (c x) (4*r) then w x else 0) * E y := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
      have hf : B.filter (fun y ↦ y ∈ G.ball (c x) (4*r)) = G.ball (c x) (4*r) := by
        ext y
        exact Finset.mem_filter.trans ⟨And.right, fun hy ↦ ⟨hs x hx hy, hy⟩⟩
      rw [hf, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (hs x hx) (fun z _ _ ↦ hn y z)
    _ ≤ _ := by
      rw [Finset.sum_comm, energy, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h.moving_overlap hD hl S c hr hc y)
        (Finset.sum_nonneg fun z _ ↦ hn y z)

/-- The dyadic differences have a uniform L² bound on every finite
set of centers whose enlarged balls stay in B. -/
theorem Doubling.average_step_sum {P : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (S B : Finset V) {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ S, G.ball x (4*r) ⊆ B) (f : V → ℝ) :
    (∑ x ∈ S, G.mass x * (G.average x r f - G.average x (2*r) f)^2) ≤
      4 * P * D^6 * G.energy B f * r^2 := by
  have hsum := h.moving_ball_energy hD hl S B id hr
    (fun x _ ↦ by simp only [id, distance, SimpleGraph.dist_self, Nat.cast_zero]; positivity) hs f
  simp only [id] at hsum
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ P * (2*r)^2)).trans_eq (by ring))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hv := G.volume_pos (show 0 ≤ r/2 by positivity) (hl x)
  have hd := (mul_le_mul_of_nonneg_right
    (G.volume_mono (x := x) (by linarith : r/2 ≤ r))
    (sq_nonneg (G.average x r f - G.average x (2*r) f))).trans
    (hp.average_step x (hl x) hr f)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_left hd (G.mass_nonneg x)]

theorem average_singleton (x : V) (hx : 0 < G.weight x x)
    {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) (f : V → ℝ) :
    G.average x r f = f x := by
  have hb : G.ball x r = {x} := by
    ext y
    rw [G.mem_ball, Finset.mem_singleton]
    constructor
    · intro hy
      by_contra hne
      have he : (1 : ℝ) ≤ G.distance x y := by
        exact_mod_cast (G.connected_graph.pos_dist_of_ne (Ne.symm hne) : 1 ≤ G.distance x y)
      linarith
    · rintro rfl
      simpa [distance] using hr
  rw [average, volume, hb, Finset.sum_singleton, Finset.sum_singleton,
    mul_div_cancel_left₀ _ (G.mass_pos hx).ne']

/-- The dyadic series terminates at singleton balls. The factor two
from squaring the sum is absorbed by the squared radius at the next level. -/
theorem Doubling.average_error {P : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (S B : Finset V) {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ S, G.ball x (2*r) ⊆ B) (f : V → ℝ) :
    (∑ x ∈ S, G.mass x * (f x - G.average x r f)^2) ≤
      4 * P * D^6 * G.energy B f * r^2 := by
  have he : 0 ≤ G.energy B f := Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦
    mul_nonneg (G.weight_nonneg y z) (sq_nonneg _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)
  induction n generalizing r with
  | zero =>
    rw [pow_zero] at hn
    simp only [G.average_singleton _ (hl _) hr.le hn f, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, Finset.sum_const_zero]
    positivity
  | succ n ih =>
    rw [pow_succ] at hn
    have hhalf : 0 < r/2 := by positivity
    have h₁ := ih hhalf (fun x hx ↦ (G.ball_mono (by linarith)).trans (hs x hx))
      (by linarith)
    have h₂ := h.average_step_sum hD hp hP hl S B hhalf
      (fun x hx ↦ by rw [show 4*(r/2) = 2*r by ring]; exact hs x hx) f
    rw [show 2*(r/2) = r by ring] at h₂
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    linarith only [mul_nonneg (G.mass_nonneg x)
      (sq_nonneg (f x - 2*G.average x (r/2) f + G.average x r f))]

/-- L² mass above a dyadic threshold. The radius decreases by two
at each level, so the tail bound decreases by four. -/
theorem Doubling.square_tail {P : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (o : V) {R : ℝ} (hR : 0 < R) (f : V → ℝ) (k : ℕ) :
    (∑ x ∈ (G.ball o R).filter (fun x ↦
      4 * D^(k+1) * (∑ y ∈ G.ball o (3*R), G.mass y * (f y)^2) <
        G.volume o R * (f x)^2), G.mass x * (f x)^2) ≤
      16 * P * D^6 * G.energy (G.ball o (3*R)) f * (R / 2^k)^2 := by
  let r := R / 2^k
  let B := G.ball o (3*R)
  let M := ∑ y ∈ B, G.mass y * (f y)^2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  have hs (x : V) (hx : x ∈ G.ball o R) : G.ball x (2*r) ⊆ B :=
    (G.ball_subset_shift o x (2*r)).trans (G.ball_mono (by linarith [G.mem_ball.mp hx]))
  have he := h.average_error hD hp hP hl _ B hr hs f
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by unfold B r; ring))
  conv_rhs => rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (g := fun x ↦ 4 * (G.mass x *
    (f x - G.average x r f)^2)) ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun x _ _ ↦ mul_nonneg (by norm_num)
        (mul_nonneg (G.mass_nonneg x) (sq_nonneg _))))
  intro x hx
  obtain ⟨hxo, ht⟩ := Finset.mem_filter.mp hx
  have hv : G.volume o R ≤ D^(k+1) * G.volume x r := by
    apply h.volume_compare_dyadic hD x o hr
    rw [show G.distance x o = G.distance o x from SimpleGraph.dist_comm,
      pow_succ', mul_assoc, show 2^k * r = R from mul_div_cancel₀ _ (by positivity)]
    linarith [G.mem_ball.mp hxo]
  have ha : G.volume x r * (G.average x r f)^2 ≤ M := by
    have hu := G.average_deviation x hr.le (hl x) f 0
    simp only [sub_zero] at hu
    exact hu.trans (Finset.sum_le_sum_of_subset_of_nonneg
      ((G.ball_mono (by linarith : r ≤ 2*r)).trans (hs x hxo))
      (fun y _ _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)))
  have hh : 4 * (G.average x r f)^2 ≤ (f x)^2 := by
    apply (mul_le_mul_iff_right₀ (G.volume_pos hR.le (hl o))).mp
    change 4 * D^(k+1) * M < _ at ht
    linarith only [ht, mul_le_mul_of_nonneg_right hv (sq_nonneg (G.average x r f)),
      mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ D^(k+1))]
  rw [mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (G.mass_nonneg x)
  linarith only [hh, sq_nonneg (f x - 2*G.average x r f)]

/-- Integrate a geometric tail bound by increasing a truncation threshold.
The remainder halves at each step. -/
private theorem tail_moment (S : Finset V) (w t : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    {H E : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E)
    (ht : ∀ k : ℕ, (∑ x ∈ S.filter (fun x ↦ H * 2^k < t x), w x) ≤ E / (2^k)^2)
    (N : ℕ) (hN : ∀ x ∈ S, t x ≤ H * 2^N) :
    (∑ x ∈ S, w x * t x) ≤ H * ((∑ x ∈ S, w x) + 2*E) := by
  let F (k : ℕ) := ∑ x ∈ S, w x * min (t x) (H * 2^k)
  have hb (k : ℕ) : F k + 2*H*E / 2^k ≤ H * ((∑ x ∈ S, w x) + 2*E) := by
    induction k with
    | zero =>
      have hh : F 0 ≤ (∑ x ∈ S, w x) * H := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
          (by simp) (hw x hx)
      linarith
    | succ k ih =>
      have hd : F (k+1) ≤ F k + (∑ x ∈ S.filter (fun x ↦ H * 2^k < t x), w x) *
          (H * 2^k) := by
        unfold F
        rw [Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        split
        · rename_i hh
          rw [min_eq_right hh.le, ← mul_add, pow_succ]
          exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans_eq (by ring)) (hw x hx)
        · rename_i hh
          rw [min_eq_left (le_of_not_gt hh), add_zero]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw x hx)
      have hg : E / (2^k)^2 * (H * 2^k) + 2*H*E / 2^(k+1) = 2*H*E / 2^k := by
        rw [pow_succ]; field_simp; ring
      linarith only [hd, ih, hg, mul_le_mul_of_nonneg_right (ht k)
        (by positivity : 0 ≤ H * 2^k)]
  have he : F N = ∑ x ∈ S, w x * t x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [min_eq_left (hN x hx)]
  rw [← he]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*H*E / 2^N)).trans (hb N)

/-- The same tail-to-moment argument works with either a larger energy
ball or inward-moving averages on the original ball. -/
theorem Doubling.sobolev_of_tail {q E : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hq : 0 < q) (hd : D ^ q ≤ 2) (o : V) {R : ℝ} {B : Finset V}
    (hs : G.ball o R ⊆ B) (f : V → ℝ) (m : ℕ) (hE : 0 ≤ E)
    (htail : ∀ k : ℕ, (∑ x ∈ (G.ball o R).filter (fun x ↦
      4 * D^(k+m) * (∑ y ∈ B, G.mass y * (f y)^2) < G.volume o R * (f x)^2),
      G.mass x * (f x)^2) ≤ E / (2^k)^2) :
    let M := ∑ y ∈ B, G.mass y * (f y)^2
    (∑ x ∈ G.ball o R, G.mass x * (f x)^2 * (G.volume o R * (f x)^2)^q) ≤
      (4 * D^m * M)^q * (M + 2*E) := by
  intro M
  let S := G.ball o R
  let w (x : V) := G.mass x * (f x)^2
  let t (x : V) := (G.volume o R * (f x)^2)^q
  let H := (4 * D^m * M)^q
  have hw (x : V) : 0 ≤ w x := mul_nonneg (G.mass_nonneg x) (sq_nonneg _)
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ ↦ hw x
  have hH : 0 ≤ H := by unfold H; positivity
  have bound (k : ℕ) (x : V) (hx : G.volume o R * (f x)^2 ≤ 4 * D^(k+m) * M) :
      t x ≤ H * 2^k := by
    rw [show 4 * D^(k+m) * M = 4 * D^m * M * D^k by rw [pow_add]; ring] at hx
    have hu := Real.rpow_le_rpow (mul_nonneg (G.volume_nonneg o R) (sq_nonneg _)) hx hq.le
    rw [Real.mul_rpow (by positivity : 0 ≤ 4*D^m*M) (by positivity : 0 ≤ D^k),
      ← Real.rpow_natCast_mul hD, mul_comm (k : ℝ), Real.rpow_mul_natCast hD] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd k) hH)
  have ht (k : ℕ) : (∑ x ∈ S.filter (fun x ↦ H * 2^k < t x), w x) ≤ E / (2^k)^2 := by
    have hh := htail k
    refine le_trans ?_ hh
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ ↦ hw x)
    intro x hx
    obtain ⟨hy, hz⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hy, lt_of_not_ge fun hu ↦ (bound k x hu).not_gt hz⟩
  obtain ⟨N, hn⟩ := pow_unbounded_of_one_lt (4*R) (by norm_num : (1:ℝ) < 2)
  have hN (x : V) (hx : x ∈ S) : t x ≤ H * 2^N := by
    apply bound
    have hv := h.atom_bound hD (hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N m))) hx
    change G.volume o R ≤ D^(N+m) * G.mass x at hv
    have hm : G.mass x * (f x)^2 ≤ M := Finset.single_le_sum (f := w)
      (fun y _ ↦ hw y) (hs hx)
    linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (f x)),
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ D^(N+m)),
      mul_nonneg (by positivity : 0 ≤ D^(N+m)) hM]
  apply (tail_moment S w t (fun x _ ↦ hw x) hH hE ht N hN).trans
  apply mul_le_mul_of_nonneg_left _ hH
  exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ ↦ hw x)) _

/-- Multiplicative local Sobolev inequality. For q > 0 the left side
has exponent 2(1+q). No support restriction is needed on the triple ball. -/
theorem Doubling.local_sobolev {P q : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) (o : V) {R : ℝ} (hR : 0 < R) (f : V → ℝ) :
    let M := ∑ y ∈ G.ball o (3*R), G.mass y * (f y)^2
    (∑ x ∈ G.ball o R, G.mass x * (f x)^2 * (G.volume o R * (f x)^2)^q) ≤
      (4 * D * M)^q * (M + 32 * P * D^6 * G.energy (G.ball o (3*R)) f * R^2) := by
  have he : 0 ≤ G.energy (G.ball o (3*R)) f := Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.weight_nonneg x y) (sq_nonneg _)
  have hh := h.sobolev_of_tail hD hq hd o
    (G.ball_mono (by linarith : R ≤ 3*R)) f 1
    (by positivity : 0 ≤ 16 * P * D^6 * G.energy (G.ball o (3*R)) f * R^2) (fun k ↦ by
      rw [mul_div_assoc, ← div_pow]
      exact h.square_tail hD hp hP hl o hR f k)
  rw [pow_one] at hh
  rw [show (32:ℝ) = 2*16 by norm_num, mul_assoc 2, mul_assoc 2, mul_assoc 2,
    mul_assoc 2]
  exact hh

/-- The gain in integrability is chosen before the graph. -/
theorem sobolev_exponent (D : ℝ) (hD : 0 ≤ D) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ D ^ q ≤ 2 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  have hu : D ≤ (2:ℝ)^(n+1) := hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have he : (1:ℝ) ≤ ((n+1 : ℕ) : ℝ) := by simp
  refine ⟨((n+1 : ℕ) : ℝ)⁻¹, by positivity, inv_le_one_of_one_le₀ he, ?_⟩
  exact (Real.rpow_le_rpow hD hu (by positivity : (0:ℝ) ≤ ((n+1 : ℕ) : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (by norm_num) (Nat.succ_ne_zero n))

/-- A spatial cutoff vanishing on the inner boundary creates no energy
on edges crossing the ball. -/
theorem energy_eq_of_interior {S B : Finset V} (hs : S ⊆ B) (f : V → ℝ)
    (hf : ∀ x, f x ≠ 0 → x ∈ S ∧ G.neighbors x ⊆ S) :
    G.energy S f = G.energy B f := by
  have hz (x y : V) (hx : x ∉ S) : G.weight x y * (f y - f x)^2 = 0 := by
    have he : f x = 0 := by_contra fun h ↦ hx (hf x h).1
    by_cases hy : f y = 0
    · simp [he, hy]
    have hn : ¬ 0 < G.weight x y := fun h ↦ hx ((hf y hy).2
      (G.mem_neighbors.mpr (by rwa [G.weight_symm])))
    rw [le_antisymm (not_lt.mp hn) (G.weight_nonneg x y), zero_mul]
  unfold energy
  symm
  rw [← Finset.sum_subset hs (fun x _ hx ↦
    Finset.sum_eq_zero (fun y _ ↦ hz x y hx) :
      ∀ x ∈ B, x ∉ S → (∑ y ∈ B, G.weight x y * (f y - f x)^2) = 0)]
  symm
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_subset hs fun y _ hy ↦ ?_
  rw [G.weight_symm, sub_sq_comm]
  exact hz y x hy

theorem Doubling.sobolev_interior {P q : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) (o : V) {R : ℝ} (hR : 0 < R) (f : V → ℝ)
    (hf : ∀ x, f x ≠ 0 → x ∈ G.ball o R ∧ G.neighbors x ⊆ G.ball o R) :
    let M := ∑ y ∈ G.ball o R, G.mass y * (f y)^2
    (∑ x ∈ G.ball o R, G.mass x * (f x)^2 * (G.volume o R * (f x)^2)^q) ≤
      (4 * D * M)^q * (M + 32 * P * D^6 * G.energy (G.ball o R) f * R^2) := by
  have hs : G.ball o R ⊆ G.ball o (3*R) := G.ball_mono (by linarith)
  have hm : (∑ y ∈ G.ball o R, G.mass y * (f y)^2) =
      ∑ y ∈ G.ball o (3*R), G.mass y * (f y)^2 := by
    refine Finset.sum_subset hs fun x _ hx ↦ ?_
    have he : f x = 0 := by_contra fun h ↦ hx (hf x h).1
    simp [he]
  intro M
  unfold M
  rw [hm, energy_eq_of_interior hs f hf]
  exact h.local_sobolev hD hp hP hl hq hd o hR f

/-- Normalized form for space-time iteration. The first factor can be
estimated by a time supremum and the second integrated in time. -/
theorem Doubling.sobolev_moser {P q : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) (o : V) {R : ℝ} (hR : 0 < R) (f : V → ℝ)
    (hf : ∀ x, f x ≠ 0 → x ∈ G.ball o R ∧ G.neighbors x ⊆ G.ball o R) :
    let M := ∑ y ∈ G.ball o R, G.mass y * (f y)^2
    (∑ x ∈ G.ball o R, G.mass x * ((f x)^2)^(1+q)) / G.volume o R ≤
      (4 * D * M / G.volume o R)^q *
        ((M + 32 * P * D^6 * G.energy (G.ball o R) f * R^2) / G.volume o R) := by
  intro M
  have hv := G.volume_pos hR.le (hl o)
  have hm : 0 ≤ M := Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  rw [Real.div_rpow (by positivity) hv.le, ← mul_div_assoc, div_le_div_iff_of_pos_right hv,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_trans _ (h.sobolev_interior hD hp hP hl hq hd o hR f hf)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ le_of_eq ?_
  rw [Real.rpow_add_of_nonneg (sq_nonneg _) (by norm_num) hq.le, Real.rpow_one,
    Real.mul_rpow hv.le (sq_nonneg _)]
  ring

end BirkhoffMix.DelmotteGraph
