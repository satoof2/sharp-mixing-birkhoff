module
public import BirkhoffMix.Delmotte.PowerStep
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

/-- Reserve a full outer layer for the neighbors of the support. -/
def cylinderCutoff (o : V) (r R : ℝ) (x : V) : ℝ :=
  min 1 (max 0 ((R - 1 - G.distance o x) / (R - 1 - r)))

theorem cylinderCutoff_one {o x : V} {r R : ℝ} (hg : r + 1 < R)
    (hx : x ∈ G.ball o r) : G.cylinderCutoff o r R x = 1 := by
  apply min_eq_left
  exact le_max_of_le_right ((le_div_iff₀ (by linarith : 0 < R-1-r)).mpr
    (by linarith [G.mem_ball.mp hx]))

theorem cylinderCutoff_support (o : V) {r R : ℝ} (hg : r + 1 < R)
    (x : V) (hx : G.cylinderCutoff o r R x ≠ 0) :
    x ∈ G.ball o R ∧ G.neighbors x ⊆ G.ball o R := by
  have h : x ∈ G.ball o (R-1) := by
    apply G.mem_ball.mpr
    by_contra! he
    have hn : (R - 1 - G.distance o x) / (R - 1 - r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact hx (by simp [cylinderCutoff, max_eq_left hn])
  refine ⟨G.ball_mono (by linarith : R-1 ≤ R) h, fun y hy ↦ ?_⟩
  simpa using G.neighbor_mem_ball_add_one h hy

theorem cylinderCutoff_sq (o : V) (r R : ℝ) (x : V) :
    G.cylinderCutoff o r R x ^ 2 ≤ 1 := by
  have h : 0 ≤ G.cylinderCutoff o r R x := le_min zero_le_one (le_max_left _ _)
  exact (pow_le_pow_left₀ h (show G.cylinderCutoff o r R x ≤ 1 from min_le_left _ _) 2).trans
    (by norm_num)

theorem cylinderCutoff_lip (o : V) {r R : ℝ} (hg : r + 1 < R)
    {x y : V} (hw : 0 < G.weight x y) :
    |G.cylinderCutoff o r R y - G.cylinderCutoff o r R x| ≤ (R-1-r)⁻¹ := by
  have hp : 0 < R-1-r := by linarith
  have step (a b : V) (hab : 0 < G.weight a b) :
      G.cylinderCutoff o r R a ≤ G.cylinderCutoff o r R b + (R-1-r)⁻¹ := by
    have ht : G.distance o b ≤ G.distance o a + G.distance a b :=
      G.connected_graph.dist_triangle
    have hd : (G.distance o b : ℝ) ≤ G.distance o a + (1 : ℝ) := by
      exact_mod_cast ht.trans (Nat.add_le_add_left (G.distance_le_one (G.mem_neighbors.mpr hab)) _)
    unfold cylinderCutoff
    by_cases hh : 1 ≤ max 0 ((R - 1 - (G.distance o b : ℝ)) / (R - 1 - r))
    · rw [min_eq_left hh]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
    rw [min_eq_right (le_of_not_ge hh)]
    apply (min_le_right _ _).trans
    apply max_le
    · exact add_nonneg (le_max_left _ _) (by positivity)
    apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
    field_simp
    linarith
  exact abs_le.mpr ⟨by linarith [step x y hw],
    by linarith [step y x (by rwa [G.weight_symm])]⟩

/-- Unnormalized moment. Iteration acts on p by multiplying by 1+q. -/
def cylinderMoment (o : V) (r a e p : ℝ) (u : ℝ → V → ℝ) : ℝ :=
  ∫ t in a..e, ∑ x ∈ G.ball o r, G.mass x * (u t x ^ p)^2

theorem cylinder_step {D P q R r a b e p : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) {o : V} (hR : 0 < R) (hg : r + 1 < R)
    (hab : a < b) (hbe : b ≤ e)
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R a e u)
    (hpos : ∀ t ∈ Set.Icc a e, ∀ x ∈ G.ball o (R+1), 0 < u t x)
    (hexp : p ≤ 0 ∨ 1 ≤ p) :
    let A := ((b-a)⁻¹ + ((R-1-r)⁻¹)^2) * G.cylinderMoment o R a e p u
    G.cylinderMoment o r b e (p*(1+q)) u ≤
      (4*D*A / G.volume o R)^q * ((e-b) + 32*P*D^6*R^2) * A := by
  let φ := G.cylinderCutoff o r R
  have hs := Set.Icc_subset_Icc hab.le (le_refl e)
  have hb := G.ball_mono (x := o) (by linarith : r ≤ R)
  have hm := power_moser h hD hp hP hl hq hd hR hab hbe hu hpos hexp φ
    (G.cylinderCutoff_support o hg) (fun x _ ↦ G.cylinderCutoff_sq o r R x)
    (fun _ _ _ _ hw ↦ G.cylinderCutoff_lip o hg hw)
  intro A
  apply le_trans _ hm
  have hc (x : V) (hx : x ∈ G.ball o R) :
      ContinuousOn (fun t ↦ u t x) (Set.Icc b e) :=
    fun t ht ↦ ((hu.2 t (hs ht) x hx).mono hs).continuousWithinAt
  have hu' (x : V) (hx : x ∈ G.ball o R) (t : ℝ) (ht : t ∈ Set.Icc b e) :
      0 < u t x := hpos t (hs ht) x (G.ball_mono (by linarith : R ≤ R+1) hx)
  unfold cylinderMoment
  apply intervalIntegral.integral_mono_on hbe
  · apply ContinuousOn.intervalIntegrable_of_Icc hbe
    exact continuousOn_finsetSum _ fun x hx ↦ continuousOn_const.mul
      (((hc x (hb hx)).rpow_const (fun t ht ↦ Or.inl (hu' x (hb hx) t ht).ne')).pow 2)
  · apply ContinuousOn.intervalIntegrable_of_Icc hbe
    exact continuousOn_finsetSum _ fun x hx ↦ continuousOn_const.mul
      (((continuousOn_const.mul ((hc x hx).rpow_const
        (fun t ht ↦ Or.inl (hu' x hx t ht).ne'))).pow 2).rpow_const
          (fun _ _ ↦ Or.inr (by positivity)))
  · intro t ht
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hb
      (fun x _ _ ↦ mul_nonneg (G.mass_nonneg x) (Real.rpow_nonneg (sq_nonneg _) _)))
    refine Finset.sum_le_sum fun x hx ↦ le_of_eq ?_
    have hv := hu' x (hb hx) t ht
    rw [show φ x = 1 from G.cylinderCutoff_one hg hx, one_mul,
      Real.rpow_mul hv.le, ← Real.rpow_natCast_mul (Real.rpow_nonneg hv.le p),
      mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul_natCast (Real.rpow_nonneg hv.le p)]

def moserRadius (r δ : ℝ) (i : ℕ) : ℝ := r + δ / 2^i

def moserStart (a τ : ℝ) (i : ℕ) : ℝ := a + τ - τ / 4^i

/-- Stop before the first gap smaller than two layers. The remaining
distance to the target radius is bounded by four, even for small balls. -/
theorem moser_stop {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, δ / 2^n ≤ 4 ∧ (∀ i < n, 4 < δ / 2^i) ∧
      (n = 0 ∨ 2 < δ / 2^n) := by
  have hex : ∃ n : ℕ, δ / 2^n ≤ 4 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt δ (by norm_num : (1:ℝ) < 2)
    exact ⟨n, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  let n := Nat.find hex
  have hm (i : ℕ) (hi : i < n) : 4 < δ / 2^i := lt_of_not_ge (Nat.find_min hex hi)
  refine ⟨n, Nat.find_spec hex, hm, ?_⟩
  cases he : n with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    have hu := hm k (by omega)
    rw [pow_succ, ← div_div]
    linarith

theorem moser_gaps (r a : ℝ) {δ τ : ℝ} (hτ : 0 < τ) (i : ℕ)
    (hi : 4 < δ / 2^i) :
    moserRadius r δ (i+1) + 1 < moserRadius r δ i ∧
    moserStart a τ i < moserStart a τ (i+1) ∧
    (moserStart a τ (i+1) - moserStart a τ i)⁻¹ +
      ((moserRadius r δ i - 1 - moserRadius r δ (i+1))⁻¹)^2 ≤
      (2/τ + 16/δ^2) * 4^i := by
  have hδ : 0 < δ := lt_trans (by positivity : (0:ℝ) < 4*2^i)
    ((lt_div_iff₀ (by positivity)).mp hi)
  have h1 : moserRadius r δ i - 1 - moserRadius r δ (i+1) = δ / 2^i / 2 - 1 := by
    unfold moserRadius
    rw [pow_succ]; ring
  have h2 : moserStart a τ (i+1) - moserStart a τ i = 3*τ / (4*4^i) := by
    unfold moserStart
    rw [pow_succ]; ring
  have h3 : 0 < 3*τ / (4*4^i) := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  rw [h1, h2, add_mul]
  apply add_le_add
  · rw [inv_div]; field_simp; linarith
  · have hh := one_div_le_one_div_of_le (by positivity : 0 < δ / 2^i / 4)
      (by linarith : δ / 2^i / 4 ≤ δ / 2^i / 2 - 1)
    rw [one_div, one_div] at hh
    refine (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hh 2).trans_eq ?_
    rw [show (4:ℝ)^i = (2^i : ℝ)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    field_simp
    ring

/-- All pre-terminal steps use the same time endpoint and the same
solution. Only the exponent, radius and lower time endpoint change. -/
theorem dyadic_cylinder_step {D P q r δ τ a e p : ℝ} (h : G.Doubling D) (hD : 0 ≤ D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) {o : V} (hr : 0 ≤ r)
    (hτ : 0 < τ) (he : a + τ ≤ e)
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o (r+δ) a e u)
    (hpos : ∀ t ∈ Set.Icc a e, ∀ x ∈ G.ball o (r+δ+1), 0 < u t x)
    (hexp : p ≤ 0 ∨ 1 ≤ p) (i : ℕ) (hi : 4 < δ / 2^i) :
    let R := moserRadius r δ i
    let b := moserStart a τ (i+1)
    let A := ((b - moserStart a τ i)⁻¹ + ((R-1-moserRadius r δ (i+1))⁻¹)^2) *
      G.cylinderMoment o R (moserStart a τ i) e (p*(1+q)^i) u
    G.cylinderMoment o (moserRadius r δ (i+1)) b e (p*(1+q)^(i+1)) u ≤
      (4*D*A / G.volume o R)^q * ((e-b) + 32*P*D^6*R^2) * A := by
  have hδ : 0 < δ := by
    have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^i)).mp hi
    exact lt_trans (by positivity) hh
  have hs : a ≤ moserStart a τ i := by
    unfold moserStart
    linarith [div_le_self hτ.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := i))]
  have ht : moserStart a τ (i+1) ≤ e := by
    unfold moserStart
    exact (sub_le_self _ (by positivity)).trans he
  have hsub : moserRadius r δ i ≤ r+δ :=
    add_le_add le_rfl (div_le_self hδ.le (one_le_pow₀ (by norm_num)))
  have hs' := Set.Icc_subset_Icc hs (le_refl e)
  have hb := G.ball_mono (x := o) (add_le_add hsub (le_refl (1:ℝ)))
  have hv : G.ContinuousLocalSolution o (moserRadius r δ i) (moserStart a τ i) e u :=
    ⟨fun t h₁ x h₂ ↦ hu.1 t (hs' h₁) x (hb h₂),
      fun t h₁ x h₂ ↦ (hu.2 t (hs' h₁) x (G.ball_mono hsub h₂)).mono hs'⟩
  have hpow : p*(1+q)^i ≤ 0 ∨ 1 ≤ p*(1+q)^i := by
    rcases hexp with hh | hh
    · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg hh (by positivity))
    · exact Or.inr (one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ (by linarith)))
  obtain ⟨hg, hab, _⟩ := moser_gaps r a hτ i hi
  intro R b A
  rw [pow_succ, ← mul_assoc]
  exact G.cylinder_step h hD hp hP hl hq hd (by unfold moserRadius; positivity)
    hg hab ht hv (fun t h₁ x h₂ ↦ hpos t (hs' h₁) x (hb h₂)) hpow

/-- Finite iteration with geometric losses, without a product depending
on the stopping index. H and T absorb the constant and geometric factors. -/
theorem finite_moser_iteration {κ C B H T : ℝ} (hκ : 0 < κ)
    (hB : 0 ≤ B) (hH : 0 < H) (hT : 1 ≤ T)
    (hc : H*T*C ≤ H^κ) (ht : T * B^κ ≤ T^κ)
    (Y : ℕ → ℝ) (hy : ∀ i, 0 ≤ Y i) (n : ℕ)
    (hs : ∀ i < n, Y (i+1) ≤ C * (B^i * Y i)^κ) :
    H * T^n * Y n ≤ (H * Y 0) ^ (κ^n) := by
  have ht' : 0 < T := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := ih fun i hi ↦ hs i (by omega)
    have hm := Real.rpow_le_rpow (mul_nonneg (by positivity) (hy n)) hb hκ.le
    rw [← Real.rpow_mul (mul_nonneg hH.le (hy 0)), ← pow_succ] at hm
    apply le_trans _ hm
    apply le_trans (mul_le_mul_of_nonneg_left (hs n (Nat.lt_succ_self n)) (by positivity))
    rw [Real.mul_rpow (pow_nonneg hB n) (hy n),
      Real.mul_rpow (by positivity : 0 ≤ H*T^n) (hy n),
      Real.mul_rpow hH.le (pow_nonneg ht'.le n),
      ← Real.rpow_natCast_mul hB, mul_comm (n : ℝ), Real.rpow_mul_natCast hB,
      ← Real.rpow_natCast_mul ht'.le, mul_comm (n : ℝ), Real.rpow_mul_natCast ht'.le]
    have hu := pow_le_pow_left₀ (mul_nonneg ht'.le (Real.rpow_nonneg hB κ)) ht n
    rw [mul_pow] at hu
    have hv := mul_le_mul hc hu (by positivity) (by positivity)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg (hy n) κ)]

/-- Explicit weights for the finite iteration, independent of its length. -/
theorem moser_weights {q C B : ℝ} (hq : 0 < q) (hC : 0 < C) (hB : 1 ≤ B) :
    ∃ H T : ℝ, 0 < H ∧ 1 ≤ T ∧ H*T*C ≤ H^(1+q) ∧ T*B^(1+q) ≤ T^(1+q) := by
  let T := (B^(1+q))^(q⁻¹)
  have ht : 1 ≤ T := Real.one_le_rpow (Real.one_le_rpow hB (by positivity)) (by positivity)
  have ht' : 0 < T := by linarith
  let H := (T*C)^(q⁻¹)
  have hh : 0 < H := by unfold H; positivity
  refine ⟨H, T, hh, ht, ?_, ?_⟩
  · rw [Real.rpow_add hh, Real.rpow_one,
      show H^q = T*C from Real.rpow_inv_rpow (by positivity) hq.ne', mul_assoc]
  · rw [Real.rpow_add ht', Real.rpow_one,
      show T^q = B^(1+q) from Real.rpow_inv_rpow (by positivity) hq.ne']

/-- Normalize the moment by the inner volume and a fixed inverse time
scale F. This isolates the dimensionless factor F * J. -/
theorem normalize_moser_step {q D F J V₀ V₁ I I' K j : ℝ} {i : ℕ}
    (hq : 0 < q) (hD : 0 ≤ D) (hf : 0 < F) (hv : 0 < V₀) (hv' : V₀ ≤ V₁)
    (hi : 0 ≤ I) (hk : 0 ≤ K) (hk' : K ≤ F * 4^i) (hj : 0 ≤ j) (hj' : j ≤ J)
    (hs : I' ≤ (4*D*(K*I)/V₁)^q * j * (K*I)) :
    F * I' / V₀ ≤ (4*D)^q * (F*J) * (4^i * (F*I/V₀))^(1+q) := by
  let X := 4^i * (F*I/V₀)
  have hx : 0 ≤ X := by unfold X; positivity
  have ha : K*I ≤ V₀ * X := by
    unfold X
    refine (mul_le_mul_of_nonneg_right hk' hi).trans_eq ?_
    field_simp
  have hb : 4*D*(K*I)/V₁ ≤ 4*D * X := by
    apply (div_le_iff₀ (hv.trans_le hv')).mpr
    have he := ha.trans (mul_le_mul_of_nonneg_right hv' hx)
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*D)]
  have hc := Real.rpow_le_rpow (div_nonneg (by positivity) (hv.trans_le hv').le) hb hq.le
  have hh := hs.trans (mul_le_mul (mul_le_mul hc hj' hj (by positivity)) ha
    (by positivity) (mul_nonneg (by positivity) (hj.trans hj')))
  change _ ≤ _ * X^(1+q)
  rw [Real.rpow_add_of_nonneg hx (by norm_num) hq.le, Real.rpow_one, div_le_iff₀ hv]
  rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 4*D) hx] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hf.le]

/-- Fixed weights let cylinders and graphs share the same iteration bound. -/
theorem cylinder_iteration_of_weights {D P q r δ τ a e : ℝ} (h : G.Doubling D) (hD : 0 < D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) (o : V) (hr : 0 ≤ r)
    (hδ : 0 < δ) (hτ : 0 < τ) (he : a + τ ≤ e) :
    let F := 2/τ + 16/δ^2
    let J := (e-a) + 32*P*D^6*(r+δ)^2
    let C := (4*D)^q * (F*J)
    ∀ H T : ℝ, 0 < H → 1 ≤ T → H*T*C ≤ H^(1+q) → T*4^(1+q) ≤ T^(1+q) →
    ∀ (u : ℝ → V → ℝ), G.ContinuousLocalSolution o (r+δ) a e u →
    (∀ t ∈ Set.Icc a e, ∀ x ∈ G.ball o (r+δ+1), 0 < u t x) →
    ∀ p : ℝ, (p ≤ 0 ∨ 1 ≤ p) → ∀ n : ℕ, (∀ i < n, 4 < δ / 2^i) →
      H * T^n * (F * G.cylinderMoment o (moserRadius r δ n) (moserStart a τ n) e
        (p*(1+q)^n) u / G.volume o r) ≤
      (H * (F * G.cylinderMoment o (r+δ) a e p u / G.volume o r)) ^ ((1+q)^n) := by
  intro F J C
  have hf : 0 < F := by unfold F; positivity
  intro H T hH hT h₁ h₂ u hu hpos p hexp n hn
  let Y (i : ℕ) := F * G.cylinderMoment o (moserRadius r δ i) (moserStart a τ i) e
    (p*(1+q)^i) u / G.volume o r
  have ht (i : ℕ) : moserStart a τ i ≤ e :=
    (sub_le_self _ (by positivity : 0 ≤ τ / 4^i)).trans he
  have ha (i : ℕ) : a ≤ moserStart a τ i := by
    unfold moserStart
    linarith [div_le_self hτ.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := i))]
  have hrad (i : ℕ) : moserRadius r δ i ≤ r+δ :=
    add_le_add le_rfl (div_le_self hδ.le (one_le_pow₀ (by norm_num)))
  have hv := G.volume_pos hr (hl o)
  have hm (i : ℕ) : 0 ≤ G.cylinderMoment o (moserRadius r δ i) (moserStart a τ i) e
      (p*(1+q)^i) u := intervalIntegral.integral_nonneg (ht i) fun t _ ↦
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (G.mass_nonneg x) (sq_nonneg _)
  have hy (i : ℕ) : 0 ≤ Y i := div_nonneg (mul_nonneg hf.le (hm i)) hv.le
  have hzero : Y 0 = F * G.cylinderMoment o (r+δ) a e p u / G.volume o r := by
    simp [Y, moserRadius, moserStart]
  rw [← hzero]
  refine finite_moser_iteration (by positivity) (by norm_num) hH hT h₁ h₂ Y hy n ?_
  intro i hi
  have hg := moser_gaps r a hτ i (hn i hi)
  have hs := G.dyadic_cylinder_step h hD.le hp hP hl hq hd hr hτ he hu hpos hexp i (hn i hi)
  have hr' : r ≤ moserRadius r δ i := le_add_of_nonneg_right (by positivity)
  have hk := sub_pos.mpr hg.2.1
  have hj' := sub_nonneg.mpr (ht (i+1))
  exact normalize_moser_step hq hD.le hf hv (G.volume_mono hr') (hm i)
    (by positivity) hg.2.2 (by positivity)
    (add_le_add (sub_le_sub_left (ha (i+1)) e)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.trans hr') (hrad i) 2)
        (by positivity))) hs

/-- Finite forward iteration up to any admissible stopping index.
The constants are chosen independently of the solution and the index. -/
theorem cylinder_iteration {D P q r δ τ a e : ℝ} (h : G.Doubling D) (hD : 0 < D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2) (o : V) (hr : 0 ≤ r)
    (hδ : 0 < δ) (hτ : 0 < τ) (he : a + τ ≤ e) :
    let F := 2/τ + 16/δ^2
    let J := (e-a) + 32*P*D^6*(r+δ)^2
    let C := (4*D)^q * (F*J)
    ∃ H T : ℝ, 0 < H ∧ 1 ≤ T ∧ H*T*C ≤ H^(1+q) ∧ T*4^(1+q) ≤ T^(1+q) ∧
    ∀ (u : ℝ → V → ℝ), G.ContinuousLocalSolution o (r+δ) a e u →
    (∀ t ∈ Set.Icc a e, ∀ x ∈ G.ball o (r+δ+1), 0 < u t x) →
    ∀ p : ℝ, (p ≤ 0 ∨ 1 ≤ p) → ∀ n : ℕ, (∀ i < n, 4 < δ / 2^i) →
      H * T^n * (F * G.cylinderMoment o (moserRadius r δ n) (moserStart a τ n) e
        (p*(1+q)^n) u / G.volume o r) ≤
      (H * (F * G.cylinderMoment o (r+δ) a e p u / G.volume o r)) ^ ((1+q)^n) := by
  intro F J C
  have hf : 0 < F := by unfold F; positivity
  have hj : 0 < J := by
    have : 0 < e-a := by linarith
    unfold J
    positivity
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨H,T,hH,hT,h₁,h₂⟩ := moser_weights hq hc (by norm_num : (1:ℝ) ≤ 4)
  exact ⟨H,T,hH,hT,h₁,h₂, G.cylinder_iteration_of_weights h hD hp hP hl hq hd o hr hδ hτ he
    H T hH hT h₁ h₂⟩

end BirkhoffMix.DelmotteGraph
