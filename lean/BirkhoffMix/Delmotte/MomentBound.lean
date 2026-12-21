module
public import BirkhoffMix.Delmotte.TimeComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph

open MeasureTheory Set
variable {V : Type*} {G : DelmotteGraph V}

/-- A time slab on which the p-th power stays large. Positive powers
use future values, negative powers use past values. -/
theorem ContinuousLocalSolution.power_slab {o x : V} {R a e b t ℓ p : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R a e u)
    (hx : x ∈ G.ball o R) (hm : 0 < G.mass x)
    (hpos : ∀ z ∈ Icc a e, 0 < u z x) (hab : a ≤ b)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 16) (ht : b + ℓ ≤ t) (hte : t ≤ e)
    (hf : 0 < p → t + ℓ ≤ e) :
    ∃ s d : ℝ, b ≤ s ∧ s ≤ d ∧ d ≤ e ∧ d-s = ℓ ∧
      ∀ z ∈ Icc s d, u t x ^ p / Real.exp (16*|p|) ≤ u z x ^ p := by
  have ht' : t ∈ Icc a e := ⟨by linarith, hte⟩
  have aux (z : ℝ) (hz : z ∈ Icc a e)
      (h : p * (Real.log (u t x) - Real.log (u z x)) ≤ 16*|p|) :
      u t x ^ p / Real.exp (16*|p|) ≤ u z x ^ p := by
    have hp := hpos t ht'
    have hz' := hpos z hz
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.log_le_log_iff
      (Real.rpow_pos_of_pos hp p) (mul_pos (Real.rpow_pos_of_pos hz' p) (Real.exp_pos _)),
      Real.log_mul (Real.rpow_pos_of_pos hz' p).ne' (Real.exp_pos _).ne',
      Real.log_rpow hp, Real.log_rpow hz', Real.log_exp]
    linarith
  rcases le_or_gt p 0 with hp | hp
  · refine ⟨t-ℓ, t, by linarith, by linarith, hte, by ring, ?_⟩
    intro z hz
    have hz' : z ∈ Icc a e := ⟨by linarith [hz.1], hz.2.trans hte⟩
    have hh := hu.log_time hx hm hz' ht' hz.2 (hpos z hz') (hpos t ht')
    apply aux z hz'
    rw [abs_of_nonpos hp]
    have hb : -16 ≤ Real.log (u t x) - Real.log (u z x) := by linarith [hz.1]
    linarith only [mul_le_mul_of_nonpos_left hb hp]
  · refine ⟨t, t+ℓ, by linarith, by linarith, hf hp, by ring, ?_⟩
    intro z hz
    have hz' : z ∈ Icc a e := ⟨ht'.1.trans hz.1, hz.2.trans (hf hp)⟩
    have hh := hu.log_time hx hm ht' hz' hz.1 (hpos t ht') (hpos z hz')
    apply aux z hz'
    rw [abs_of_pos hp, mul_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [hz.2]) hp.le

/-- Terminal-step estimate including the case of zero iterations. -/
theorem ContinuousLocalSolution.terminal_moment {o x : V} {R r a e b t ℓ p k : ℝ}
    {u : ℝ → V → ℝ} (hu : G.ContinuousLocalSolution o R a e u)
    (hr : r ≤ R) (hx : x ∈ G.ball o r) (hm : 0 < G.mass x)
    (hpos : ∀ z ∈ Icc a e, ∀ y ∈ G.ball o (R+1), 0 < u z y) (hab : a ≤ b)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 16) (ht : b + ℓ ≤ t) (hte : t ≤ e)
    (hf : 0 < p → t + ℓ ≤ e) (hk : 0 < k) :
    ℓ * (G.mass x * ((u t x ^ p / Real.exp (16*|p|))^2)^k) ≤
      G.cylinderMoment o r b e (p*k) u := by
  have hb : b ≤ e := by linarith
  have hx' := G.ball_mono hr hx
  have hpos' (y : V) (hy : y ∈ G.ball o r) (z : ℝ) (hz : z ∈ Icc a e) :=
    hpos z hz y (G.ball_mono (show r ≤ R+1 by linarith) hy)
  obtain ⟨s,d,hbs,hsd,hde,heq,hw⟩ := hu.power_slab hx' hm (hpos' x hx) hab hl hl' ht hte hf
  let F (z : ℝ) := ∑ y ∈ G.ball o r, G.mass y * (u z y ^ (p*k))^2
  have hc : ContinuousOn F (Icc a e) := continuousOn_finsetSum _ fun y hy ↦
    continuousOn_const.mul (((hu.cont (G.ball_mono hr hy)).rpow_const
      (fun z hz ↦ Or.inl (hpos' y hy z hz).ne')).pow 2)
  have hn (z : ℝ) : 0 ≤ F z :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  have hint : (∫ z in s..d, F z) ≤ G.cylinderMoment o r b e (p*k) u :=
    intervalIntegral.integral_mono_interval hbs hsd hde
      (Filter.Eventually.of_forall (fun z ↦ hn z))
      ((hc.mono (Icc_subset_Icc hab le_rfl)).intervalIntegrable_of_Icc hb)
  apply le_trans _ hint
  let X := u t x ^ p / Real.exp (16*|p|)
  rw [show ℓ * (G.mass x * (X^2)^k) = ∫ _z in s..d, G.mass x * (X^2)^k by
    rw [intervalIntegral.integral_const, smul_eq_mul, heq]]
  apply intervalIntegral.integral_mono_on hsd intervalIntegrable_const
    ((hc.mono (Icc_subset_Icc (hab.trans hbs) hde)).intervalIntegrable_of_Icc hsd)
  intro z hz
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun y ↦ G.mass y * (u z y ^ (p*k))^2)
    (fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _)) hx)
  have hpz := hpos' x hx z (Icc_subset_Icc (hab.trans hbs) hde hz)
  have hpt := hpos' x hx t ⟨by linarith,hte⟩
  have hX : 0 ≤ X := div_nonneg (Real.rpow_nonneg hpt.le _) (Real.exp_pos _).le
  rw [Real.rpow_mul hpz.le, Real.rpow_pow_comm (Real.rpow_nonneg hpz.le p)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _)
    (pow_le_pow_left₀ hX (hw z hz) 2) hk.le) hm.le

/-- A geometric loss per level is absorbed by the growing exponent. -/
theorem absorb_levels {B M q : ℝ} (hb : 0 ≤ B) (hm : 1 ≤ M)
    (hq : 0 < q) (h : B ≤ M^q) (n : ℕ) :
    M * B^n ≤ M^((1+q)^n) := by
  have hm' : 0 < M := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : q ≤ (1+q)^n * q :=
      le_mul_of_one_le_left hq.le (one_le_pow₀ (by linarith))
    rw [pow_succ B, ← mul_assoc, pow_succ (1+q), mul_add, mul_one, Real.rpow_add hm']
    exact mul_le_mul ih (h.trans (Real.rpow_le_rpow_of_exponent_le hm ht))
      hb (by positivity)

/-- A uniform multiplicative mean-value estimate on the radius 2r,
duration 4r² cylinder. The factor for the time shift is explicit. -/
def MeanValue (G : DelmotteGraph V) (C : ℝ) : Prop :=
  ∀ {o : V} {r a e p : ℝ} {u : ℝ → V → ℝ},
    0 < r → e-a = 4*r^2 → G.ContinuousLocalSolution o (2*r) a e u →
    (∀ z ∈ Icc a e, ∀ y ∈ G.ball o (2*r+1), 0 < u z y) →
    (p ≤ 0 ∨ 1 ≤ p) → ∀ {x : V} {t : ℝ}, x ∈ G.ball o r →
    a + r^2 ≤ t → t ≤ e → (0 < p → t + r^2 ≤ e) →
    r^2 * G.volume o r * (u t x ^ p)^2 ≤
      C * Real.exp (16*|p|)^2 * G.cylinderMoment o (2*r) a e p u

private theorem terminal_algebra {r V₀ m Z H T M I I₀ q D : ℝ} {n : ℕ}
    (hr : 0 < r) (hv : 0 < V₀) (hm : 0 < m) (hz : 0 ≤ Z)
    (hh : 0 < H) (ht : 1 ≤ T) (hM : 1 ≤ M) (hq : 0 < q) (hD : 0 < D)
    (hc : D^4 ≤ H*M) (hg : 4*D ≤ M^q)
    (hvol : V₀ ≤ D^(n+4)*m) (hi : 0 ≤ I) (hi₀ : 0 ≤ I₀)
    (hterm : r^2 / 4^n * (m * Z^((1+q)^n)) ≤ I)
    (hiter : H*T^n * (18/r^2 * I / V₀) ≤
      (H * (18/r^2 * I₀ / V₀))^((1+q)^n)) :
    r^2 * V₀ * Z ≤ (18 * H * M) * I₀ := by
  let k := (1+q)^n
  have hk : 0 < k := by unfold k; positivity
  have hmp : 0 < M := by linarith
  have ht' : 1 ≤ T^n := one_le_pow₀ ht
  have h₁ : V₀ * 4^n ≤ m * (H * M^k) := by
    calc
      _ ≤ D^(n+4)*m * 4^n := mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = m * (D^4 * (4*D)^n) := by rw [pow_add, mul_pow]; ring
      _ ≤ m * (H*M * (4*D)^n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) hm.le
      _ ≤ _ := by
        rw [mul_assoc H]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (absorb_levels (by positivity) hM hq hg n) hh.le) hm.le
  have h₂ : r^2 * (m * Z^k) ≤ I * 4^n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hterm
    exact hterm
  have h₃ : Z^k ≤ M^k * (H*T^n * (18/r^2 * I / V₀)) := by
    have hn : 1 ≤ 18 * T^n := by linarith
    have h₄ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r^2 * Z^k by positivity)
    have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ H * M^k by positivity)
    have h₆ := mul_le_mul_of_nonneg_right hn (show 0 ≤ H*M^k*I*4^n by positivity)
    field_simp
    apply (mul_le_mul_iff_right₀ (show 0 < (4:ℝ)^n by positivity)).mp
    linarith only [h₄, h₅, h₆]
  have h₇ := h₃.trans (mul_le_mul_of_nonneg_left hiter (Real.rpow_nonneg hmp.le k))
  change Z^k ≤ M^k * (H * (18/r^2 * I₀ / V₀))^k at h₇
  rw [← Real.mul_rpow hmp.le (by positivity),
    Real.rpow_le_rpow_iff hz (by positivity) hk] at h₇
  field_simp at h₇
  linarith

theorem meanValue_of_weights {D P q H T M : ℝ} (h : G.Doubling D) (hD : 0 < D)
    (hp : G.Poincare P) (hP : 0 ≤ P) (hl : ∀ x, 0 < G.weight x x)
    (hq : 0 < q) (hd : D ^ q ≤ 2)
    (hh : 0 < H) (ht : 1 ≤ T) (hM : 1 ≤ M)
    (hc : D^4 ≤ H*M) (hg : 4*D ≤ M^q)
    (hc' : H*T*((4*D)^q * (18*(4+128*P*D^6))) ≤ H^(1+q))
    (ht' : T*4^(1+q) ≤ T^(1+q)) : G.MeanValue (18*H*M) := by
  intro o r a e p u hr he hu hpos hexp x t hx ht₁ ht₂ ht₃
  obtain ⟨n, hn, hn', _⟩ := moser_stop hr
  have ha : a + r^2 ≤ e := ht₁.trans ht₂
  have hv := G.volume_pos hr.le (hl o)
  have hm := G.mass_pos (hl x)
  have hvol := h.atom_bound hD.le (k := n+4) (by
    have hn₁ := (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp hn
    rw [pow_add]; linarith) hx
  let b := moserStart a (r^2) n
  let R := moserRadius r r n
  let k := (1+q)^n
  have hk : 0 < k := by unfold k; positivity
  have hℓ : 0 < r^2 / 4^n := by positivity
  have hℓ' : r^2 / 4^n ≤ 16 := by
    rw [show (4:ℝ)^n = (2^n : ℝ)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num,
      ← div_pow]
    exact (pow_le_pow_left₀ (by positivity) hn 2).trans (by norm_num)
  have hℓ₀ := div_le_self (sq_nonneg r) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n))
  have h₀ : a ≤ b := by unfold b moserStart; linarith
  have h₁ : b + r^2 / 4^n ≤ t := by unfold b moserStart; linarith
  have h₂ : r ≤ R := le_add_of_nonneg_right (by positivity)
  have h₃ : R ≤ 2*r := by
    unfold R moserRadius
    linarith [div_le_self hr.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))]
  have hterm := hu.terminal_moment h₃ (G.ball_mono h₂ hx) hm hpos h₀ hℓ hℓ' h₁ ht₂
    (fun hposp ↦ by linarith [ht₃ hposp]) hk
  have hf : 2/r^2 + 16/r^2 = 18/r^2 := by ring
  have hj : 18/r^2 * (e-a + 32*P*D^6*(r+r)^2) = 18*(4+128*P*D^6) := by
    rw [he]; field_simp; ring
  have hi := G.cylinder_iteration_of_weights h hD hp hP hl hq hd o hr.le hr
    (by positivity : 0 < r^2) ha H T hh ht (by rw [hf, hj]; exact hc') ht'
    u (by rw [← two_mul]; exact hu) (by rw [← two_mul]; exact hpos) p hexp n hn'
  rw [hf, ← two_mul r] at hi
  have hnonneg (ρ s v : ℝ) (hs : s ≤ e) : 0 ≤ G.cylinderMoment o ρ s e v u :=
    intervalIntegral.integral_nonneg hs fun z _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  have hf' := terminal_algebra hr hv hm (sq_nonneg _) hh ht hM hq hD hc hg hvol
    (hnonneg R b (p*k) (by linarith)) (hnonneg (2*r) a p (by linarith)) hterm hi
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hf'
  exact hf'.trans_eq (by ring)

end DelmotteGraph

universe u

/-- Uniform local mean values for powers of positive solutions. -/
theorem uniform_meanValue (D P α : ℝ) (hD : 0 < D) (hP : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
      G.MeanValue C := by
  obtain ⟨q, hq, _, hd⟩ := DelmotteGraph.sobolev_exponent D hD.le
  obtain ⟨H,T,hh,ht,h₁,h₂⟩ := DelmotteGraph.moser_weights hq
    (by positivity : 0 < (4*D)^q * (18*(4+128*P*D^6))) (by norm_num : (1:ℝ) ≤ 4)
  let M := max 1 (max (D^4/H) ((4*D)^(q⁻¹)))
  have hM : 1 ≤ M := le_max_left _ _
  have hc : D^4 ≤ H*M := (div_le_iff₀' hh).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hg : 4*D ≤ M^q :=
    (Real.rpow_inv_rpow (by positivity : 0 ≤ 4*D) hq.ne').symm.le.trans
      (Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans (le_max_right _ _)) hq.le)
  have hm : 0 < M := by linarith
  exact ⟨18*H*M, by positivity, fun V G h ↦
    DelmotteGraph.meanValue_of_weights h.doubling hD h.poincare hP.le
      (fun x ↦ (h.loops x).1) hq hd hh ht hM hc hg h₁ h₂⟩

end BirkhoffMix
