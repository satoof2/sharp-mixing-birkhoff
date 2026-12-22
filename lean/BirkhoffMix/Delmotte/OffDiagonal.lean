module
public import BirkhoffMix.Delmotte.ContinuousBounds
public import BirkhoffMix.Delmotte.ContinuousHarnack
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
noncomputable section
namespace BirkhoffMix

open DelmotteGraph

/-- Logarithm of Delmotte's E(T,d). The logarithm in the first term is
the inverse hyperbolic sine of d/T, written out to exhibit the scale. -/
def daviesRate (T d : ℝ) : ℝ :=
  d * Real.log (d/T + Real.sqrt (1+(d/T)^2)) - T * (Real.sqrt (1+(d/T)^2) - 1)

private theorem cosh_lower (s : ℝ) : 1 + s^2 / 2 ≤ Real.cosh s := by
  have hs := (Real.hasSum_cosh s).summable.sum_le_tsum (Finset.range 2)
    (fun i _ ↦ by rw [mul_comm (2:ℕ), pow_mul]; positivity)
  rw [(Real.hasSum_cosh s).tsum_eq] at hs
  simpa [Finset.sum_range_succ, Nat.factorial] using hs

private theorem cosh_mono {s a : ℝ} (ha : 0 ≤ a) (hs : s^2 ≤ a^2) :
    Real.cosh s ≤ Real.cosh a := by
  have hup : s ≤ a := by nlinarith
  have hlo : -a ≤ s := by nlinarith
  have h₁ := Real.exp_le_exp.mpr hup
  have h₂ : Real.exp (-a-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hh := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  rw [sub_mul, mul_sub, mul_sub, ← Real.exp_add, ← Real.exp_add,
    show a+(-a-s) = -s by ring, show s+(-a-s) = -a by ring] at hh
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith

/-- The exact hyperbolic cost is admissible at all slopes. -/
theorem DelmotteGraph.hyperbolic_rate {s : ℝ} (hs : 0 ≤ s) :
    TiltRate (2*s) (2*(Real.cosh s - 1)) := by
  refine ⟨by nlinarith [cosh_lower s], ?_⟩
  intro b hb
  have hh := cosh_mono (by positivity : 0 ≤ 2*s) hb
  rw [Real.cosh_two_mul] at hh
  linarith only [hh, Real.cosh_sq s]

private theorem rate_optimizer {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) :
    ∃ s : ℝ, 0 ≤ s ∧ T * Real.sinh s = d ∧
      daviesRate T d = d*s - T*(Real.cosh s - 1) := by
  let z := d/T
  let r := Real.sqrt (1+z^2)
  have hz : 0 ≤ z := by unfold z; positivity
  have hr : r^2 = 1+z^2 := Real.sq_sqrt (by positivity)
  have hr' : 1 ≤ r := by nlinarith [show 0 ≤ r by unfold r; positivity]
  have hp : 0 < z+r := by linarith
  have hi : (z+r)⁻¹ = r-z := inv_eq_of_mul_eq_one_right (by nlinarith)
  refine ⟨Real.log (z+r), Real.log_nonneg (by linarith), ?_, ?_⟩
  · rw [Real.sinh_log hp, hi, show (z+r-(r-z))/2 = z by ring]
    exact mul_div_cancel₀ _ hT.ne'
  · rw [Real.cosh_log hp, hi, show (z+r+(r-z))/2 = r by ring]
    rfl

/-- Variational characterization of the rate, including the maximizing slope. -/
theorem daviesRate_isGreatest {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) :
    IsGreatest (Set.range (fun s : ℝ ↦ d*s - T*(Real.cosh s - 1))) (daviesRate T d) := by
  obtain ⟨s, _, hs, he⟩ := rate_optimizer hT hd
  refine ⟨⟨s, he.symm⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  have hh : Real.cosh s + Real.sinh s * (a-s) ≤ Real.cosh a := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-s)) (Real.exp_pos s).le
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s-a)) (Real.exp_pos (-s)).le
    rw [← Real.exp_add, show s+(a-s) = a by ring] at h₁
    rw [← Real.exp_add, show -s+(s-a) = -a by ring] at h₂
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq]
    linarith only [h₁, h₂]
  rw [he, ← hs]
  linarith only [mul_le_mul_of_nonneg_left hh hT.le]

theorem daviesRate_gaussian {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) (hle : d ≤ 2*T) :
    d^2 / (4*T) ≤ daviesRate T d := by
  let s := d/(2*T)
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ 1 := (div_le_one (by positivity)).mpr hle
  have hc : Real.cosh s ≤ 1 + s^2 := by
    refine (Real.cosh_le_exp_half_sq s).trans
      ((Real.exp_bound_div_one_sub_of_interval (by positivity) (by nlinarith)).trans ?_)
    rw [div_le_iff₀ (by nlinarith : 0 < 1 - s^2 / 2)]
    nlinarith [mul_nonneg (sq_nonneg s) (by nlinarith : 0 ≤ 1-s^2)]
  apply le_trans _ ((daviesRate_isGreatest hT hd).2 (Set.mem_range_self s))
  have he : d^2/(4*T) = d*s - T*s^2 := by unfold s; field_simp; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hc hT.le]

variable {V : Type*} {G : DelmotteGraph V}

/-- The continuous-time estimate has no finite propagation cutoff. The
two volume factors are kept symmetric as in Proposition 3.4. -/
def ContinuousOffDiagonal (G : DelmotteGraph V) (C : ℝ) : Prop :=
  ∀ (t : ℝ) (x y : V), 0 < t →
    G.poisson t x y ≤ C * G.mass y /
      (Real.sqrt (G.volume x (Real.sqrt t) * G.volume y (Real.sqrt t)) *
        Real.exp (daviesRate (6*t) (G.distance x y)))

/-- The loss of two averaging radii is absorbed by the extra time 2t
in the rate, uniformly even when the distance is much larger than t. -/
private theorem absorb_radii {t d s R : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hR : d - 2*Real.sqrt t ≤ R)
    (he : daviesRate (6*t) d = d*s - (6*t)*(Real.cosh s - 1)) :
    Real.exp (-(2*s*R - 2*(Real.cosh s - 1)*(4*t))) ≤
      Real.exp (1 - daviesRate (6*t) d)^2 := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp, he]
  push_cast
  have hh := sq_nonneg (s*Real.sqrt t - 1)
  rw [sub_sq, mul_pow, Real.sq_sqrt ht.le] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hR hs,
    mul_le_mul_of_nonneg_left (cosh_lower s) ht.le]

theorem InfiniteGraphHyp.continuous_off_diagonal {D P α H : ℝ} (h : InfiniteGraphHyp G D P α)
    (hp : ContinuousPHI G CylinderRatios.kernel H) (hH : 0 < H) :
    ContinuousOffDiagonal G (Real.exp 1 * H^2) := by
  intro t x y ht
  let r := Real.sqrt t
  let d : ℝ := G.distance x y
  let R := max 0 (d-2*r)
  let E := Real.exp (1 - daviesRate (6*t) d)
  have hx := G.volume_pos (Real.sqrt_nonneg t) (h.loops x).1
  have hy := G.volume_pos (Real.sqrt_nonneg t) (h.loops y).1
  have hm := G.mass_nonneg y
  obtain ⟨s, hs, _, he⟩ := rate_optimizer (by positivity : 0 < 6*t) (show 0 ≤ d by
    unfold d; positivity)
  have hsq := h.poisson_squared_rate hp hH ht x y (show 0 ≤ R from le_max_left _ _)
    (by positivity : 0 ≤ 2*s) (hyperbolic_rate hs) (G.diffusion_separation x y r)
  have hb := absorb_radii ht hs (show d - 2*Real.sqrt t ≤ R from le_max_right _ _) he
  have hcmp : (G.poisson t x y * Real.sqrt (G.volume x r * G.volume y r))^2 ≤
      (H^2 * G.mass y * E)^2 := by
    apply (mul_le_mul_iff_left₀ hy).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hx.le hy.le)]
    calc
      _ = G.volume x r * (G.poisson t x y * G.volume y r)^2 := by unfold r; ring
      _ ≤ _ := hsq.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb hy.le) (sq_nonneg _)).trans_eq (by unfold E; ring))
  have hu := le_of_sq_le_sq hcmp (by unfold E; positivity)
  rw [le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (mul_pos hx hy)) (Real.exp_pos _)), ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq
  unfold E d
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add, sub_add_cancel]
  ring

/-- The Gaussian regime follows by restricting d, without imposing any
cutoff on the continuous kernel. -/
theorem ContinuousOffDiagonal.gaussian {C : ℝ} (h : ContinuousOffDiagonal G C) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) {x y : V} (hd : (G.distance x y : ℝ) ≤ t) :
    G.poisson t x y ≤ C * G.mass y /
      Real.sqrt (G.volume x (Real.sqrt t) * G.volume y (Real.sqrt t)) *
        Real.exp (-((G.distance x y : ℝ)^2 / (24*t))) := by
  have hh := daviesRate_gaussian (by positivity : 0 < 6*t)
    (Nat.cast_nonneg (α := ℝ) (G.distance x y)) (by linarith)
  rw [show 4*(6*t) = 24*t by ring] at hh
  refine (h t x y ht).trans ?_
  rw [← div_div, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hh))
    (div_nonneg (mul_nonneg hC (G.mass_nonneg y)) (Real.sqrt_nonneg _))

universe u

theorem uniform_off_diagonal (D P α : ℝ) (hD : 0 < D) (hP : 0 < P) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
      ContinuousOffDiagonal G C := by
  obtain ⟨H, hH, hp⟩ := uniform_continuousPHI.{u} D P α hD hP hα _
    CylinderRatios.kernel_valid
  exact ⟨Real.exp 1 * H^2, by positivity,
    fun V G h ↦ h.continuous_off_diagonal (hp V G h) hH⟩

end BirkhoffMix
