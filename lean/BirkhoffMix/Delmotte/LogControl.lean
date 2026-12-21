module
public import BirkhoffMix.Delmotte.LogBridge
public import BirkhoffMix.Delmotte.MassTests
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace BirkhoffMix

namespace DelmotteGraph
open Set MeasureTheory
variable {V : Type*} {G : DelmotteGraph V}

def logMean (G : DelmotteGraph V) (o : V) (N : ℕ) (u : ℝ → V → ℝ) (t : ℝ) : ℝ :=
  G.cutoffMean o N (fun y ↦ Real.log (u t y))

def logVariance (G : DelmotteGraph V) (o : V) (N : ℕ) (u : ℝ → V → ℝ) (t : ℝ) : ℝ :=
  ∑ y ∈ G.ball o N, G.mass y * G.cutoffSq o N y *
    (Real.log (u t y) - G.logMean o N u t)^2

/-- The drift-corrected logarithmic mean and its energy budget. -/
structure LogControl (G : DelmotteGraph V) (o : V) (N : ℕ) (a e C L : ℝ)
    (u : ℝ → V → ℝ) (Z : ℝ → ℝ) : Prop where
  mono : MonotoneOn Z (Icc a e)
  drift : ∀ t ∈ Icc a e, G.logMean o N u t ≤ Z t ∧ Z t ≤ G.logMean o N u t + L
  rate : ∀ t ∈ Icc a e, ∃ d : ℝ, HasDerivWithinAt Z d (Icc a e) t ∧
    G.logVariance o N u t ≤ C * ((N:ℝ)^2 * G.volume o N) * d

theorem cutoff_mass_bounds {D : ℝ} (h : G.Doubling D) (hD : 0 < D) (o : V)
    {N : ℕ} (hN : 0 < N) :
    let W := G.cutoffMassOn o N (G.ball o N)
    W ≤ G.volume o N ∧ G.volume o N ≤ 4*D*W := by
  intro W
  have hp : (0:ℝ) < N := by positivity
  have hs := G.ball_mono (x := o) (show (N:ℝ)/2 ≤ N by linarith)
  constructor
  · refine Finset.sum_le_sum fun x hx ↦ mul_le_of_le_one_right (G.mass_nonneg x) ?_
    have h₁ := (div_le_one hp).mpr (G.mem_ball.mp hx)
    have h₂ : 0 ≤ (G.distance o x : ℝ)/N := by positivity
    unfold cutoffSq
    nlinarith
  have hh : G.volume o ((N:ℝ)/2) ≤ 4 * W := by
    unfold W cutoffMassOn
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun x _ _ ↦ mul_nonneg (by norm_num) (mul_nonneg (G.mass_nonneg _) (sq_nonneg _))))
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have h₁ : (G.distance o x : ℝ)/N ≤ 1/2 :=
      (div_le_iff₀ hp).mpr (by linarith [G.mem_ball.mp hx])
    have hc : 1 ≤ 4*G.cutoffSq o N x := by
      unfold cutoffSq
      nlinarith [sq_nonneg ((G.distance o x : ℝ)/N - 1/2)]
    rw [mul_left_comm (4:ℝ)]
    exact le_mul_of_one_le_right (G.mass_nonneg x) hc
  have hv := h o ((N:ℝ)/2) (by positivity)
  rw [show 2*((N:ℝ)/2) = N by ring] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left hh hD.le).trans_eq (by ring))

end DelmotteGraph

namespace InfiniteGraphHyp
open Set DelmotteGraph
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
include h

theorem log_control (hD : 0 < D) (hP : 0 < P) (ha : 0 < α)
    {o : V} {N : ℕ} (hN : 0 < N) {a e J : ℝ} (hj : 0 < J)
    (he : e-a ≤ J*(N : ℝ)^2) {u : ℝ → V → ℝ} (hu : G.PositiveHeat o N a e u) :
    ∃ Z : ℝ → ℝ, G.LogControl o N a e (16 * weightedConstant D P α) (4*D*J) u Z := by
  let W := G.cutoffMassOn o N (G.ball o N)
  let F (t : ℝ) := ∑ x ∈ G.ball o N, G.mass x * G.cutoffSq o N x * Real.log (u t x)
  let B := G.volume o N / (N:ℝ)^2
  let Z (t : ℝ) := (F t + (t-a)*B)/W
  have hv := G.volume_pos (Nat.cast_nonneg N) (h.loops o).1
  obtain ⟨hw₁, hw₂⟩ := cutoff_mass_bounds h.doubling hD o hN
  have hw : 0 < W := pos_of_mul_pos_right (hv.trans_le hw₂) (by positivity)
  have hb : 0 < B := by unfold B; positivity
  have hvar (t : ℝ) : 0 ≤ G.logVariance o N u t := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (mul_nonneg (G.mass_nonneg x) (sq_nonneg _)) (sq_nonneg _)
  refine ⟨Z, ?_, ?_, ?_⟩
  · have hh := G.corrected_log_monotone hN hu.sol (fun x _ ↦ G.mass_pos (h.loops x).1)
      (fun t ht x hx ↦ hu.inner ht hx)
    intro t ht z hz htz
    have hf : F t + t * B ≤ F z + z * B := hh ht hz htz
    exact div_le_div_of_nonneg_right (by linarith only [hf]) hw.le
  · intro t ht
    change F t / W ≤ (F t + (t-a)*B)/W ∧ (F t + (t-a)*B)/W ≤ F t / W + _
    rw [add_div]
    have hn : 0 ≤ t-a := sub_nonneg.mpr ht.1
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · apply add_le_add_right
      rw [div_le_iff₀ hw]
      have hh := mul_le_mul_of_nonneg_right (show t-a ≤ J*(N:ℝ)^2 by linarith [ht.2]) hb.le
      apply hh.trans
      rw [show J*(N:ℝ)^2*B = J * G.volume o N by unfold B; field_simp]
      exact (mul_le_mul_of_nonneg_left hw₂ hj.le).trans_eq (by unfold W; ring)
  · intro t ht
    obtain ⟨d, hd, hu'⟩ := h.log_variance hD hP ha hN hu.sol ht (fun x hx ↦ hu.inner ht hx)
    have he' : HasDerivWithinAt Z ((d+B)/W) (Icc a e) t := by
      have h₁ := (((hasDerivAt_id' t).sub_const a).mul_const B).hasDerivWithinAt (s := Icc a e)
      rw [one_mul] at h₁
      exact (hd.add h₁).div_const W
    refine ⟨_, he', ?_⟩
    have hc := weightedConstant_pos hD hP ha
    have hm : G.logVariance o N u t ≤
        weightedConstant D P α * (N:ℝ)^2 * (16 * (d+B)) := hu'
    have hn : 0 ≤ d+B := by
      have ht' := (hvar t).trans hm
      exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right ht'
        (by positivity)) (by norm_num)
    rw [← mul_div_assoc, le_div_iff₀ hw]
    apply le_trans (mul_le_mul_of_nonneg_right hm hw.le)
    have hw' : W ≤ G.volume o N := hw₁
    exact (mul_le_mul_of_nonneg_left hw' (by positivity)).trans_eq (by ring)

end InfiniteGraphHyp

end BirkhoffMix
