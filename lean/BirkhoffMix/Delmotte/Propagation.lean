module
public import BirkhoffMix.Delmotte.LogTest

@[expose] public section
noncomputable section
namespace BirkhoffMix

open Set
namespace DelmotteGraph
variable {V : Type*} {G : DelmotteGraph V}

/-- The ratio of the large ball's space-time mass to the scale of a test. -/
theorem MassTest.rescale {D r a b B A : ℝ} {x o : V} {N d : ℕ} {v : ℝ → V → ℝ}
    (h : G.MassTest x r a b B v) (hd : G.Doubling D) (hD : 0 < D)
    (hr : 0 < r) (hab : a ≤ b) (hB : B ≤ A)
    (hball : 2*r + G.distance o x ≤ 7/8 * (N : ℝ))
    (hscale : (N : ℝ) ≤ 2^d * r) :
    (N:ℝ)^2 * G.volume o N ≤
      ((2^d:ℝ)^2 * D^(d+1) * A) * ∫ t in a..b, G.testMass x r v t := by
  have hv := hd.volume_compare_dyadic hD.le x o (R := N) hr (d+1) (by
    rw [show G.distance x o = G.distance o x from SimpleGraph.dist_comm, pow_succ]
    linarith)
  have hi : 0 ≤ ∫ t in a..b, G.testMass x r v t :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (G.mass_nonneg y) (sq_nonneg _)
  have hh := h.lower.trans (mul_le_mul_of_nonneg_right hB hi)
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hscale 2) hv
    (G.volume_nonneg _ _) (by positivity)).trans
  change _ ≤ _ * (∫ t in a..b, ∑ y ∈ G.ball x (2*r), G.mass y * (v t y)^2)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2^d:ℝ)^2 * D^(d+1))]

/-- One comparison from a high portion to a later point. Parameters d, J
bound the spatial ratio and duration of the common logarithmic cylinder. -/
def Transfer (G : DelmotteGraph V) (B J : ℝ) (d : ℕ) (H : ℝ) : Prop :=
  ∀ {o x y : V} {N : ℕ} {t e r k : ℝ} {u : ℝ → V → ℝ},
    0 < N → 0 < r → 0 < k → (N : ℝ) ≤ 2^d * r →
    2*r + G.distance o x ≤ 7/8 * (N : ℝ) →
    2*r + G.distance o y ≤ 7/8 * (N : ℝ) →
    t+2*r^2 ≤ e-4*r^2 → e-(t-2*r^2) ≤ J*(N:ℝ)^2 →
    G.PositiveHeat o N (t-2*r^2) e u →
    G.HighPortion u x t r k B → k ≤ H * u e y

end DelmotteGraph

universe u

theorem uniform_transfer {D P α M : ℝ} (hD : 0 < D) (hP : 0 < P) (ha : 0 < α)
    (hM : 0 < M) (B J : ℝ) (hB : 0 < B) (hJ : 0 < J) (d : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (V : Type u) (G : DelmotteGraph V),
      InfiniteGraphHyp G D P α → G.MeanValue M → G.Transfer B J d H := by
  let C := 16 * InfiniteGraphHyp.weightedConstant D P α
  have hC : 0 < C := mul_pos (by norm_num) (InfiniteGraphHyp.weightedConstant_pos hD hP ha)
  let B' := 4*M*Real.exp 16 ^ 2
  let A := (2^d:ℝ)^2 * D^(d+1) * (B+B')
  let H := Real.exp (4*D*J + 2*(512*C*A)) * (4*A*J)^2
  have hB' : 0 < B' := by unfold B'; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max 1 H, le_max_left _ _, ?_⟩
  intro V G h hm o x y N t e r k u hN hr hk hscale hx hy hg ht hu hhigh
  obtain ⟨Z, hz⟩ := h.log_control hD hP ha hN hJ ht hu
  obtain ⟨a,b,hsa,hab,hbt,v,hv,hk'⟩ := hhigh
  have hce : e-4*r^2 ≤ e := by nlinarith
  have hu' : G.PositiveHeat y (2*r) (e-4*r^2) e u :=
    hu.restrict (by linarith) (by linarith) le_rfl
  obtain ⟨w,hw,hw'⟩ := hm.low hr hu'
  have hl := hu'.inner (right_mem_Icc.mpr hce)
    (show y ∈ G.ball y (2*r) from G.mem_ball.mpr
      (by simp only [DelmotteGraph.distance, SimpleGraph.dist_self, Nat.cast_zero]; positivity))
  have h₁ := hv.rescale h.doubling hD hr hab (le_add_of_nonneg_right hB'.le) hx hscale
  have h₂ := hw.rescale h.doubling hD hr hce (le_add_of_nonneg_left hB.le) hy hscale
  have hc : k ≤ H * u e y :=
    hz.compare hC hN (G.volume_pos (Nat.cast_nonneg _) (h.loops o).1)
      (fun t ht z hzz ↦ hu.inner ht hzz) hv hw hsa hab (hbt.trans hg) hce hx hy
      hA hJ h₁ h₂ ht hk hl hk' hw'
  exact hc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le)

end BirkhoffMix
