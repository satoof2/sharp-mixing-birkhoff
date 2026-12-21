module
public import BirkhoffMix.Delmotte.ContinuousHarnack
public import BirkhoffMix.Delmotte.InteriorPath

@[expose] public section
noncomputable section
namespace BirkhoffMix

open Set DelmotteGraph
variable {V : Type*} {G : DelmotteGraph V}

/-- At small scales consecutive relay vertices are equal or adjacent.
Only the adjacent case needs a lower bound on the elapsed time. -/
private theorem continuous_relay_edge {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
    (hα : 0 < α) {o x y : V} {R s e a b δ L : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution o R s e u) (hx : x ∈ G.ball o R)
    (hy : y ∈ G.ball o R) (hxy : G.distance x y ≤ 1)
    (ha : s ≤ a) (hb : b ≤ e) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hgap : δ*R^2 ≤ b-a) (hl : b-a ≤ L) :
    u a x ≤ (δ*α)⁻¹ * Real.exp L * u b y := by
  have hab : a ≤ b := by nlinarith
  have hx' := hu.1 a ⟨ha,hab.trans hb⟩ x (G.ball_mono (by linarith : R ≤ R+1) hx)
  have hy' := hu.1 b ⟨ha.trans hab,hb⟩ y (G.ball_mono (by linarith : R ≤ R+1) hy)
  have hs : δ*α * (Real.exp a * u a x) ≤ Real.exp b * u b y := by
    by_cases he : x = y
    · subst y
      have hle : δ*α ≤ 1 := (mul_le_of_le_one_left hα.le hd).trans (h.alpha_le_one x)
      exact (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le hx') hle).trans
        (hu.exp_mono hx (G.mass_pos (h.loops x).1) ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab)
    have hR : 1 ≤ R := by
      by_contra! hR
      have hz (v : V) (hv : v ∈ G.ball o R) : o = v := by
        by_contra hh
        have h1 : (1:ℝ) ≤ G.distance o v := by
          exact_mod_cast G.connected_graph.pos_dist_of_ne hh
        linarith [G.mem_ball.mp hv]
      exact he ((hz x hx).symm.trans (hz y hy))
    have hw := (G.adj_iff.mp (SimpleGraph.dist_eq_one_iff_adj.mp
      (le_antisymm hxy (G.connected_graph.pos_dist_of_ne he)))).2
    rw [G.weight_symm] at hw
    have ht : δ ≤ b-a := (le_mul_of_one_le_right hδ.le (by nlinarith : 1 ≤ R^2)).trans hgap
    rw [mul_assoc δ]
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans
      (h.continuous_neighbor hα hu hx hy hw ha hab hb)
  rw [mul_assoc, le_inv_mul_iff₀ (mul_pos hδ hα)]
  apply (mul_le_mul_iff_right₀ (Real.exp_pos a)).mp
  rw [mul_left_comm]
  exact hs.trans ((mul_le_mul_of_nonneg_right (show Real.exp b ≤ Real.exp a * Real.exp L by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)) hy').trans_eq
      (mul_assoc _ _ _))

/-- A comparison on a cylinder ending at the actual next relay time.
This also works when that time is the final closed endpoint. -/
private def relayRatios (ρ σ δ : ℝ) : CylinderRatios :=
  ⟨1/2, (σ/2)/ρ^2, (σ-δ)/ρ^2, (σ-δ/2)/ρ^2, σ/ρ^2⟩

private theorem relay_valid {ρ σ δ : ℝ} (hρ : 0 < ρ)
    (hd : 0 < δ) (hσ : 2*δ < σ) : (relayRatios ρ σ δ).Valid := by
  have hp : 0 < σ := by linarith
  simp only [relayRatios, CylinderRatios.Valid, div_lt_div_iff_of_pos_right (sq_pos_of_pos hρ)]
  exact ⟨by norm_num, le_rfl, by positivity, by linarith, by linarith, by linarith⟩

private theorem continuous_relay_ball {ρ σ δ H : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hphi : ContinuousPHI G (relayRatios ρ σ δ) H)
    {o x y : V} {R s e a b : ℝ} {u : ℝ → V → ℝ}
    (hu : G.ContinuousLocalSolution o R s e u) (hR : 0 < R)
    (hx : ρ*R + G.distance o x ≤ R)
    (hxy : (G.distance x y : ℝ) ≤ ρ*R/2)
    (ha : s + σ*R^2 ≤ a) (hb : b ≤ e)
    (hab : a ≤ b) (hlo : δ*R^2 ≤ b-a) (hhi : b-a ≤ σ/2*R^2) :
    u a x ≤ H * u b y := by
  let s' := b-σ*R^2
  have heq (z : ℝ) : s' + z/ρ^2*(ρ*R)^2 = b-σ*R^2 + z*R^2 := by
    unfold s'
    field_simp
  have hs : s ≤ s' := by unfold s'; linarith
  have ht : s' + (relayRatios ρ σ δ).t₄ * (ρ*R)^2 = b := by
    dsimp [relayRatios]
    rw [heq]; ring
  refine hphi x _ s' u (mul_pos hρ hR) (hu.restrict hx hs (ht.le.trans hb)) a ?_ b ?_ x ?_ y ?_
  · simp only [relayRatios, mem_Icc, heq]
    constructor <;> linarith
  · simp only [relayRatios, mem_Icc, heq]
    constructor <;> linarith [mul_nonneg hδ.le (sq_nonneg R)]
  · apply G.mem_ball.mpr
    simp only [relayRatios, distance, SimpleGraph.dist_self, Nat.cast_zero]
    positivity
  · exact G.mem_ball.mpr (by dsimp [relayRatios]; linarith)

private theorem relay_length {N : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hN : 8/ρ < N) :
    ∃ L : ℕ, 2*R ≤ (N*L : ℕ) ∧ ((L:ℝ) ≤ ρ*R/2 ∨ (L = 1 ∧ R ≤ 2/ρ)) := by
  let L := max 1 ⌊ρ*R/2⌋₊
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (le_max_left _ _ : 1 ≤ L)
  have hl' : ρ*R/2 < (L:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le
    (by gcongr; exact le_max_right _ _)
  refine ⟨L, ?_, ?_⟩
  · have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hρ).mp hN) hR
    push_cast
    linarith only [hh, mul_le_mul_of_nonneg_left (show ρ*R/4 ≤ L by linarith)
      (Nat.cast_nonneg (α := ℝ) N)]
  · rcases le_or_gt 1 (ρ*R/2) with h | h
    · left
      unfold L
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le h (Nat.floor_le (by positivity))
    · exact Or.inr ⟨by simp [L, Nat.floor_eq_zero.mpr h], (le_div_iff₀ hρ).mpr (by linarith)⟩

universe u

/-- Continuous Harnack for the entire spatial range 0 < θ < 1. The number
of relay steps is chosen before the graph, radius, and comparison times. -/
theorem uniform_continuousPHI_source (D P α : ℝ) (hD : 0 < D) (hP : 0 < P) (hα : 0 < α)
    (a : CylinderRatios) (ha : a.SourceValid) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
      ContinuousPHI G a C := by
  obtain ⟨_, hθ, h₁, h₂, h₃, h₄⟩ := ha
  let ρ := 1-a.θ
  have hρ : 0 < ρ := sub_pos.mpr hθ
  obtain ⟨N, hN⟩ := exists_nat_gt (max (8/ρ) (2*a.t₄/a.t₁))
  have hn := (le_max_left _ _).trans_lt hN
  have hp : 0 < (N:ℝ) := (by positivity : (0:ℝ) < 8/ρ).trans hn
  have hm : 2*a.t₄ < N*a.t₁ := (div_lt_iff₀ h₁).mp ((le_max_right _ _).trans_lt hN)
  let δ := (a.t₃-a.t₂)/N
  have hδ : 0 < δ := div_pos (sub_pos.mpr h₃) hp
  have hδ' : 2*δ < a.t₁ := by
    unfold δ
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    linarith
  obtain ⟨H, hH, hphi⟩ := uniform_continuousPHI.{u} D P α hD hP hα _
    (relay_valid hρ hδ hδ')
  let B := (min 1 δ * α)⁻¹ * Real.exp (a.t₄ * (2/ρ)^2)
  let C := max H B
  have hC : 0 < C := hH.trans_le (le_max_left _ _)
  refine ⟨C^N, pow_pos hC _, ?_⟩
  intro V G h o R s u hR hu t ht b hb x hx y hy
  obtain ⟨L,hl,hl'⟩ := relay_length hR hρ hn
  have hθ' : a.θ*R ≤ R := by nlinarith
  obtain ⟨v,h₀,hend,hv,hstep⟩ := G.exists_center_relay hx hy (by
    linarith : 2*(a.θ*R) ≤ (N*L : ℕ))
  let τ := (b-t)/N
  let T (i : ℕ) := t + i*τ
  have hT : T N = b := by unfold T τ; rw [mul_div_cancel₀ _ hp.ne']; ring
  have hlow : δ*R^2 ≤ τ := by
    unfold δ τ
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    linarith [hb.1, ht.2]
  have hhigh : τ ≤ a.t₁/2*R^2 := by
    unfold τ
    rw [div_le_iff₀ hp]
    linarith only [ht.1, hb.2, mul_le_mul_of_nonneg_right hm.le (sq_nonneg R),
      mul_nonneg h₁.le (sq_nonneg R)]
  have hτ : 0 ≤ τ := (mul_nonneg hδ.le (sq_nonneg R)).trans hlow
  have hstart (i : ℕ) : s+a.t₁*R^2 ≤ T i :=
    ht.1.trans (le_add_of_nonneg_right (by positivity))
  have hchain (i : ℕ) (hi : i ≤ N) : u t x ≤ C^i * u (T i) (v i) := by
    induction i with
    | zero => simp [T, h₀]
    | succ i ih =>
      have hnext : T (i+1) ≤ b := by
        rw [← hT]
        unfold T
        gcongr
      have he := hnext.trans hb.2
      have hs : s ≤ T i :=
        (le_add_of_nonneg_right (mul_nonneg h₁.le (sq_nonneg R))).trans (hstart i)
      have hd : T (i+1) - T i = τ := by unfold T; push_cast; ring
      have htime : T i ≤ T (i+1) := by linarith
      have hn' := hu.1 (T (i+1)) ⟨hs.trans htime,he⟩ (v (i+1))
        (G.ball_mono (by linarith : a.θ*R ≤ R+1) (hv _))
      apply (ih (by omega)).trans
      rw [pow_succ, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC.le i)
      rcases hl' with hlr | ⟨heq, hbound⟩
      · have hx' : ρ*R + G.distance o (v i) ≤ R := by
          unfold ρ
          linarith [G.mem_ball.mp (hv i)]
        have hxy : (G.distance (v i) (v (i+1)) : ℝ) ≤ ρ*R/2 :=
          (Nat.cast_le.mpr (hstep i)).trans hlr
        exact (continuous_relay_ball hρ hδ (hphi V G h) hu hR hx' hxy (hstart i) he
          htime (by linarith) (by linarith)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hn')
      · have hgap := (mul_le_mul_of_nonneg_right (min_le_right 1 δ) (sq_nonneg R)).trans hlow
        have hbound' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hbound 2)
          (by linarith : 0 ≤ a.t₄)
        have hh : u (T i) (v i) ≤ B * u (T (i+1)) (v (i+1)) :=
          continuous_relay_edge h hα hu (G.ball_mono hθ' (hv _)) (G.ball_mono hθ' (hv _))
            ((hstep i).trans_eq heq) hs he (lt_min zero_lt_one hδ) (min_le_left _ _)
            (by linarith) (by linarith)
        exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn')
  simpa only [hT,hend] using hchain N le_rfl

end BirkhoffMix
