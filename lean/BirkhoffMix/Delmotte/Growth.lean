module
public import BirkhoffMix.Delmotte.Propagation

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph

open Set MeasureTheory
variable {V : Type*} {G : DelmotteGraph V}

/-- Uniform positivity on a space-time box. -/
def Plateau (G : DelmotteGraph V) (u : ℝ → V → ℝ) (x : V) (t r k : ℝ) : Prop :=
  ∀ z ∈ Icc (t-2*r^2) (t+2*r^2), ∀ y ∈ G.ball x (2*r), k ≤ u z y

theorem HighPortion.weaken {u : ℝ → V → ℝ} {x : V} {t r k B B' : ℝ}
    (h : G.HighPortion u x t r k B) (hb : B ≤ B') :
    G.HighPortion u x t r k B' := by
  obtain ⟨a,b,ha,hab,ht,v,hv,hh⟩ := h
  refine ⟨a,b,ha,hab,ht,v,⟨hv.cont,hv.bound,hv.lower.trans ?_⟩,hh⟩
  exact mul_le_mul_of_nonneg_right hb (intervalIntegral.integral_nonneg hab fun _ _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.mass_nonneg y) (sq_nonneg _))

theorem PositiveHeat.center {x : V} {r t : ℝ} {u : ℝ → V → ℝ}
    (h : G.PositiveHeat x (2*r) (t-2*r^2) (t+2*r^2) u) (hr : 0 < r) :
    0 < u t x := h.inner ⟨by nlinarith, by nlinarith⟩ (G.mem_ball.mpr
      (by simp only [distance, SimpleGraph.dist_self, Nat.cast_zero]; positivity))

/-- A substantial high portion at scale r gives a lower bound throughout
a later box of scale 2r. The comparison ball has an integer radius. -/
theorem Transfer.expand {B H : ℝ} (h : G.Transfer B 26 4 H)
    (hH : 0 < H) {x : V} {r k t : ℝ} {u : ℝ → V → ℝ}
    (hr : 1 ≤ r) (hk : 0 < k) (hu : G.PositiveHeat x (16*r) (t-2*r^2) (t+24*r^2) u)
    (hh : G.HighPortion u x t r k B) :
    G.Plateau u x (t+16*r^2) (2*r) (k/H) := by
  let N := ⌊16*r⌋₊
  have h₁ : (N:ℝ) ≤ 16*r := Nat.floor_le (by linarith)
  have h₂ : 15*r ≤ (N:ℝ) := by
    have hl : 16*r < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hn : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  intro e he y hy
  have hae : t+2*r^2 ≤ e-4*r^2 := by nlinarith [he.1]
  have hbe : e ≤ t+24*r^2 := by nlinarith [he.2]
  have hi : e-(t-2*r^2) ≤ 26*(N:ℝ)^2 := by
    have hh' := pow_le_pow_left₀ (show 0 ≤ r by linarith) (show r ≤ (N:ℝ) by linarith) 2
    linarith
  have hc := hu.restrict (y := x) (r := N)
    (by simpa [distance] using h₁) le_rfl hbe
  rw [div_le_iff₀' hH]
  exact h hn (by linarith) hk (by norm_num; exact h₁)
    (by simp only [distance, SimpleGraph.dist_self, Nat.cast_zero]; linarith)
    (by linarith [G.mem_ball.mp hy]) hae hi hc hh

/-- At each unsuccessful selection the height gains a factor K while
the radius halves. At the last scale the one-vertex time slab suffices. -/
theorem select_high {D M K B : ℝ} (hd : G.Doubling D) (hD : 0 < D)
    (hl : ∀ x, 0 < G.weight x x) (hm : G.MeanValue M) (hM : 0 < M)
    (hK : 1 ≤ K) (hB : M * Real.exp 16 ^ 2 * K^2 ≤ B)
    (hB' : D^3 * Real.exp 2 ^ 2 ≤ B)
    {x : V} {ρ T : ℝ} {u : ℝ → V → ℝ} (hr : 2 ≤ ρ)
    (hu : G.PositiveHeat x (2*ρ) (T-ρ^2) (T+ρ^2) u) :
    ∃ (n : ℕ) (y : V) (t r : ℝ),
      1 ≤ r ∧ 2^n * (2*r) = ρ ∧ y ∈ G.ball x (2*ρ) ∧ t ∈ Icc (T-ρ^2) (T+ρ^2) ∧
      K^n * u T x ≤ u t y ∧ G.HighPortion u y t r (u t y) B := by
  by_contra hfail
  have hρ : 0 < ρ := by linarith
  have aux (n : ℕ) : ∃ (y : V) (t r : ℝ),
      1 ≤ r ∧ 2^n * (2*r) = ρ ∧ (G.distance x y : ℝ) + 4*r ≤ 2*ρ ∧
      T-ρ^2 + 4*r^2 ≤ t ∧ t + 4*r^2 ≤ T+ρ^2 ∧ K^n * u T x ≤ u t y := by
    induction n with
    | zero =>
      refine ⟨x,T,ρ/2,by linarith,by ring,?_,by nlinarith,by nlinarith,by simp⟩
      simp [distance]; linarith
    | succ n ih =>
      obtain ⟨y,t,r,hr',he,hx,ha,hb,hv⟩ := ih
      have hrp : 0 < r := by linarith
      have hy : y ∈ G.ball x (2*ρ) := G.mem_ball.mpr (by linarith)
      have ht : t ∈ Icc (T-ρ^2) (T+ρ^2) := ⟨by nlinarith, by nlinarith⟩
      have hg : G.PositiveHeat y (2*r) (t-2*r^2) (t+2*r^2) u :=
        hu.restrict (by linarith) (by nlinarith) (by nlinarith)
      have hn : ¬ G.HighPortion u y t r (u t y) B :=
        fun hh ↦ hfail ⟨n,y,t,r,hr',he,hy,ht,hv,hh⟩
      have hs : 2 < r := lt_of_not_ge fun he' ↦
        hn ((hd.small_high hD.le hl hrp he' hg).weaken hB')
      have hcap : ¬ ∀ z ∈ Icc (t-2*r^2) (t+2*r^2),
          ∀ w ∈ G.ball y (2*r), u z w ≤ K * u t y :=
        fun hh ↦ hn ((hm.high hM hrp hK hg hh).weaken hB)
      push Not at hcap
      obtain ⟨z,hz,w,hw,hval⟩ := hcap
      have htri : (G.distance x w : ℝ) ≤ G.distance x y + (G.distance y w : ℝ) := by
        exact_mod_cast G.connected_graph.dist_triangle (u := x) (v := y) (w := w)
      refine ⟨w,z,r/2, by linarith, ?_, by linarith [G.mem_ball.mp hw],
        by nlinarith [hz.1], by nlinarith [hz.2], ?_⟩
      · rw [pow_succ]; linarith only [he]
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ K)).trans hval.le
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ρ (by norm_num : (1:ℝ) < 2)
  obtain ⟨_,_,r,h₀,h₁,_⟩ := aux n
  nlinarith

/-- Once a whole box has a lower bound, its enlargement has a fixed
loss, independent of the factor used to select a high point. -/
theorem Transfer.expand_many {K : ℝ} (h : G.Transfer 1 26 4 K)
    (hK : 1 ≤ K) {x : V} {ρ T r t k : ℝ} {u : ℝ → V → ℝ}
    (hu : G.PositiveHeat x (16*ρ) (T-4*ρ^2) (T+40*ρ^2) u)
    (hr : 1 ≤ r) (hk : 0 < k) (ha : T-ρ^2 ≤ t) (hb : t ≤ T+ρ^2+6*r^2)
    (hh : G.Plateau u x t r k) (n : ℕ) (hn : 2^n * r ≤ ρ) :
    ∃ z : ℝ, T-ρ^2 ≤ z ∧ z ≤ T+ρ^2+6*(2^n*r)^2 ∧
      G.Plateau u x z (2^n*r) (k / K^n) := by
  have hkp : 0 < K := by linarith
  induction n with
  | zero => exact ⟨t,ha,by simpa using hb, by simpa using hh⟩
  | succ n ih =>
    have hl : 1 ≤ 2^n*r := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hr
    rw [pow_succ', mul_assoc] at hn
    have hr' : 2^n*r ≤ ρ := by linarith
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 2^n*r) hr' 2
    obtain ⟨z,hz,hz',hp⟩ := ih hr'
    have hc : G.PositiveHeat x (16*(2^n*r)) (z-2*(2^n*r)^2) (z+24*(2^n*r)^2) u :=
      hu.restrict (by simp only [distance, SimpleGraph.dist_self, Nat.cast_zero]; linarith)
        (by nlinarith) (by nlinarith)
    have hv := h.expand hkp hl (by positivity : 0 < k/K^n) hc
      (HighPortion.of_lower (by linarith) le_rfl hp)
    rw [pow_succ' (2:ℝ), mul_assoc, pow_succ K, ← div_div]
    exact ⟨z+16*(2^n*r)^2, by nlinarith, by nlinarith, hv⟩

/-- Uniform positivity at the macroscopic scale. The K^n selection
gain cancels the K^n loss during enlargement. -/
theorem grow_plateau {D M K B H : ℝ} (hd : G.Doubling D) (hD : 0 < D)
    (hl : ∀ x, 0 < G.weight x x) (hm : G.MeanValue M) (hM : 0 < M)
    (hK : 1 ≤ K) (hB : M * Real.exp 16 ^ 2 * K^2 ≤ B)
    (hB' : D^3 * Real.exp 2 ^ 2 ≤ B)
    (h₁ : G.Transfer 1 26 4 K) (h₂ : G.Transfer B 26 4 H) (hH : 0 < H)
    {x : V} {ρ T : ℝ} {u : ℝ → V → ℝ} (hr : 2 ≤ ρ)
    (hu : G.PositiveHeat x (18*ρ) (T-4*ρ^2) (T+40*ρ^2) u) :
    ∃ (y : V) (z : ℝ), y ∈ G.ball x (2*ρ) ∧ T-ρ^2 ≤ z ∧ z ≤ T+7*ρ^2 ∧
      G.Plateau u y z ρ (u T x / H) := by
  have hlocal : G.PositiveHeat x (2*ρ) (T-ρ^2) (T+ρ^2) u :=
    hu.restrict (by simp only [distance, SimpleGraph.dist_self, Nat.cast_zero]; linarith)
      (by nlinarith) (by nlinarith)
  obtain ⟨n,y,t,r,hr₁,he,hy,ht,hv,hh⟩ :=
    select_high hd hD hl hm hM hK hB hB' hr hlocal
  have hc : G.PositiveHeat y (16*ρ) (T-4*ρ^2) (T+40*ρ^2) u :=
    hu.restrict (by linarith [G.mem_ball.mp hy]) le_rfl le_rfl
  have hk := hlocal.inner ht hy
  have hr₂ : 2*r ≤ ρ := he ▸ le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by norm_num))
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ r) (by linarith : r ≤ ρ) 2
  have hc' : G.PositiveHeat y (16*r) (t-2*r^2) (t+24*r^2) u :=
    hc.restrict (by simp only [distance, SimpleGraph.dist_self, Nat.cast_zero]; linarith)
      (by nlinarith [ht.1]) (by nlinarith [ht.2])
  have hp := h₂.expand hH hr₁ hk hc' hh
  obtain ⟨z,hz,hz',hf⟩ := h₁.expand_many hK hc (by linarith : 1 ≤ 2*r)
    (by positivity : 0 < u t y/H) (t := t+16*r^2) (by nlinarith [ht.1])
    (by nlinarith [ht.2]) hp n he.le
  rw [he] at hz' hf
  refine ⟨y,z,hy,hz,by linarith,?_⟩
  intro b hb w hw
  apply le_trans _ (hf b hb w hw)
  have hkp : 0 < K := by linarith
  rw [le_div_iff₀ (pow_pos hkp n), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by rwa [mul_comm]) hH.le

end BirkhoffMix.DelmotteGraph
