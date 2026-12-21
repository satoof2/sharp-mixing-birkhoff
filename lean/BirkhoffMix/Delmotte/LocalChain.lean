module
public import BirkhoffMix.Delmotte.LocalPHI
public import BirkhoffMix.Delmotte.InteriorPath

@[expose] public section
noncomputable section
namespace BirkhoffMix
open scoped BigOperators Classical
universe u

set_option maxHeartbeats 1200000 in
/-- Integer scales for a chain. The last time increment absorbs the remainder,
so every increment lies between `q` and `2q`. -/
private theorem local_chain_scales {ε γ δ τ σ r ρ : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/8) (hγ : 0 < γ)
    (hγε : γ ≤ ε*ρ) (hγδ : γ ≤ δ/128) (hγσ : γ ≤ σ/4) (hγ1 : γ ≤ 1/16)
    (hr : 64/γ < r) {d : ℕ} (hdlo : δ*r^2 ≤ d) (hdhi : (d : ℝ) ≤ τ*r^2) :
    ∃ R M L q k b : ℕ,
      16 ≤ ε*R ∧ (R : ℝ) ≤ ρ*r ∧ ε*R/2 ≤ (M : ℝ) ∧ (M : ℝ) ≤ ε*R ∧
      (L : ℝ) ≤ ε*R/8 ∧ (ε*R)^2 ≤ (q : ℝ) ∧ 3*(q : ℝ) ≤ (2*ε*R)^2 ∧
      (q : ℝ) ≤ σ*r^2 ∧ 0 < q ∧ 0 < k ∧ b < q ∧ k*q+b = d ∧
      2*r ≤ (k*L : ℕ) ∧ (k : ℝ) ≤ 4*τ/γ^2 := by
  have hr0 : 0 < r := lt_trans (by positivity) hr
  have hγr : 64 < γ*r := by
    have := (div_lt_iff₀ hγ).mp hr
    nlinarith
  let R := ⌊γ*r/ε⌋₊
  let a : ℝ := ε*R
  have hRf : (R : ℝ) ≤ γ*r/ε := Nat.floor_le (by positivity)
  have hRf' : γ*r/ε < (R : ℝ)+1 := Nat.lt_floor_add_one _
  have hau : a ≤ γ*r := by simpa [a, mul_comm] using (le_div_iff₀ hε).mp hRf
  have hal : γ*r < a+ε := by
    have hh := (div_lt_iff₀ hε).mp hRf'
    dsimp [a]; nlinarith only [hh]
  have ha : 16 ≤ a := by linarith only [hal, hγr, hε']
  have ha0 : 0 < a := by linarith
  have hal' : γ*r/2 ≤ a := by linarith only [hal, hγr, hε']
  have hRr : (R : ℝ) ≤ ρ*r := by
    apply (mul_le_mul_iff_of_pos_left hε).mp
    have hh := mul_le_mul_of_nonneg_right hγε hr0.le
    dsimp [a] at hau
    nlinarith only [hh, hau]
  let M := ⌊a⌋₊
  have hM : (M : ℝ) ≤ a := Nat.floor_le ha0.le
  have hM' : a/2 ≤ (M : ℝ) := by have := Nat.lt_floor_add_one a; dsimp [M]; linarith
  let L := ⌊a/8⌋₊
  have hL : (L : ℝ) ≤ a/8 := Nat.floor_le (by positivity)
  have hL' : a/16 ≤ (L : ℝ) := by have := Nat.lt_floor_add_one (a/8); dsimp [L]; linarith
  let q := ⌈a^2⌉₊
  have hq : a^2 ≤ (q : ℝ) := Nat.le_ceil _
  have hq' : (q : ℝ) < a^2+1 := Nat.ceil_lt_add_one (sq_nonneg a)
  have hq2 : (q : ℝ) ≤ 2*a^2 := by nlinarith only [hq', ha]
  have hq3 : 3*(q : ℝ) ≤ (2*a)^2 := by nlinarith only [hq', ha]
  have hqpos : 0 < q := by
    have : (0 : ℝ) < q := by nlinarith only [hq, ha]
    exact_mod_cast this
  have hγsq : γ^2 ≤ γ := by
    nlinarith only [mul_nonneg hγ.le (show 0 ≤ 1-γ by linarith only [hγ1])]
  have hqa : (q : ℝ) ≤ 2*γ^2*r^2 := by
    have hh := pow_le_pow_left₀ ha0.le hau 2
    nlinarith only [hh, hq2]
  have hqσ : (q : ℝ) ≤ σ*r^2 := by
    have hc : 2*γ^2 ≤ σ := by nlinarith only [hγsq, hγσ, hγ]
    have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
    nlinarith only [hh, hqa]
  have hqd : (q : ℝ) ≤ d := by
    have hc : 2*γ^2 ≤ δ := by nlinarith only [hγsq, hγδ, hγ]
    have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
    nlinarith only [hh, hqa, hdlo]
  have hqd' : q ≤ d := by exact_mod_cast hqd
  let k := d/q
  let b := d%q
  have hk : 0 < k := Nat.div_pos hqd' hqpos
  have hb : b < q := Nat.mod_lt _ hqpos
  have hkd : k*q+b = d := by simpa [k, b, Nat.mul_comm] using Nat.div_add_mod d q
  have hkd' : (k : ℝ)*q+b = d := by exact_mod_cast hkd
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbr : (b : ℝ) < q := by exact_mod_cast hb
  have hcover : 2*r ≤ (k*L : ℕ) := by
    push_cast
    by_contra hh
    have hkl : (k : ℝ)*L < 2*r := lt_of_not_ge hh
    have hka : (k : ℝ)*a ≤ 16*(k : ℝ)*L := by
      have := mul_le_mul_of_nonneg_left hL' (Nat.cast_nonneg k)
      nlinarith only [this]
    have hdq : (d : ℝ) < 2*(k : ℝ)*q := by
      have := mul_le_mul_of_nonneg_right hkr (Nat.cast_nonneg q)
      nlinarith only [this, hkd', hbr]
    have hdA : (d : ℝ) < 4*(k : ℝ)*a^2 := by
      have := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ 2*(k : ℝ))
      nlinarith only [this, hdq]
    have hkar : 4*(k : ℝ)*a^2 < 128*r*a := by
      have := mul_lt_mul_of_pos_right (show (k : ℝ)*a < 32*r by nlinarith only [hka, hkl]) ha0
      nlinarith only [this]
    have harg : 128*r*a ≤ 128*γ*r^2 := by
      have := mul_le_mul_of_nonneg_left hau (by positivity : 0 ≤ 128*r)
      nlinarith only [this]
    have hδr : 128*γ*r^2 ≤ δ*r^2 := by
      have hc : 128*γ ≤ δ := by nlinarith only [hγδ, hγ]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg r)
    linarith only [hdA, hkar, harg, hδr, hdlo]
  have hkbound : (k : ℝ) ≤ 4*τ/γ^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hr0)).mp
    have hsq : γ^2*r^2 ≤ 4*a^2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ γ*r/2) hal' 2
      nlinarith only [this]
    have hh := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)
    have hh' := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4*(k : ℝ))
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith only [hh, hh', hb0, hkd', hdhi]
  exact ⟨R, M, L, q, k, b, ha, hRr, hM', hM, hL, hq,
    by simpa [a, mul_assoc] using hq3, hqσ, hqpos, hk, hb, hkd, hcover, hkbound⟩

namespace DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

lemma localSolution_recenter {o w : V} {r R s e : ℝ} {u : ℤ → V → ℝ}
    (hu : G.LocalSolution o r s e u) (hR : R + G.distance o w ≤ r) :
    G.LocalSolution w R s e u := by
  constructor
  · intro t z ht he hz
    exact hu.1 t z ht he (G.ball_mono (by linarith)
      (G.ball_subset_shift o w (R+1) hz))
  · intro t z ht he hz
    exact hu.2 t z ht he (G.ball_mono hR (G.ball_subset_shift o w R hz))

/-- Half-radius specialization of the general relay through the center. -/
theorem exists_local_relay {o x y : V} {r : ℝ} {k L : ℕ}
    (hx : x ∈ G.ball o (r/2)) (hy : y ∈ G.ball o (r/2))
    (hcover : r ≤ (k*L : ℕ)) :
    ∃ v : ℕ → V, v 0 = x ∧ v k = y ∧
      (∀ i, v i ∈ G.ball o (r/2)) ∧ ∀ i, G.distance (v i) (v (i+1)) ≤ L :=
  G.exists_center_relay hx hy (by linarith : 2*(r/2) ≤ (k*L : ℕ))

end DelmotteGraph

set_option maxHeartbeats 1600000 in
/-- Discrete Gaussian bounds imply the path comparison for every spatial ratio below one.
All constants are selected before the graph; real starting times and closed
integer time bands are retained without rounding the cylinder endpoints. -/
theorem pathPHI_of_gaussian (D P α cl Cl Cr cr : ℝ)
    (hD : 0 < D) (_hP : 0 < P) (hα : 0 < α)
    (hcl : 0 < cl) (hCl : 0 < Cl) (hCr : 0 < Cr) (hcr : 0 < cr)
    (a : CylinderRatios) (ha : a.SourceValid) :
    ∃ H : ℝ, 0 < H ∧ ∀ (V : Type u) (G : DelmotteGraph V),
      InfiniteGraphHyp G D P α → Gaussian G cl Cl Cr cr → PathPHI G a H := by
  obtain ⟨ε, C, hε, hε', hC, fixed⟩ :=
    fixed_local_comparison_of_gaussian D P α cl Cl Cr cr hD hcl hCl hCr hcr
  have ht1 := ha.2.2.1
  have ht12 := ha.2.2.2.1
  have ht23 := ha.2.2.2.2.1
  have ht34 := ha.2.2.2.2.2
  have ht3 : 0 < a.t₃ := by linarith
  have ht4 : 0 < a.t₄ := by linarith
  have hθ := sub_pos.mpr ha.2.1
  let γ := min (ε*(1-a.θ)) (min ((a.t₃-a.t₂)/128) (min (a.t₁/4) (1/16)))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγε : γ ≤ ε*(1-a.θ) := min_le_left _ _
  have hγδ : γ ≤ (a.t₃-a.t₂)/128 := (min_le_right _ _).trans (min_le_left _ _)
  have hγσ : γ ≤ a.t₁/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ1 : γ ≤ 1/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let N := ⌈4*a.t₄/γ^2⌉₊
  let Ns := ⌈a.t₄*(64/γ)^2⌉₊
  let A := max 1 C
  have hA1 : 1 ≤ A := le_max_left _ _
  have hCA : C ≤ A := le_max_right _ _
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  let H := max (A^N) ((α^Ns)⁻¹)
  have hH : 0 < H := lt_of_lt_of_le (pow_pos hA N) (le_max_left _ _)
  refine ⟨H, hH, ?_⟩
  intro V G h hg o r s u hr hu tEarly tLate xEarly xLate htE htE' htL htL' hx hy hgap
  have hrad : a.θ*r ≤ r := by nlinarith only [ha.2.1, hr]
  have hgap0 : 0 ≤ tLate-tEarly := by
    obtain ⟨p, hp, _⟩ := hgap
    omega
  have hstart : s ≤ (tEarly : ℝ) := by nlinarith only [htE, ht1, sq_nonneg r]
  have hnonneg : 0 ≤ u tLate xLate := hu.1 tLate xLate
    (by nlinarith only [htL, ht3, sq_nonneg r]) htL'
    (G.ball_mono (by linarith : a.θ*r ≤ r+1) hy)
  by_cases hsmall : r ≤ 64/γ
  · have hN : tLate - tEarly ≤ Ns := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hsmall 2) ht4.le
      have hb := Nat.le_ceil (a.t₄ * (64/γ)^2)
      exact_mod_cast (show (tLate : ℝ) - tEarly ≤ Ns from (by linarith : (tLate : ℝ) - tEarly ≤
        a.t₄*(64/γ)^2).trans hb)
    have hh := h.path_bounded_radius hα hu hstart htL' hgap hN
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)
  have hlarge : 64/γ < r := lt_of_not_ge hsmall
  let d := (tLate-tEarly).toNat
  have hdeq : (d : ℤ) = tLate-tEarly := Int.toNat_of_nonneg (by omega)
  have hdr : (d : ℝ) = (tLate : ℝ)-tEarly := by exact_mod_cast hdeq
  have hdlo : (a.t₃-a.t₂)*r^2 ≤ (d : ℝ) := by nlinarith only [htE', htL, hdr]
  have hdhi : (d : ℝ) ≤ a.t₄*r^2 := by linarith only [hdr, hstart, htL']
  obtain ⟨R, M, L, q, k, b, hscale, hRr, hMlo, hMhi, hL,
    hqlo, hqhi, hqtime, hq, hk, hb, hkd, hcover, hkbound⟩ :=
    local_chain_scales hε hε' hγ hγε hγδ hγσ hγ1 hlarge hdlo hdhi
  obtain ⟨v, hv0, hvk, hvmem, hvstep⟩ := G.exists_center_relay hx hy
    (by linarith : 2*(a.θ*r) ≤ (k*L : ℕ))
  have hkN : k ≤ N := by
    have hh := hkbound.trans (Nat.le_ceil (4*a.t₄/γ^2))
    exact_mod_cast hh
  let J : ℕ → ℕ := fun i ↦ i*q + if k ≤ i then b else 0
  have hJ0 : J 0 = 0 := by simp [J, Nat.not_le.mpr hk]
  have hJk : J k = d := by simpa [J] using hkd
  have hJi : ∀ i ≤ k, J i ≤ d := by
    intro i hi
    by_cases hh : k ≤ i
    · have : i = k := by omega
      simp [this, hJk]
    · have hm := Nat.mul_le_mul_right q hi
      simp only [J, ite_eq_right hh, Nat.add_zero]
      omega
  have hnonnegJ : ∀ i ≤ k, 0 ≤ u (tEarly+(J i : ℤ)) (v i) := by
    intro i hi
    apply hu.1 _ _ _ _ (G.ball_mono (by linarith : a.θ*r ≤ r+1) (hvmem i))
    · push_cast
      exact hstart.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · have hj : (J i : ℝ) ≤ d := by exact_mod_cast hJi i hi
      push_cast
      linarith only [hj, hdr, htL']
  have hstep : ∀ i < k,
      u (tEarly+(J i : ℤ)) (v i) ≤ A * u (tEarly+(J (i+1) : ℤ)) (v (i+1)) := by
    intro i hi
    let b' := if k ≤ i+1 then b else 0
    have hb' : b' ≤ q := by dsimp [b']; split <;> omega
    have hJi' : J i = i*q := by simp [J, Nat.not_le.mpr hi]
    have hJnext : J (i+1) = (i+1)*q+b' := rfl
    let t₀ : ℤ := tEarly+(i*q : ℕ)-q
    have hte : t₀+(q : ℤ) = tEarly+(J i : ℤ) := by rw [hJi']; dsimp [t₀]; ring
    have htl : t₀+((2*q+b' : ℕ) : ℤ) = tEarly+(J (i+1) : ℤ) := by
      rw [hJnext]
      dsimp [t₀]
      ring
    have hbase : s ≤ (t₀ : ℝ) := by
      dsimp [t₀]
      push_cast
      have hiq : (0 : ℝ) ≤ (i : ℝ)*q := by positivity
      linarith only [htE, hqtime, hiq]
    have hend : (t₀ : ℝ)+(2*q+b' : ℕ) ≤ s+a.t₄*r^2 := by
      have hh : (t₀ : ℝ)+(2*q+b' : ℕ) = (tEarly : ℝ)+(J (i+1) : ℕ) := by exact_mod_cast htl
      have hj : (J (i+1) : ℝ) ≤ d := by exact_mod_cast hJi (i+1) (by omega)
      linarith only [hh, hj, hdr, htL']
    have hu' : G.LocalSolution (v i) (R : ℝ) s (s+a.t₄*r^2) u := by
      apply G.localSolution_recenter hu
      have hv := G.mem_ball.mp (hvmem i)
      linarith only [hv, hRr]
    have hx' : v i ∈ G.ball (v i) (ε*R/8) := by
      apply G.mem_ball.mpr
      simp only [DelmotteGraph.distance, SimpleGraph.dist_self, Nat.cast_zero]
      positivity
    have hy' : v (i+1) ∈ G.ball (v i) (ε*R/8) := by
      apply G.mem_ball.mpr
      exact (show (G.distance (v i) (v (i+1)) : ℝ) ≤ L by exact_mod_cast hvstep i).trans hL
    have hmlo : (ε*R)^2 ≤ ((2*q+b'-q : ℕ) : ℝ) :=
      hqlo.trans (Nat.cast_le.mpr (by omega))
    have hmhi : ((2*q+b' : ℕ) : ℝ) ≤ (2*ε*R)^2 := by
      have hh : (2*q+b' : ℕ) ≤ 3*q := by omega
      have hh' : ((2*q+b' : ℕ) : ℝ) ≤ 3*(q : ℝ) := by exact_mod_cast hh
      exact hh'.trans hqhi
    have hh := fixed V G h hg (v i) (v i) (v (i+1)) R M q (2*q+b')
      (by linarith only [hscale]) hMlo hMhi (by omega) hqlo hmlo hmhi hx' hy'
      (R : ℝ) s (s+a.t₄*r^2) u t₀ le_rfl hu' hbase hend
    rw [hte, htl] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hCA (hnonnegJ (i+1) (by omega)))
  have hchain : ∀ i ≤ k,
      u tEarly xEarly ≤ A^i * u (tEarly+(J i : ℤ)) (v i) := by
    intro i
    induction i with
    | zero => intro _; simp [hJ0, hv0]
    | succ i ih =>
      intro hi
      calc
        _ ≤ A^i * u (tEarly+(J i : ℤ)) (v i) := ih (by omega)
        _ ≤ A^i * (A * u (tEarly+(J (i+1) : ℤ)) (v (i+1))) :=
          mul_le_mul_of_nonneg_left (hstep i (by omega)) (pow_nonneg hA.le i)
        _ = _ := by rw [pow_succ]; ring
  have htend : tEarly+(J k : ℤ) = tLate := by rw [hJk, hdeq]; omega
  have hh := hchain k le_rfl
  rw [htend, hvk] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ hnonneg
  exact (pow_le_pow_right₀ hA1 hkN).trans (le_max_left _ _)

/-- Half-radius PHI with the original ambient-distance condition. -/
theorem localPHI_of_gaussian (D P α cl Cl Cr cr : ℝ)
    (hD : 0 < D) (hP : 0 < P) (hα : 0 < α)
    (hcl : 0 < cl) (hCl : 0 < Cl) (hCr : 0 < Cr) (hcr : 0 < cr)
    (a : CylinderRatios) (ha : a.Valid) :
    ∃ H : ℝ, 0 < H ∧ ∀ (V : Type u) (G : DelmotteGraph V),
      InfiniteGraphHyp G D P α → Gaussian G cl Cl Cr cr → PHI G a H := by
  obtain ⟨H, hH, hphi⟩ := pathPHI_of_gaussian.{u} D P α cl Cl Cr cr
    hD hP hα hcl hCl hCr hcr a ha.sourceValid
  exact ⟨H, hH, fun V G h hg ↦ (hphi V G h hg).toPHI ha⟩

end BirkhoffMix
