module
public import BirkhoffMix.Delmotte.KilledKernel

@[expose] public section
noncomputable section
universe u
namespace BirkhoffMix
open scoped BigOperators Classical

private lemma polynomial_exp_bound (b : ℝ) (hb : 0 < b) (ν : ℕ) (v : ℝ)
    (hv : 0 ≤ v) : v^ν * Real.exp (-b*v) ≤ (ν.factorial : ℝ)/b^ν := by
  have hf : (0 : ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  have hh := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (b*v) (mul_nonneg hb.le hv) ν)
  rw [mul_pow] at hh
  rw [neg_mul, Real.exp_neg]
  apply (le_div_iff₀ (pow_pos hb ν)).mpr
  calc
    _ = (b^ν*v^ν)/Real.exp (b*v) := by ring
    _ ≤ ν.factorial := (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hh)

namespace DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

def dirichletOp (A : Finset V) : Module.End ℝ (V → ℝ) where
  toFun f x := if x ∈ A then ∑ z ∈ G.neighbors x, G.transition x z * f z else 0
  map_add' f g := by ext x; simp [mul_add, Finset.sum_add_distrib]; split <;> simp_all
  map_smul' a f := by
    ext x
    simp [Finset.mul_sum, mul_left_comm]

lemma dirichletOp_nonneg (A : Finset V) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ G.dirichletOp A f x := by
  change 0 ≤ if x ∈ A then _ else _
  split
  · exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
      (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x)) (hf z)
  · exact le_rfl

lemma dirichletOp_kernel_sum (A S : Finset V) (f : V → ℝ) (n : ℕ) (x : V) :
    G.dirichletOp A (fun z ↦ ∑ y ∈ S, G.killed A n z y * f y) x =
      ∑ y ∈ S, G.killed A (n+1) x y * f y := by
  by_cases hx : x ∈ A
  · simp only [dirichletOp, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte,
      killed, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · simp [dirichletOp, killed, hx]

/-- Propagate on the outer Dirichlet domain, then fill the deficit only on an
inner boundary. This avoids falsely treating the outer killed kernel as symmetric. -/
def filledEvolution (A S F : Finset V) (u : ℕ → V → ℝ) : ℕ → V → ℝ
  | 0, x => if x ∈ S then u 0 x else 0
  | n+1, x => if x ∈ F then u (n+1) x else G.dirichletOp A (filledEvolution A S F u n) x

def boundaryDefect (A S F : Finset V) (u : ℕ → V → ℝ) (n : ℕ) (x : V) : ℝ :=
  if x ∈ F then u (n+1) x - G.dirichletOp A (G.filledEvolution A S F u n) x else 0

lemma filledEvolution_step (A S F : Finset V) (u : ℕ → V → ℝ) (n : ℕ) :
    G.filledEvolution A S F u (n+1) =
      G.dirichletOp A (G.filledEvolution A S F u n) + G.boundaryDefect A S F u n := by
  ext x
  simp only [filledEvolution, boundaryDefect, Pi.add_apply]
  split <;> simp_all

theorem filledEvolution_bounds {A B S F : Finset V} (hSB : S ⊆ B) (hFB : F ⊆ B)
    (hstep : ∀ x ∈ A, G.neighbors x ⊆ B) {u : ℕ → V → ℝ} {N : ℕ}
    (hu : ∀ n ≤ N, ∀ x ∈ B, 0 ≤ u n x)
    (heq : ∀ n < N, ∀ x ∈ A, u (n+1) x =
      ∑ z ∈ G.neighbors x, G.transition x z * u n z) :
    ∀ n ≤ N, (∀ x, 0 ≤ G.filledEvolution A S F u n x) ∧
      ∀ x ∈ B, G.filledEvolution A S F u n x ≤ u n x := by
  intro n
  induction n with
  | zero =>
    intro hn
    constructor
    · intro x
      by_cases hx : x ∈ S
      · simpa [filledEvolution, hx] using hu 0 hn x (hSB hx)
      · simp [filledEvolution, hx]
    · intro x hx; by_cases hs : x ∈ S <;> simp [filledEvolution, hs, hu 0 hn x hx]
  | succ n ih =>
    intro hn
    have hh := ih (by omega)
    constructor
    · intro x
      by_cases hf : x ∈ F
      · simpa [filledEvolution, hf] using hu (n+1) hn x (hFB hf)
      · simpa only [filledEvolution, ite_eq_right hf] using G.dirichletOp_nonneg A hh.1 x
    · intro x hx
      by_cases hf : x ∈ F
      · simp [filledEvolution, hf]
      · simp only [filledEvolution, ite_eq_right hf, dirichletOp, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with ha
        · rw [heq n (by omega) x ha]
          exact Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left
            (hh.2 z (hstep x ha hz)) (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x))
        · exact hu (n+1) hn x hx

theorem filledEvolution_eq {A S F : Finset V} (hSA : S ⊆ A)
    (hinner : ∀ x ∈ S, x ∉ F → G.neighbors x ⊆ S) {u : ℕ → V → ℝ} {N : ℕ}
    (heq : ∀ n < N, ∀ x ∈ A, u (n+1) x =
      ∑ z ∈ G.neighbors x, G.transition x z * u n z) :
    ∀ n ≤ N, ∀ x ∈ S, G.filledEvolution A S F u n x = u n x := by
  intro n
  induction n with
  | zero => intro hn x hx; simp [filledEvolution, hx]
  | succ n ih =>
    intro hn x hx
    by_cases hf : x ∈ F
    · simp [filledEvolution, hf]
    · simp only [filledEvolution, ite_eq_right hf, dirichletOp, LinearMap.coe_mk,
        AddHom.coe_mk, ite_eq_left (hSA hx)]
      rw [heq n (by omega) x (hSA hx)]
      exact Finset.sum_congr rfl fun z hz ↦ by rw [ih (by omega) z (hinner x hx hf hz)]

theorem boundaryDefect_nonneg {A B S F : Finset V} (hSB : S ⊆ B) (hFA : F ⊆ A)
    (hFB : F ⊆ B) (hstep : ∀ x ∈ A, G.neighbors x ⊆ B)
    {u : ℕ → V → ℝ} {N n : ℕ}
    (hu : ∀ n ≤ N, ∀ x ∈ B, 0 ≤ u n x)
    (heq : ∀ n < N, ∀ x ∈ A, u (n+1) x =
      ∑ z ∈ G.neighbors x, G.transition x z * u n z) (hn : n < N) (x : V) :
    0 ≤ G.boundaryDefect A S F u n x := by
  by_cases hx : x ∈ F
  · simp only [boundaryDefect, ite_eq_left hx, sub_nonneg, dirichletOp,
      LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left (hFA hx)]
    rw [heq n hn x (hFA hx)]
    exact Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left
      ((G.filledEvolution_bounds hSB hFB hstep hu heq n hn.le).2 z (hstep x (hFA hx) hz))
      (div_nonneg (G.weight_nonneg x z) (G.mass_nonneg x))
  · simp [boundaryDefect, hx]

/-- Exact nonnegative-source representation, with the `n-(t+1)` time shift. -/
theorem filledEvolution_decomposition (A S F : Finset V) (u : ℕ → V → ℝ) (n : ℕ) (x : V) :
    G.filledEvolution A S F u n x =
      (∑ z ∈ S, G.killed A n x z * u 0 z) +
      ∑ t ∈ Finset.range n, ∑ z ∈ F,
        G.killed A (n-(t+1)) x z * G.boundaryDefect A S F u t z := by
  induction n generalizing x with
  | zero => simp [filledEvolution]
  | succ n ih =>
    have he : G.filledEvolution A S F u n = (fun w ↦ ∑ z ∈ S, G.killed A n w z * u 0 z) +
        ∑ t ∈ Finset.range n, (fun w ↦ ∑ z ∈ F,
          G.killed A (n-(t+1)) w z * G.boundaryDefect A S F u t z) := by
      ext w
      simpa using ih w
    rw [filledEvolution_step, Pi.add_apply, he, map_add, map_sum, Pi.add_apply]
    simp only [Finset.sum_apply, dirichletOp_kernel_sum]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, killed_zero]
    have hd : (∑ z ∈ F, (if x = z then (1 : ℝ) else 0) * G.boundaryDefect A S F u n z) =
        G.boundaryDefect A S F u n x := by
      by_cases hx : x ∈ F <;> simp [boundaryDefect, hx]
    rw [hd, ← add_assoc]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [show n-(t+1)+1 = n-t by omega]
    simp

/-- Reachability at the later point is needed only when the earlier kernel is
nonzero. In particular, no strict time-gap hypothesis is introduced. -/
theorem killed_comparison_of_reachable {A : Finset V} {n m : ℕ} {x y z : V}
    {C : ℝ} (hC : 0 ≤ C) (hnm : n ≤ m)
    (hgap : G.distance y x ≤ m-n)
    (hcomp : G.distance y z ≤ m → G.killed A n x z ≤ C * G.killed A m y z) :
    G.killed A n x z ≤ C * G.killed A m y z := by
  by_cases hz : G.distance y z ≤ m
  · exact hcomp hz
  · have htri : G.distance y z ≤ G.distance y x + G.distance x z :=
      G.connected_graph.dist_triangle
    rw [G.killed_eq_zero_of_lt_distance (by omega : n < G.distance x z)]
    exact mul_nonneg hC (G.killed_nonneg A m y z)

/-- Compare each nonnegative initial and boundary contribution, retaining the
additional sources between the two observation times on the later side. -/
theorem filledEvolution_comparison (A S F : Finset V) (u : ℕ → V → ℝ)
    {n m : ℕ} {x y : V} {C : ℝ} (hC : 0 ≤ C) (hnm : n ≤ m)
    (hu : ∀ z ∈ S, 0 ≤ u 0 z)
    (hf : ∀ t < m, ∀ z ∈ F, 0 ≤ G.boundaryDefect A S F u t z)
    (hi : ∀ z ∈ S, G.killed A n x z ≤ C * G.killed A m y z)
    (hb : ∀ t < n, ∀ z ∈ F,
      G.killed A (n-(t+1)) x z ≤ C * G.killed A (m-(t+1)) y z) :
    G.filledEvolution A S F u n x ≤ C * G.filledEvolution A S F u m y := by
  rw [G.filledEvolution_decomposition A S F u n x,
    G.filledEvolution_decomposition A S F u m y, mul_add]
  apply add_le_add
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz ↦ by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hi z hz) (hu z hz)
  · calc
      _ ≤ ∑ t ∈ Finset.range n, ∑ z ∈ F,
          C * (G.killed A (m-(t+1)) y z * G.boundaryDefect A S F u t z) := by
        apply Finset.sum_le_sum
        intro t ht
        have ht' := Finset.mem_range.mp ht
        exact Finset.sum_le_sum fun z hz ↦ by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (hb t ht' z hz) (hf t (lt_of_lt_of_le ht' hnm) z hz)
      _ ≤ ∑ t ∈ Finset.range m, ∑ z ∈ F,
          C * (G.killed A (m-(t+1)) y z * G.boundaryDefect A S F u t z) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
        intro t ht _
        exact Finset.sum_nonneg fun z hz ↦ mul_nonneg hC
          (mul_nonneg (G.killed_nonneg A _ y z) (hf t (Finset.mem_range.mp ht) z hz))
      _ = _ := by simp only [Finset.mul_sum]

end DelmotteGraph

namespace InfiniteGraphHyp
variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
include h

/-- Move the Gaussian upper density to a fixed reference ball once the time
is comparable to its squared radius. -/
theorem gaussian_density_upper {cl Cl Cr cr ρ : ℝ} (hD : 0 ≤ D)
    (hCr : 0 ≤ Cr) (hcr : 0 ≤ cr) (hg : Gaussian G cl Cl Cr cr)
    {o x z : V} {t k : ℕ} (ht : 0 < t) (hρ : 0 ≤ ρ)
    (hscale : ρ + (G.distance x o : ℝ) ≤ 2^k * Real.sqrt t) :
    G.power t x z ≤ (Cr*D^k) * G.mass z / G.volume o ρ := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht'
  have hvx := G.volume_pos hs.le (h.loops x).1
  have hv := G.volume_pos hρ (h.loops o).1
  have hm := G.mass_nonneg z
  have hcoef : 0 ≤ Cr * G.mass z / G.volume x (Real.sqrt t) := by positivity
  have hup : G.power t x z ≤ Cr * G.mass z / G.volume x (Real.sqrt t) := by
    by_cases hr : G.distance x z ≤ t
    · have hexp : Real.exp (-cr * ((G.distance x z : ℝ)^2 / (t : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcr)
          (div_nonneg (sq_nonneg _) ht'.le))
      exact (hg t x z ht hr).2.trans (by simpa using mul_le_mul_of_nonneg_left hexp hcoef)
    · rw [G.power_eq_zero_of_lt_distance (by omega : t < G.distance x z)]
      exact hcoef
  have hvol := h.doubling.volume_compare_dyadic hD x o hs k hscale
  apply (le_div_iff₀ hv).mpr
  calc
    _ ≤ (Cr * G.mass z / G.volume x (Real.sqrt t)) * G.volume o ρ :=
      mul_le_mul_of_nonneg_right hup hv.le
    _ ≤ (Cr * G.mass z / G.volume x (Real.sqrt t)) *
        (D^k * G.volume x (Real.sqrt t)) := mul_le_mul_of_nonneg_left hvol hcoef
    _ = _ := by field_simp

/-- A boundary density bound uniform in the small return time. It uses full
kernel reversibility, never reversibility at a killed boundary endpoint. -/
theorem gaussian_boundary_density_upper {cl Cl Cr cr : ℝ}
    (hD : 0 < D) (hCr : 0 < Cr) (hcr : 0 < cr)
    (hg : Gaussian G cl Cl Cr cr) {ν : ℕ} (hν : D ≤ (2 : ℝ)^ν)
    {o x z : V} {R t : ℕ} (hR : 0 < R) (ht : 0 < t)
    (htR : (t : ℝ) ≤ ((R : ℝ)/4)^2) (hz : G.distance o z = R)
    (hx : x ∈ G.ball o ((R : ℝ)/4)) :
    G.power t x z ≤ (Cr * 6^ν * (ν.factorial : ℝ)/(cr/4)^ν) *
      G.mass z / G.volume o ((R : ℝ)/4) := by
  let b := Cr * 6^ν * (ν.factorial : ℝ)/(cr/4)^ν
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have htail : ∀ v : ℝ, 1 ≤ v → Cr * 6^ν * v^ν * Real.exp (-(cr/4)*v) ≤ b := by
    intro v hv
    have hh := mul_le_mul_of_nonneg_left (polynomial_exp_bound (cr/4) (by positivity) ν v
      (by linarith)) (show 0 ≤ Cr*6^ν by positivity)
    simpa [b, mul_assoc, mul_div_assoc] using hh
  have hrad : 2*(1/8 : ℝ)*R = (R : ℝ)/4 := by ring
  have hsmall := h.gaussian_boundary_upper hD hCr hcr hb hg hν
    (show (0 : ℝ) < 1/8 by norm_num) (show (1/8 : ℝ) ≤ 1/8 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl) (show (2*(1/8 : ℝ)*1) ≤ 1 by norm_num)
    htail hR ht (by simpa only [hrad] using htR) hz
    (by simpa only [hrad] using hx)
  have hsmall' : G.power t z x ≤ b * G.mass x / G.volume o ((R : ℝ)/4) := by
    simpa only [hrad] using hsmall
  apply (mul_le_mul_iff_of_pos_left (G.mass_pos (h.loops x).1)).mp
  rw [h.detailed_balance]
  calc
    _ ≤ G.mass z * (b * G.mass x / G.volume o ((R : ℝ)/4)) :=
      mul_le_mul_of_nonneg_left hsmall' (G.mass_nonneg z)
    _ = _ := by dsimp [b]; ring

/-- The inner-boundary contribution is bounded at every return time, including
time zero, by one density relative to the reference ball. -/
theorem gaussian_boundary_upper_all_times {cl Cl Cr cr a : ℝ}
    (hD : 0 < D) (hCr : 0 < Cr) (hcr : 0 < cr)
    (hg : Gaussian G cl Cl Cr cr) {ν : ℕ} (hν : D ≤ (2 : ℝ)^ν)
    {o x z : V} {M : ℕ} (ha : 0 < a) (hM : a/2 ≤ (M : ℝ))
    (hx : x ∈ G.ball o (a/8)) (hz : G.distance o z = M) (t : ℕ) :
    G.power t x z ≤
      (Cr*D^5 + (Cr*6^ν*(ν.factorial : ℝ)/(cr/4)^ν)*D^4) *
        G.mass z / G.volume o (2*a) := by
  let b := Cr*6^ν*(ν.factorial : ℝ)/(cr/4)^ν
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hm := G.mass_nonneg z
  have hv := G.volume_pos (by positivity : 0 ≤ 2*a) (h.loops o).1
  have hMpos : (0 : ℝ) < M := by linarith
  have hx' := G.mem_ball.mp hx
  have hxo : (G.distance x o : ℝ) ≤ a/8 := by
    simpa only [DelmotteGraph.distance, G.graph.dist_comm (u := x) (v := o)] using hx'
  by_cases ht : t = 0
  · subst t
    have hne : x ≠ z := by
      intro heq
      subst x
      rw [hz] at hx'
      linarith
    simp only [DelmotteGraph.power, ite_eq_right hne]
    positivity
  have htpos : 0 < t := Nat.pos_of_ne_zero ht
  by_cases hsmall : (t : ℝ) ≤ ((M : ℝ)/4)^2
  · have hu := h.gaussian_boundary_density_upper hD hCr hcr hg hν
      (by exact_mod_cast hMpos) htpos hsmall hz (G.ball_mono (by linarith) hx)
    have hvs := G.volume_pos (by positivity : 0 ≤ (M : ℝ)/4) (h.loops o).1
    have hvol : G.volume o (2*a) ≤ D^4 * G.volume o ((M : ℝ)/4) := by
      apply h.doubling.volume_compare_dyadic hD.le o o (by positivity) 4
      simp only [DelmotteGraph.distance, SimpleGraph.dist_self, Nat.cast_zero, add_zero]
      norm_num
      linarith
    apply (le_div_iff₀ hv).mpr
    calc
      _ ≤ (b*G.mass z/G.volume o ((M : ℝ)/4)) * G.volume o (2*a) :=
        mul_le_mul_of_nonneg_right hu hv.le
      _ ≤ (b*G.mass z/G.volume o ((M : ℝ)/4)) *
          (D^4 * G.volume o ((M : ℝ)/4)) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = b*D^4*G.mass z := by field_simp
      _ ≤ _ := by dsimp [b]; nlinarith [mul_nonneg (show 0 ≤ Cr*D^5 by positivity) hm]
  · have hs : (M : ℝ)/4 ≤ Real.sqrt (t : ℝ) :=
      (Real.le_sqrt (by positivity) (Nat.cast_nonneg t)).mpr (le_of_not_ge hsmall)
    have hu := h.gaussian_density_upper hD.le hCr.le hcr.le hg htpos
      (show 0 ≤ 2*a by positivity) (k := 5) (o := o) (x := x) (z := z)
      (by norm_num; linarith)
    apply hu.trans
    apply div_le_div_of_nonneg_right _ hv.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hb (by positivity))) hm

lemma local_solution_transition {o x : V} {r s e : ℝ} {u : ℤ → V → ℝ}
    (hu : G.LocalSolution o r s e u) {t : ℤ} (ht : s ≤ (t : ℝ))
    (he : ((t+1 : ℤ) : ℝ) ≤ e) (hx : x ∈ G.ball o r) :
    u (t+1) x = ∑ z ∈ G.neighbors x, G.transition x z * u t z := by
  have hm := (G.mass_pos (h.loops x).1).ne'
  apply (mul_left_cancel₀ hm)
  rw [hu.2 t x ht he hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  dsimp [DelmotteGraph.transition]
  field_simp

/-- A finite-domain comparison for an actual local solution. The outer layer
is used only for nonnegativity; its points need not satisfy the equation. -/
theorem localSolution_le_of_killed_comparison
    {A B S F : Finset V} (hSA : S ⊆ A) (hAB : A ⊆ B) (hFS : F ⊆ S)
    (hstep : ∀ x ∈ A, G.neighbors x ⊆ B)
    (hinner : ∀ x ∈ S, x ∉ F → G.neighbors x ⊆ S)
    {o x y : V} {r s e : ℝ} (hA : A ⊆ G.ball o r) (hB : B ⊆ G.ball o (r+1))
    {u : ℤ → V → ℝ} (hu : G.LocalSolution o r s e u)
    {t₀ : ℤ} {n m : ℕ} (ht : s ≤ (t₀ : ℝ)) (he : (t₀ : ℝ)+m ≤ e)
    (hnm : n ≤ m) (hx : x ∈ S) (hy : y ∈ B) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ z ∈ S, G.killed A n x z ≤ C * G.killed A m y z)
    (hb : ∀ t < n, ∀ z ∈ F,
      G.killed A (n-(t+1)) x z ≤ C * G.killed A (m-(t+1)) y z) :
    u (t₀+n) x ≤ C * u (t₀+m) y := by
  let v : ℕ → V → ℝ := fun k z ↦ u (t₀+k) z
  have hv : ∀ k ≤ m, ∀ z ∈ B, 0 ≤ v k z := by
    intro k hk z hz
    apply hu.1 (t₀+k) z _ _ (hB hz)
    · push_cast; exact ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg k))
    · have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
      push_cast
      linarith
  have hvEq : ∀ k < m, ∀ z ∈ A,
      v (k+1) z = ∑ w ∈ G.neighbors z, G.transition z w * v k w := by
    intro k hk z hz
    have he' : (((t₀+(k:ℤ))+1 : ℤ) : ℝ) ≤ e := by
      push_cast
      have hh : (k : ℝ)+1 ≤ m := by exact_mod_cast hk
      linarith
    simpa [v, Nat.cast_add, add_assoc] using
      h.local_solution_transition hu
        (show s ≤ ((t₀+(k:ℤ) : ℤ) : ℝ) by
          push_cast; exact ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg k)))
        he' (hA hz)
  have hSB : S ⊆ B := hSA.trans hAB
  have hFB : F ⊆ B := hFS.trans hSB
  have hvn := G.filledEvolution_eq hSA hinner hvEq n hnm x hx
  have hvm := (G.filledEvolution_bounds hSB hFB hstep hv hvEq m le_rfl).2 y hy
  calc
    u (t₀+n) x = G.filledEvolution A S F v n x := hvn.symm
    _ ≤ C * G.filledEvolution A S F v m y :=
      G.filledEvolution_comparison A S F v hC hnm
        (fun z hz ↦ hv 0 (Nat.zero_le m) z (hSB hz))
        (fun k hk z _ ↦ G.boundaryDefect_nonneg hSB (hFS.trans hSA) hFB hstep hv hvEq hk z)
        hi hb
    _ ≤ C * u (t₀+m) y := mul_le_mul_of_nonneg_left hvm hC

/-- Specialization to two concentric balls. The source boundary is the inner
sphere, strictly inside the outer killing domain. -/
theorem localSolution_le_ball_killed_comparison
    {o x y : V} {R M n m : ℕ} (hMR : M < R)
    {r s e : ℝ} (hRr : (R : ℝ) ≤ r) {u : ℤ → V → ℝ}
    (hu : G.LocalSolution o r s e u) {t₀ : ℤ}
    (ht : s ≤ (t₀ : ℝ)) (he : (t₀ : ℝ)+m ≤ e) (hnm : n ≤ m)
    (hx : x ∈ G.ball o M) (hy : y ∈ G.ball o R) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ z ∈ G.ball o M,
      G.killed (G.ballInterior o R) n x z ≤ C * G.killed (G.ballInterior o R) m y z)
    (hb : ∀ t < n, ∀ z ∈ G.ball o M, G.distance o z = M →
      G.killed (G.ballInterior o R) (n-(t+1)) x z ≤
        C * G.killed (G.ballInterior o R) (m-(t+1)) y z) :
    u (t₀+n) x ≤ C * u (t₀+m) y := by
  have hAB : G.ballInterior o R ⊆ G.ball o R := Finset.filter_subset _ _
  apply h.localSolution_le_of_killed_comparison
    (G.ball_subset_interior (by exact_mod_cast hMR)) hAB
    (show G.ball o M \ G.ballInterior o M ⊆ G.ball o M from Finset.sdiff_subset)
    (fun _ hx _ hz ↦ G.interior_neighbor hx hz) _
    (hAB.trans (G.ball_mono hRr)) (G.ball_mono (by linarith : (R : ℝ) ≤ r+1))
    hu ht he hnm hx hy hC hi
  · intro t ht z hz
    exact hb t ht z (Finset.mem_sdiff.mp hz).1
      (G.boundary_distance (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
  · intro z hz hf w hw
    have hi : z ∈ G.ballInterior o M := by
      by_contra hn
      exact hf (Finset.mem_sdiff.mpr ⟨hz, hn⟩)
    exact G.interior_neighbor hi hw

/-- Every bounded spatial scale is handled without Gaussian bounds, including
nonintegral starting times and the equality case of the reachability condition. -/
theorem phi_bounded_radius (hα : 0 < α) {a : CylinderRatios} (ha : a.Valid)
    {R : ℝ} {N : ℕ} (hN : a.t₄ * R^2 ≤ N)
    {o xEarly xLate : V} {r s : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {u : ℤ → V → ℝ} (hu : G.LocalSolution o r s (s+a.t₄*r^2) u)
    {tEarly tLate : ℤ}
    (ht : s+a.t₁*r^2 ≤ (tEarly : ℝ)) (hb : (tLate : ℝ) ≤ s+a.t₄*r^2)
    (hx : xEarly ∈ G.ball o (a.θ*r)) (hy : xLate ∈ G.ball o (a.θ*r))
    (hgap : (G.distance xEarly xLate : ℤ) ≤ tLate-tEarly) :
    u tEarly xEarly ≤ (α^N)⁻¹ * u tLate xLate := by
  have ht1 := ha.2.2.1
  have ht4 : 0 < a.t₄ := by
    have h12 := ha.2.2.2.1
    have h23 := ha.2.2.2.2.1
    have h34 := ha.2.2.2.2.2
    linarith
  have hhalf : a.θ*r ≤ r/2 := by nlinarith [ha.2.1]
  apply h.local_harnack hα hu (by nlinarith [sq_nonneg r]) hb
    (G.ball_mono hhalf hy) (G.ball_mono hhalf hx)
  · simpa only [DelmotteGraph.distance, G.graph.dist_comm (u := xLate) (v := xEarly)] using hgap
  · have hs : r^2 ≤ R^2 := pow_le_pow_left₀ hr.le hrR 2
    have hh := mul_le_mul_of_nonneg_left hs ht4.le
    have hh' : (tLate : ℝ) - tEarly ≤ N := by nlinarith [sq_nonneg r]
    exact_mod_cast hh'

end InfiniteGraphHyp

/-- Gaussian lower bounds supply the later kernel comparison uniformly in the
graph. The two early-time density upper bounds are explicit remaining inputs;
this declaration does not assert the full Gaussian-to-PHI implication. -/
theorem local_comparison_of_gaussian (D P α cl Cl Cr cr : ℝ)
    (hD : 0 < D) (hcl : 0 < cl) (hCl : 0 < Cl) (hCr : 0 < Cr) (hcr : 0 < cr) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 0 < c ∧
      ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
        Gaussian G cl Cl Cr cr → ∀ (o x y : V) (R M n m : ℕ),
          0 < R → M < R → (M : ℝ) ≤ 2*ε*R → n ≤ m →
          (ε*R)^2 ≤ (m-n : ℕ) → (m : ℝ) ≤ (2*ε*R)^2 →
          x ∈ G.ball o M → y ∈ G.ball o (ε*R) → G.distance y x ≤ m-n →
          ∀ (L r s e : ℝ) (u : ℤ → V → ℝ) (t₀ : ℤ), 0 ≤ L →
          (R : ℝ) ≤ r → G.LocalSolution o r s e u →
          s ≤ (t₀ : ℝ) → (t₀ : ℝ)+m ≤ e →
          (∀ z ∈ G.ball o M,
            G.power n x z ≤ L * G.mass z / G.volume o (2*ε*R)) →
          (∀ t < n, ∀ z ∈ G.ball o M, G.distance o z = M →
            G.power (n-(t+1)) x z ≤ L * G.mass z / G.volume o (2*ε*R)) →
          u (t₀+n) x ≤ (L/c) * u (t₀+m) y := by
  obtain ⟨ε, c, hε, hε', hc, hlower⟩ :=
    killed_lower_of_gaussian D P α cl Cl Cr cr hD hcl hCl hCr hcr
  refine ⟨ε, c, hε, hε', hc, ?_⟩
  intro V G h hg o x y R M n m hR hMR hM hnm hlo hhi hx hy hgap
    L r s e u t₀ hL hRr hu ht he hi hb
  have hC : 0 ≤ L/c := div_nonneg hL hc.le
  have hv := G.volume_pos (by positivity : 0 ≤ 2*ε*R) (h.loops o).1
  have hcomp {i j : ℕ} {z : V} (hij : i ≤ j) (hgap' : G.distance y x ≤ j-i)
      (hjlo : (ε*R)^2 ≤ (j : ℝ)) (hjhi : (j : ℝ) ≤ (2*ε*R)^2)
      (hz : z ∈ G.ball o M)
      (hupper : G.power i x z ≤ L * G.mass z / G.volume o (2*ε*R)) :
      G.killed (G.ballInterior o R) i x z ≤ (L/c) * G.killed (G.ballInterior o R) j y z := by
    apply G.killed_comparison_of_reachable hC hij hgap'
    intro hreach
    have hl := hlower V G h hg o y z R j hR hjlo hjhi hy (G.ball_mono hM hz) hreach
    calc
      _ ≤ L * G.mass z / G.volume o (2*ε*R) :=
        (G.killed_le_power _ i x z).trans hupper
      _ = (L/c) * (c * G.mass z / G.volume o (2*ε*R)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hC
  have hyR : y ∈ G.ball o R := G.ball_mono (by
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith : ε*(R : ℝ) ≤ R) hy
  apply h.localSolution_le_ball_killed_comparison hMR hRr hu ht he hnm hx hyR hC
  · intro z hz
    apply hcomp hnm hgap _ hhi hz (hi z hz)
    exact hlo.trans (Nat.cast_le.mpr (Nat.sub_le m n))
  · intro t ht' z hz hboundary
    apply hcomp (by omega) (by omega) _ _ hz (hb t ht' z hz hboundary)
    · exact hlo.trans (Nat.cast_le.mpr (by omega : m-n ≤ m-(t+1)))
    · exact (Nat.cast_le.mpr (Nat.sub_le m (t+1))).trans hhi

/-- Fixed-proportion local comparison with no density estimate left as an
input. The integer inner radius may be any `M` between `εR/2` and `εR`.
Constants are chosen before the graph and all cylinder data. -/
theorem fixed_local_comparison_of_gaussian (D P α cl Cl Cr cr : ℝ)
    (hD : 0 < D) (hcl : 0 < cl) (hCl : 0 < Cl) (hCr : 0 < Cr) (hcr : 0 < cr) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 0 < C ∧
      ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
        Gaussian G cl Cl Cr cr → ∀ (o x y : V) (R M n m : ℕ),
          1 ≤ ε*R → ε*R/2 ≤ (M : ℝ) → (M : ℝ) ≤ ε*R → n ≤ m →
          (ε*R)^2 ≤ (n : ℝ) → (ε*R)^2 ≤ (m-n : ℕ) → (m : ℝ) ≤ (2*ε*R)^2 →
          x ∈ G.ball o (ε*R/8) → y ∈ G.ball o (ε*R/8) →
          ∀ (r s e : ℝ) (u : ℤ → V → ℝ) (t₀ : ℤ),
          (R : ℝ) ≤ r → G.LocalSolution o r s e u →
          s ≤ (t₀ : ℝ) → (t₀ : ℝ)+m ≤ e →
          u (t₀+n) x ≤ C * u (t₀+m) y := by
  obtain ⟨ε, c, hε, hε', hc, hlocal⟩ :=
    local_comparison_of_gaussian D P α cl Cl Cr cr hD hcl hCl hCr hcr
  obtain ⟨j, _, hj⟩ := exists_nat_pow_near (le_max_left 1 D) (by norm_num : (1 : ℝ) < 2)
  let ν := j+1
  have hν : D ≤ (2 : ℝ)^ν := (le_max_right 1 D).trans hj.le
  let b := Cr*6^ν*(ν.factorial : ℝ)/(cr/4)^ν
  let L := Cr*D^5 + b*D^4
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨ε, L/c, hε, hε', div_pos hL hc, ?_⟩
  intro V G h hg o x y R M n m ha hMlo hMhi hnm hnlo hmlo hmhi hx hy
    r s e u t₀ hRr hu ht he
  have hR : 0 < R := by
    by_contra hh
    have : R = 0 := by omega
    simp [this] at ha
    linarith
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hMR : M < R := by
    have : (M : ℝ) < R := by nlinarith
    exact_mod_cast this
  have hM2 : (M : ℝ) ≤ 2*ε*R := by nlinarith
  have hxo := G.mem_ball.mp hx
  have hyo := G.mem_ball.mp hy
  have hxM : x ∈ G.ball o M := G.ball_mono (by linarith) hx
  have hyε : y ∈ G.ball o (ε*R) := G.ball_mono (by linarith) hy
  have hgap : G.distance y x ≤ m-n := by
    have htri : (G.distance y x : ℝ) ≤ G.distance o y + G.distance o x := by
      have hh := G.connected_graph.dist_triangle (u := y) (v := o) (w := x)
      simpa only [DelmotteGraph.distance, G.graph.dist_comm (u := y) (v := o), Nat.cast_add]
        using (show (G.distance y x : ℝ) ≤ G.distance y o + G.distance o x by exact_mod_cast hh)
    have : (G.distance y x : ℝ) ≤ (m-n : ℕ) := by nlinarith
    exact_mod_cast this
  apply hlocal V G h hg o x y R M n m hR hMR hM2 hnm hmlo hmhi hxM hyε hgap
    L r s e u t₀ hL.le hRr hu ht he
  · intro z hz
    have hn : 0 < n := by
      have : (0 : ℝ) < n := by nlinarith
      exact_mod_cast this
    have hs : ε*R ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hnlo
    have hxo' : (G.distance x o : ℝ) ≤ ε*R/8 := by
      simpa only [DelmotteGraph.distance, G.graph.dist_comm (u := x) (v := o)] using hxo
    have hup := h.gaussian_density_upper hD.le hCr.le hcr.le hg hn
      (show 0 ≤ 2*ε*R by positivity) (k := 5) (o := o) (x := x) (z := z)
      (by norm_num; nlinarith)
    apply hup.trans
    apply div_le_div_of_nonneg_right _ (G.volume_nonneg _ _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hb (by positivity)))
      (G.mass_nonneg z)
  · intro t ht' z hz hboundary
    have hh := h.gaussian_boundary_upper_all_times hD hCr hcr hg hν
      (show 0 < ε*(R : ℝ) by positivity) hMlo hx hboundary (n-(t+1))
    simpa only [L, b, mul_assoc] using hh

end BirkhoffMix
