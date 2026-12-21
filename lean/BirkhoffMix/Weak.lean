module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Integral.Prod
public import BirkhoffMix.Compact
public import BirkhoffMix.Energy
public import BirkhoffMix.Lattice

@[expose] public section
noncomputable section
namespace BirkhoffMix.WalkWeak
open Energy Finset Filter MeasureTheory
open scoped Classical Topology RealInnerProductSpace
variable {k n : ℕ}

def mesh (n : ℕ) := ((n : ℝ)^2)⁻¹
def orbit (f : Table k n → ℝ) (j : ℕ) := (K k n ^ j).mulVec f
def form (u v : Table k n → ℝ) := p k * ∑ g : Rectangle k, pairing (diff g u) (diff g v)

@[simp] theorem orbit_zero (f : Table k n → ℝ) : orbit f 0 = f := by simp [orbit]
theorem orbit_succ (f : Table k n → ℝ) (j : ℕ) :
    orbit f (j+1) = (K k n).mulVec (orbit f j) := by
  rw [orbit, pow_succ', ← Matrix.mulVec_mulVec, orbit]

theorem pair_comm (f h : Table k n → ℝ) : pairing f h = pairing h f := by
  unfold pairing
  exact sum_congr rfl fun x _ => by ring

theorem pair_sub (f g h : Table k n → ℝ) : pairing f (g-h) = pairing f g - pairing f h := by
  simp [pairing, mul_sub, sum_sub_distrib]

theorem one_step (hn : 0 < n) (u φ : Table k n → ℝ) :
    pairing ((K k n).mulVec u - u) φ = -mesh n * form u φ := by
  have he := dirichlet k n φ u
  rw [pair_sub] at he
  simp_rw [pair_comm (diff _ φ)] at he
  rw [pair_comm, pair_sub, mesh, form, ← he]
  field_simp
  ring

def timeSum (f : Table k n → ℝ) (φ : ℕ → Table k n → ℝ) (m : ℕ) :=
  ∑ j ∈ range (m-1), pairing (orbit f (j+1)) (φ (j+1) - φ j)

def energySum (f : Table k n → ℝ) (φ : ℕ → Table k n → ℝ) (m : ℕ) :=
  mesh n * ∑ j ∈ range m, form (orbit f j) (φ j)

/-- The final test is sampled one mesh point before the final state. -/
theorem summation_by_parts (hn : 0 < n) (f : Table k n → ℝ)
    (φ : ℕ → Table k n → ℝ) {m : ℕ} (hm : 0 < m) :
    pairing (orbit f m) (φ (m-1)) - timeSum f φ m + energySum f φ m = pairing f (φ 0) := by
  cases m with
  | zero => omega
  | succ l =>
    clear hm
    induction l with
    | zero =>
      have h := one_step hn f (φ 0)
      rw [pair_comm, pair_sub, pair_comm (φ 0), pair_comm (φ 0)] at h
      simp only [timeSum, energySum, Nat.sub_self, sum_range_zero, Nat.zero_add, sum_range_one,
        orbit_succ, orbit_zero]
      linarith
    | succ l ih =>
      have h := one_step hn (orbit f (l+1)) (φ (l+1))
      rw [← orbit_succ, pair_comm, pair_sub, pair_comm (φ _), pair_comm (φ _)] at h
      simp only [timeSum, energySum, Nat.add_sub_cancel] at ih ⊢
      rw [sum_range_succ, sum_range_succ (n := l+1), pair_sub]
      linarith

theorem initial (hk : 2 ≤ k) {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (f φ : E k → ℝ) (hf : Continuous f) (hp : Continuous φ) :
    Tendsto (fun i => pairing (fun x : Table k (N i) => f (embed x)) (fun x => φ (embed x)))
      atTop (𝓝 (∫ x, f x * φ x ∂bodyUniform k 1)) := by
  have ht := (weakUniform (by omega : 1 ≤ k) (fun x => f x * φ x) (hf.mul hp)).comp h.margins
  simpa only [Function.comp_def, pairing, uniformMass, mul_assoc, ← mul_sum, div_eq_inv_mul] using ht

set_option backward.isDefEq.respectTransparency false in
theorem frame_pair (hk : 2 ≤ k) (u v : V k) :
    p k * ∑ g : Rectangle k, ⟪u, direction g⟫ * ⟪v, direction g⟫ =
      (d k : ℝ)⁻¹ * ⟪u,v⟫ := by
  have h := congrArg (fun w => ⟪v,w⟫) (frame hk u)
  simp only [real_inner_smul_right, inner_sum] at h
  rw [real_inner_comm u v] at h
  exact h

private theorem mass_nonneg (x : Table k n) : 0 ≤ uniformMass x := by
  unfold uniformMass
  positivity

/-- Center the row at (2K-I)f. Its diagonal atom pays for half of the squared
distance from f, including at vertices with rejected proposals. -/
theorem row_energy (hk : 2 ≤ k) (f : Table k n → ℝ) (x : Table k n) :
    ((K k n).mulVec f x)^2 ≤ f x * (K k n).mulVec f x +
      ((∑ y, K k n x y * (f y)^2) - (f x)^2) / 2 := by
  let v := (K k n).mulVec f x
  let z := 2 * v - f x
  have h : 1/2 * (f x - z)^2 ≤ ∑ y, K k n x y * (f y - z)^2 :=
    (mul_le_mul_of_nonneg_right (K_halfLazy hk n x) (sq_nonneg _)).trans
      (single_le_sum (f := fun y => K k n x y * (f y - z)^2)
        (fun y _ => mul_nonneg (K_nonneg hk x y) (sq_nonneg _)) (mem_univ x))
  have e (y : Table k n) : K k n x y * (f y - z)^2 =
      K k n x y * (f y)^2 - 2 * z * (K k n x y * f y) + K k n x y * z^2 := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, K_sum] at h
  change 1/2 * (f x - z)^2 ≤ (∑ y, K k n x y * (f y)^2) - 2*z*v + 1*z^2 at h
  unfold z v at h
  linarith

theorem dissipation (hk : 2 ≤ k) (hn : 0 < n) (f : Table k n → ℝ) :
    mesh n * form f f ≤ pairing f f - pairing ((K k n).mulVec f) ((K k n).mulVec f) := by
  have h := one_step hn f f
  rw [pair_comm, pair_sub] at h
  have he : pairing ((K k n).mulVec f) ((K k n).mulVec f) ≤ pairing f ((K k n).mulVec f) := by
    have hm : ∑ x, uniformMass x * (∑ y, K k n x y * (f y)^2) =
        ∑ x, uniformMass x * (f x)^2 := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul, K_stationary]
    have hs := sum_le_sum (s := univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (row_energy hk f x) (mass_nonneg x))
    simp only [mul_add, ← mul_div_assoc, mul_sub, sum_add_distrib, ← sum_div,
      sum_sub_distrib, hm, sub_self, zero_div, add_zero] at hs
    simpa only [pairing, mul_assoc, sq] using hs
  linarith

theorem spacetime_energy (hk : 2 ≤ k) (hn : 0 < n) (f : Table k n → ℝ) (m : ℕ) :
    energySum f (orbit f) m ≤ pairing f f := by
  have hs := sum_le_sum (s := range m) (fun j _ => dissipation hk hn (orbit f j))
  simp only [← orbit_succ, ← mul_sum] at hs
  have he := sum_range_sub' (fun j => pairing (orbit f j) (orbit f j)) m
  have hp : 0 ≤ pairing (orbit f m) (orbit f m) :=
    sum_nonneg fun x _ => by rw [mul_assoc]; exact mul_nonneg (mass_nonneg x) (mul_self_nonneg _)
  rw [he, orbit_zero] at hs
  exact hs.trans (sub_le_self _ hp)

theorem orbit_bound (hk : 2 ≤ k) {B : ℝ} {f : Table k n → ℝ}
    (hf : ∀ x, |f x| ≤ B) (j : ℕ) (x : Table k n) : |orbit f j x| ≤ B := by
  induction j generalizing x with
  | zero => simpa using hf x
  | succ j ih =>
    rw [orbit_succ, Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ y, |K k n x y * orbit f j y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, K k n x y * B := by
        refine sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (K_nonneg hk x y)]
        exact mul_le_mul_of_nonneg_left (ih y) (K_nonneg hk x y)
      _ = B := by rw [← sum_mul, K_sum, one_mul]

theorem pairing_bound {B C : ℝ} {f g : Table k n → ℝ}
    (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ C) : |pairing f g| ≤ B*C := by
  unfold pairing
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : Table k n, uniformMass x * (B*C) := by
      refine sum_le_sum fun x _ => ?_
      rw [mul_assoc, abs_mul, abs_of_nonneg (mass_nonneg x), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))) (mass_nonneg x)
    _ = _ := by rw [← sum_mul, uniform_sum, one_mul]

def steps (T : ℝ) (n : ℕ) := ⌊T / mesh n⌋₊

theorem mesh_pos (hn : 0 < n) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := by
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop

theorem steps_pos {T : ℝ} (hT : 0 < T) : ∀ᶠ n in atTop, 0 < steps T n := by
  filter_upwards [eventually_gt_atTop 0, mesh_zero.eventually (gt_mem_nhds hT)] with n hn h
  exact Nat.floor_pos.mpr ((one_le_div (mesh_pos hn)).mpr h.le)

theorem terminal_mesh {T : ℝ} (hT : 0 < T) (hn : 0 < n) :
    |((steps T n - 1 : ℕ) : ℝ) * mesh n - T| ≤ 2 * mesh n := by
  have hp := mesh_pos hn
  have hu : (steps T n : ℝ) * mesh n ≤ T :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hT.le hp.le))
  have hl : T < ((steps T n : ℝ) + 1) * mesh n :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have ha : ((steps T n - 1 : ℕ) : ℝ) ≤ (steps T n : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hb : (steps T n : ℝ) ≤ ((steps T n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show steps T n ≤ steps T n - 1 + 1 by omega)
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right ha hp.le, mul_le_mul_of_nonneg_right hb hp.le]

theorem terminal {T B L : ℝ} (hT : 0 < T) (hk : 2 ≤ k) (hL : 0 ≤ L)
    (f : E k → ℝ) (hf : ∀ x ∈ Body k 1, |f x| ≤ B)
    (φ : ℝ → E k → ℝ) (hφ : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Body k 1, |φ t x| ≤ L * |t-T|) :
    Tendsto (fun n => pairing (orbit (fun x : Table k n => f (embed x)) (steps T n))
      (fun x => φ (((steps T n - 1 : ℕ) : ℝ) * mesh n) (embed x))) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => B * (L * (2 * mesh n))) atTop (𝓝 0) := by
    simpa using (((mesh_zero.const_mul 2).const_mul L).const_mul B)
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  have ht : ((steps T n - 1 : ℕ):ℝ) * mesh n ∈ Set.Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (mesh_pos hn).le,
      (le_div_iff₀ (mesh_pos hn)).mp ((show ((steps T n - 1 : ℕ):ℝ) ≤ (steps T n : ℝ)
        by exact_mod_cast Nat.sub_le (steps T n) 1).trans
          (Nat.floor_le (div_nonneg hT.le (mesh_pos hn).le)))⟩
  exact pairing_bound (orbit_bound hk (fun x => hf _ (embed_mem x hn)) _)
    (fun x => (hφ _ ht _ (embed_mem x hn)).trans
      (mul_le_mul_of_nonneg_left (terminal_mesh hT hn) hL))

/-- Interior summation by parts. The two support conditions refer to the test
and its translate only, never to the solution. -/
theorem shift (g : Rectangle k) (u ψ back : Table k n → ℝ)
    (hf : ∀ x, ¬ (∃ y, Edge g x y) → ψ x = 0)
    (hb : ∀ y, ¬ (∃ x, Edge g x y) → back y = 0)
    (he : ∀ x y, Edge g x y → back y = ψ x) :
    pairing (diff g u) ψ = -pairing u (fun x => n * (ψ x - back x)) := by
  let F := fun x y => if Edge g x y then uniformMass x * (n:ℝ) * u y * ψ x else 0
  have row (x) : uniformMass x * diff g u x * ψ x =
      (∑ y, F x y) - uniformMass x * n * u x * ψ x := by
    by_cases h : ∃ y, Edge g x y
    · obtain ⟨y,hy⟩ := h
      rw [diff_edge u hy, sum_eq_single_of_mem y (mem_univ _)]
      · simp only [F, ite_eq_left hy]; ring
      · intro z _ hz
        have hne : ¬ Edge g x z := fun e => hz (Table.ext (e.trans hy.symm))
        simp [F,hne]
    · have hh (y) : ¬ Edge g x y := fun e => h ⟨y,e⟩
      simp [hf x h,F,hh]
  have col (y) : ∑ x, F x y = uniformMass y * n * u y * back y := by
    by_cases h : ∃ x, Edge g x y
    · obtain ⟨x,hx⟩ := h
      rw [sum_eq_single_of_mem x (mem_univ _)]
      · simp [F,hx,he x y hx,uniformMass]
      · intro z _ hz
        have hne : ¬ Edge g z y := fun e => hz (Table.ext
          (add_right_cancel (e.symm.trans hx)))
        simp [F,hne]
    · have hh (x) : ¬ Edge g x y := fun e => h ⟨x,e⟩
      simp [hb y h,F,hh]
  unfold pairing
  simp_rw [row, sum_sub_distrib]
  rw [sum_comm]
  simp_rw [col]
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ => by ring

def tested (u : Table k n → ℝ) (D : Rectangle k → Table k n → ℝ) :=
  p k * ∑ g, pairing (diff g u) (D g)

theorem replace_edge (g : Rectangle k) (u φ D : Table k n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ x y, Edge g x y → |(n:ℝ) * (φ y - φ x) - D x| ≤ ε) :
    |pairing (diff g u) (diff g φ) - pairing (diff g u) D| ≤
      ε * (pairing (diff g u) (diff g u) + 1) := by
  rw [← pair_sub, pairing, pairing, ← uniform_sum k n, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  by_cases h : ∃ y, Edge g x y
  · obtain ⟨y,hy⟩ := h
    rw [Pi.sub_apply, diff_edge φ hy, abs_mul, abs_mul, abs_of_nonneg (mass_nonneg x)]
    have ha : |diff g u x| ≤ diff g u x ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (diff g u x - 1), sq_nonneg (diff g u x + 1)]
    calc
      _ ≤ uniformMass x * (diff g u x ^ 2 + 1) * ε :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (mass_nonneg x)) (he x y hy)
          (abs_nonneg _) (mul_nonneg (mass_nonneg x) (by positivity))
      _ = _ := by ring
  · simp only [diff_missing u h, mul_zero, zero_mul, abs_zero, zero_add]
    exact mul_nonneg hε (mass_nonneg x)

theorem replace_step (hk : 2 ≤ k) (u φ : Table k n → ℝ)
    (D : Rectangle k → Table k n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ g x y, Edge g x y → (|(n:ℝ) * (φ y - φ x) - D g x| ≤ ε)) :
    |form u φ - tested u D| ≤ ε * (form u u + p k * Fintype.card (Rectangle k)) := by
  unfold form tested
  rw [← mul_sub, abs_mul, abs_of_pos (p_pos hk), ← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun g _ => replace_edge g u φ (D g) hε (he g))) (p_pos hk).le).trans
  rw [← mul_sum, sum_add_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact le_of_eq (by ring)

def testedSum (f : Table k n → ℝ) (D : ℕ → Rectangle k → Table k n → ℝ) (m : ℕ) :=
  mesh n * ∑ j ∈ range m, tested (orbit f j) (D j)

theorem replacement (hk : 2 ≤ k) (hn : 0 < n) (f : Table k n → ℝ)
    (φ : ℕ → Table k n → ℝ) (D : ℕ → Rectangle k → Table k n → ℝ)
    (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ j < m, ∀ g x y, Edge g x y → |(n:ℝ) * (φ j y - φ j x) - D j g x| ≤ ε) :
    |energySum f φ m - testedSum f D m| ≤
      ε * (pairing f f + (m:ℝ) * mesh n * (p k * Fintype.card (Rectangle k))) := by
  unfold energySum testedSum
  rw [← mul_sub, abs_mul, abs_of_pos (mesh_pos hn), ← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j hj => replace_step hk (orbit f j) (φ j) (D j) hε
      (he j (mem_range.mp hj)))) (mesh_pos hn).le).trans
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (spacetime_energy hk hn f m) hε
  unfold energySum at h
  linarith

def sample (n : ℕ) (f : E k → ℝ) (x : Table k n) := f (embed x)
def test (n : ℕ) (φ : ℝ → E k → ℝ) (j : ℕ) := sample n (φ (j * mesh n))
def gradientTest (n : ℕ) (G : ℝ → E k → V k) (j : ℕ) (g : Rectangle k) (x : Table k n) :=
  ⟪G (j * mesh n) (embed x), direction g⟫

theorem orbit_density (f : Table k n → ℝ) (m : ℕ) (x : Table k n) :
    orbit f m x = pairing (walkDensity m x) f := by
  unfold orbit pairing
  rw [Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun y _ => ?_
  have hc : (Fintype.card (Table k n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold uniformMass walkDensity
  field_simp

theorem orbit_approx {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (f : E k → ℝ) {a b B ε : ℝ}
    (hf : ∀ x ∈ Body k 1, |f x| ≤ B) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Set.Icc a b, ∀ x : Table k (N i),
      |orbit (sample (N i) f) (steps t (N i)) x -
        pairing (sample (N i) (H t (embed x))) (sample (N i) f)| ≤ B * ε := by
  filter_upwards [h.uniform a b ha ε he, h.margins.eventually (eventually_ge_atTop 1)] with i hi hn
  intro t ht x
  rw [orbit_density, pair_comm, pair_comm (sample _ (H _ _)), ← pair_sub]
  apply pairing_bound (fun y => hf _ (embed_mem y hn))
  intro y
  rw [show steps t (N i) = ⌊(N i : ℝ)^2*t⌋₊ by simp [steps,mesh,mul_comm]]
  exact (hi t ht x y).le

/-- A uniform quadratic Taylor remainder along the rectangle directions. -/
def TaylorBound (T C : ℝ) (φ : ℝ → E k → ℝ) (G : ℝ → E k → V k) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Body k 1, ∀ g : Rectangle k, ∀ r : ℝ, 0 < r →
    x + r • (direction g).val ∈ Body k 1 →
    |φ t (x + r • (direction g).val) - φ t x - r * ⟪G t x, direction g⟫| ≤ C * r^2

theorem valid_error {T C : ℝ} {φ : ℝ → E k → ℝ} {G : ℝ → E k → V k}
    (h : TaylorBound T C φ G) (hn : 0 < n) {j : ℕ} (hj : j < steps T n)
    (g : Rectangle k) (x y : Table k n) (e : Edge g x y) :
    |(n:ℝ) * (test n φ j y - test n φ j x) - gradientTest n G j g x| ≤ C / n := by
  have hp := mesh_pos hn
  have ht : (j:ℝ) * mesh n ≤ T :=
    (le_div_iff₀ hp).mp (Nat.lt_of_lt_floor hj).le
  have hb := h _ ⟨by positivity, ht⟩ _ (embed_mem x hn) g (n:ℝ)⁻¹ (by positivity)
    (by rw [← embed_edge e]; exact embed_mem y hn)
  rw [← embed_edge e] at hb
  have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hh
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0), one_mul] at hh
  unfold gradientTest test sample
  rw [mul_sub]
  apply hh.trans
  exact le_of_eq (by field_simp)

theorem floor_bound {T : ℝ} (hT : 0 < T) (hn : 0 < n) :
    (steps T n : ℝ) * mesh n ≤ T :=
  (le_div_iff₀ (mesh_pos hn)).mp (Nat.floor_le (div_nonneg hT.le (mesh_pos hn).le))

theorem replacement_zero (hk : 2 ≤ k) {T C B : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (f : E k → ℝ) (hf : ∀ x ∈ Body k 1, |f x| ≤ B)
    {φ : ℝ → E k → ℝ} {G : ℝ → E k → V k} (h : TaylorBound T C φ G) :
    Tendsto (fun n => energySum (sample n f) (test n φ) (steps T n) -
      testedSum (sample n f) (gradientTest n G) (steps T n)) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := hz.mul_const (B*B + T * (p k * Fintype.card (Rectangle k)))
  rw [zero_mul] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb (x : Table k n) : |sample n f x| ≤ B := hf _ (embed_mem x hn)
  rw [Real.norm_eq_abs]
  apply (replacement hk hn _ _ _ _ (by positivity : 0 ≤ C / (n:ℝ))
    (fun _ hj => valid_error h hn hj)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans (pairing_bound hb hb))
    (mul_le_mul_of_nonneg_right (floor_bound hT hn)
      (mul_nonneg (p_pos hk).le (Nat.cast_nonneg _)))) (by positivity)

/-- Limit of the combined weak expression, with the directional test gradients
evaluated on the closed body. No convergence of discrete gradients is assumed. -/
theorem weak_sum (hk : 2 ≤ k) {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) {T C B L : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {f : E k → ℝ} (hf : Continuous f) (hb : ∀ x ∈ Body k 1, |f x| ≤ B)
    {φ : ℝ → E k → ℝ} {G : ℝ → E k → V k}
    (hp : Continuous (φ 0)) (hend : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Body k 1, |φ t x| ≤ L * |t-T|)
    (hg : TaylorBound T C φ G) :
    Tendsto (fun i => -timeSum (sample (N i) f) (test (N i) φ) (steps T (N i)) +
      testedSum (sample (N i) f) (gradientTest (N i) G) (steps T (N i))) atTop
      (𝓝 (∫ x, f x * φ 0 x ∂bodyUniform k 1)) := by
  have ht := ((initial hk h f (φ 0) hf hp).sub
    ((terminal hT hk hL f hb φ hend).comp h.margins)).sub
      ((replacement_zero hk hT hC f hb hg).comp h.margins)
  rw [sub_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.margins.eventually (eventually_gt_atTop 0),
    h.margins.eventually (steps_pos hT)] with i hn hm
  have he := summation_by_parts hn (sample (N i) f) (test (N i) φ) hm
  have h0 : test (N i) φ 0 = sample (N i) (φ 0) := by simp [test]
  rw [h0] at he
  change pairing (sample (N i) f) (sample (N i) (φ 0)) -
    pairing (orbit (sample (N i) f) (steps T (N i))) (test (N i) φ (steps T (N i)-1)) -
    (energySum (sample (N i) f) (test (N i) φ) (steps T (N i)) -
      testedSum (sample (N i) f) (gradientTest (N i) G) (steps T (N i))) = _
  linarith

/-- Discrete space-time squared norm of a vector of directional tests. -/
def testNormSq (D : ℕ → Rectangle k → Table k n → ℝ) (m : ℕ) :=
  mesh n * ∑ j ∈ range m, p k * ∑ g, pairing (D j g) (D j g)

private theorem young (a b : Table k n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    2 * r * |pairing a b| ≤ r^2 * pairing a a + pairing b b := by
  unfold pairing
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*r)).trans
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (mass_nonneg x)]
  have h := mul_nonneg (mass_nonneg x) (sq_nonneg (r * |a x| - |b x|))
  rw [sub_sq, mul_pow, sq_abs, sq_abs] at h
  linarith

theorem functional_bound (hk : 2 ≤ k) (hn : 0 < n) (f : Table k n → ℝ)
    (D : ℕ → Rectangle k → Table k n → ℝ) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    2 * r * |testedSum f D m| ≤ r^2 * pairing f f + testNormSq D m := by
  have hp := p_pos hk
  have hd := mesh_pos hn
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left
    (spacetime_energy hk hn f m) (sq_nonneg r)) (testNormSq D m))
  unfold testedSum energySum testNormSq
  rw [abs_mul, abs_of_pos hd, mul_left_comm, mul_left_comm (r^2), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*r)).trans
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold tested form
  rw [abs_mul, abs_of_pos hp, mul_left_comm, mul_left_comm (r^2), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*r)).trans
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun g _ => young _ _ hr

/-- Optimizing the quadratic bound includes the degenerate zero-norm case. -/
private theorem optimize {x A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ r : ℝ, 0 ≤ r → 2*r*|x| ≤ r^2*A + B) : x^2 ≤ A * B := by
  rcases ha.eq_or_lt with he|hp
  · subst A
    by_cases hx : x = 0
    · simp [hx]
    have hx' := abs_pos.mpr hx
    have hu := h ((B+1)/|x|) (by positivity)
    rw [mul_assoc, div_mul_cancel₀ _ hx'.ne'] at hu
    linarith
  · have hu := h (|x|/A) (by positivity)
    field_simp at hu
    nlinarith [sq_abs x]

theorem functional_sq (hk : 2 ≤ k) (hn : 0 < n) (f : Table k n → ℝ)
    (D : ℕ → Rectangle k → Table k n → ℝ) (m : ℕ) :
    (testedSum f D m)^2 ≤ pairing f f * testNormSq D m := by
  have hy := fun {r : ℝ} (hr : 0 ≤ r) => functional_bound hk hn f D m hr
  refine optimize ?_ ?_ (fun _ hr => hy hr)
  · exact sum_nonneg fun x _ => by rw [mul_assoc]; exact mul_nonneg (mass_nonneg x) (mul_self_nonneg _)
  · simpa using hy (r := 0) le_rfl

/-- Tests supported in shrinking time intervals or boundary strips disappear
as soon as their own discrete squared norms vanish. -/
theorem negligible (hk : 2 ≤ k) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (m : ℕ → ℕ) (f : ∀ i, Table k (N i) → ℝ)
    (D : ∀ i, ℕ → Rectangle k → Table k (N i) → ℝ)
    {B : ℝ} (hf : ∀ᶠ i in atTop, pairing (f i) (f i) ≤ B)
    (hd : Tendsto (fun i => testNormSq (D i) (m i)) atTop (𝓝 0)) :
    Tendsto (fun i => testedSum (f i) (D i) (m i)) atTop (𝓝 0) := by
  have hu := (hd.const_mul B).sqrt
  rw [mul_zero, Real.sqrt_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hf, hN.eventually (eventually_gt_atTop 0)] with i hi hn
  have h0 : 0 ≤ testNormSq (D i) (m i) := by
    simpa using functional_bound hk hn (f i) (D i) (m i) (r := 0) le_rfl
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((functional_sq hk hn (f i) (D i) (m i)).trans
    (mul_le_mul_of_nonneg_right hi h0))

/-- The right endpoint of each backward difference is also the time of u. -/
def timeSample (f : Table k n → ℝ) (q : ℕ → Table k n → ℝ) (l : ℕ) :=
  mesh n * ∑ j ∈ range l, pairing (orbit f (j+1)) (q (j+1))

theorem time_prefix (hk : 2 ≤ k) (hn : 0 < n) {f : Table k n → ℝ}
    {q : ℕ → Table k n → ℝ} {B C : ℝ} (hf : ∀ x, |f x| ≤ B)
    (l : ℕ) (hq : ∀ j < l, ∀ x, |q (j+1) x| ≤ C) :
    |timeSample f q l| ≤ (l:ℝ) * mesh n * (B*C) := by
  rw [timeSample, abs_mul, abs_of_pos (mesh_pos hn)]
  have hs := (abs_sum_le_sum_abs (fun j => pairing (orbit f (j+1)) (q (j+1))) (range l)).trans
    (sum_le_sum fun j hj => pairing_bound (orbit_bound hk hf _) (hq j (mem_range.mp hj)))
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (mesh_pos hn).le).trans_eq (by ring)

theorem time_shift (hk : 2 ≤ k) {f : Table k n → ℝ}
    {φ q : ℕ → Table k n → ℝ} {B C : ℝ} (hf : ∀ x, |f x| ≤ B) (m : ℕ)
    (h : ∀ j < m-1, ∀ x, |φ (j+1) x - φ j x - mesh n * q (j+1) x| ≤ C * mesh n ^ 2) :
    |timeSum f φ m - timeSample f q (m-1)| ≤ ((m-1 : ℕ):ℝ) * (B * (C * mesh n ^ 2)) := by
  unfold timeSum timeSample
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _j ∈ range (m-1), B * (C * mesh n ^ 2))
  swap
  · simp only [sum_const, card_range, nsmul_eq_mul, le_refl]
  refine sum_le_sum fun j hj => ?_
  have he : mesh n * pairing (orbit f (j+1)) (q (j+1)) =
      pairing (orbit f (j+1)) (fun x => mesh n * q (j+1) x) := by
    unfold pairing
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [he, ← pair_sub]
  exact pairing_bound (orbit_bound hk hf _) (h j (mem_range.mp hj))

open scoped ENNReal
open WalkCompact

/-- Probability law of an embedded uniform table. -/
def grid (k n : ℕ) : ProbabilityMeasure (E k) :=
  ⟨(Fintype.card (Table k n) : ℝ≥0∞)⁻¹ •
    ∑ x : Table k n, Measure.dirac (embed x), by
    constructor
    simp [ENNReal.inv_mul_cancel, Fintype.card_ne_zero]⟩

theorem grid_integral (g : E k → ℝ) (n : ℕ) :
    (∫ x, g x ∂(grid k n : Measure (E k))) =
      (∑ x : Table k n, g (embed x)) / Fintype.card (Table k n) := by
  unfold grid
  simp only [ProbabilityMeasure.coe_mk, integral_smul_measure,
    integral_finsetSum_measure (μ := fun x : Table k n => Measure.dirac (embed x)) (f := g) (fun _ _ => integrable_dirac (by simp)), integral_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

def law (hk : 2 ≤ k) : ProbabilityMeasure (E k) :=
  ⟨bodyUniform k 1, bodyUniform_prob (by omega) (by norm_num)⟩

theorem grid_limit (hk : 2 ≤ k) : Tendsto (grid k) atTop (𝓝 (law hk)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp_rw [grid_integral]
  exact weakUniform (by omega) g g.continuous

def timeLaw (t : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac t, inferInstance⟩

theorem time_law_limit {s : ℕ → ℝ} {t : ℝ} (h : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun i => timeLaw (s i)) atTop (𝓝 (timeLaw t)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simpa [timeLaw, Function.comp_def] using g.continuous.continuousAt.tendsto.comp h

private theorem triple (t : ℝ) (μ : ProbabilityMeasure (E k))
    (g : BoundedContinuousFunction (Space k) ℝ) :
    (∫ p, g p ∂((timeLaw t).prod (μ.prod μ) : Measure (Space k))) =
      ∫ x, ∫ y, g (t,x,y) ∂(μ : Measure (E k)) ∂(μ : Measure (E k)) := by
  rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod,
    integral_prod _ (g.integrable _)]
  change (∫ s, _ ∂Measure.dirac t) = _
  rw [integral_dirac]
  apply integral_prod
  exact (g.compContinuous ⟨fun p => (t,p), continuous_const.prodMk continuous_id⟩).integrable _

theorem triple_limit (hk : 2 ≤ k) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {s : ℕ → ℝ} {t : ℝ} (hs : Tendsto s atTop (𝓝 t))
    (g : BoundedContinuousFunction (Space k) ℝ) :
    Tendsto (fun i =>
      (∑ x : Table k (N i), (∑ y : Table k (N i), g (s i,embed x,embed y)) /
        Fintype.card (Table k (N i))) / Fintype.card (Table k (N i))) atTop
      (𝓝 (∫ x, ∫ y, g (t,x,y) ∂bodyUniform k 1 ∂bodyUniform k 1)) := by
  have h := (grid_limit hk).comp hN
  have h2 := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (h.prodMk_nhds h)
  have h3 := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((time_law_limit hs).prodMk_nhds h2)
  have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h3 g
  simp only [Function.comp_def, triple, grid_integral] at he
  exact he

private theorem body_ae (hk : 2 ≤ k) : ∀ᵐ x ∂bodyUniform k 1, x ∈ Body k 1 := by
  rw [← bodyUniform_support (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)]
  exact Measure.support_mem_ae

private theorem extension (g : Space k → ℝ) {a b : ℝ} (hg : ContinuousOn g (slab k a b)) :
    ∃ G : BoundedContinuousFunction (Space k) ℝ, ∀ p ∈ slab k a b, G p = g p := by
  let := isCompact_iff_compactSpace.mp (compact_slab k a b)
  let f : BoundedContinuousFunction (slab k a b) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨G,_,hG⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding
    (compact_slab k a b).isClosed.isClosedEmbedding_subtypeVal
  exact ⟨G,fun p hp => congrFun hG ⟨p,hp⟩⟩

theorem slab_limit (hk : 2 ≤ k) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {s : ℕ → ℝ} {t a b : ℝ} (hs : Tendsto s atTop (𝓝 t))
    (ht : t ∈ Set.Icc a b) (hs' : ∀ᶠ i in atTop, s i ∈ Set.Icc a b)
    (g : Space k → ℝ) (hg : ContinuousOn g (slab k a b)) :
    Tendsto (fun i =>
      (∑ x : Table k (N i), (∑ y : Table k (N i), g (s i,embed x,embed y)) /
        Fintype.card (Table k (N i))) / Fintype.card (Table k (N i))) atTop
      (𝓝 (∫ x, ∫ y, g (t,x,y) ∂bodyUniform k 1 ∂bodyUniform k 1)) := by
  obtain ⟨G,he⟩ := extension g hg
  have h := triple_limit hk hN hs G
  have hi : (∫ x, ∫ y, G (t,x,y) ∂bodyUniform k 1 ∂bodyUniform k 1) =
      ∫ x, ∫ y, g (t,x,y) ∂bodyUniform k 1 ∂bodyUniform k 1 := by
    apply integral_congr_ae
    filter_upwards [body_ae hk] with x hx
    apply integral_congr_ae
    filter_upwards [body_ae hk] with y hy
    exact he _ ⟨ht,hx,hy⟩
  rw [hi] at h
  refine h.congr' ?_
  filter_upwards [hs', hN.eventually (eventually_ge_atTop 1)] with i hi hn
  simp only [fun x y : Table k (N i) => he (s i,embed x,embed y)
    ⟨hi,embed_mem x hn,embed_mem y hn⟩]

def solution (H : ℝ → E k → E k → ℝ) (f : E k → ℝ) (t : ℝ) (x : E k) :=
  ∫ y, H t x y * f y ∂bodyUniform k 1

def limitPair (H : ℝ → E k → E k → ℝ) (f : E k → ℝ) (q : ℝ → E k → ℝ) (t : ℝ) :=
  ∫ x, solution H f t x * q t x ∂bodyUniform k 1

def gridPair (n : ℕ) (H : ℝ → E k → E k → ℝ) (f : E k → ℝ) (q : ℝ → E k → ℝ) (t : ℝ) :=
  pairing (fun x => pairing (sample n (H t (embed x))) (sample n f)) (sample n (q t))

theorem gridPair_limit (hk : 2 ≤ k) {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) {s : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    {f : E k → ℝ} (hf : Continuous f) {q : ℝ → E k → ℝ} (hq : Continuous (Function.uncurry q)) :
    Tendsto (fun i => gridPair (N i) H f q (s i)) atTop (𝓝 (limitPair H f q t)) := by
  let g := fun p : Space k => H p.1 p.2.1 p.2.2 * f p.2.2 * q p.1 p.2.1
  have hg : ContinuousOn g (slab k (t/2) (t+1)) :=
    ((h.continuous.mono (fun _ (hp : _ ∈ slab k (t/2) (t+1)) => ⟨(half_pos ht).trans_le hp.1.1,hp.2⟩)).mul
      (hf.comp continuous_snd.snd).continuousOn).mul
        (hq.comp (continuous_fst.prodMk continuous_snd.fst)).continuousOn
  have he := slab_limit hk h.margins hs
    (show t ∈ Set.Icc (t/2) (t+1) from ⟨(half_lt_self ht).le, by linarith⟩)
    (hs.eventually (Icc_mem_nhds (half_lt_self ht) (by linarith))) g hg
  have hi : (∫ x, ∫ y, g (t,x,y) ∂bodyUniform k 1 ∂bodyUniform k 1) = limitPair H f q t := by
    simp only [g, limitPair, solution, integral_mul_const]
  rw [hi] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  simp only [gridPair, pairing, uniformMass, sample, g, div_eq_inv_mul, mul_assoc,
    sum_mul, ← mul_sum]

def discretePair (n : ℕ) (f : E k → ℝ) (q : ℝ → E k → ℝ) (t : ℝ) :=
  pairing (orbit (sample n f) (steps t n)) (sample n (q t))

theorem discretePair_limit (hk : 2 ≤ k) {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) {s : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    {f : E k → ℝ} (hf : Continuous f) {q : ℝ → E k → ℝ} (hq : Continuous (Function.uncurry q)) :
    Tendsto (fun i => discretePair (N i) f q (s i)) atTop (𝓝 (limitPair H f q t)) := by
  obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (compact_body k 1) :
    IsCompact (Set.Icc (t/2) (t+1) ×ˢ Body k 1)).exists_bound_of_continuousOn hq.continuousOn
  have hb (x) (hx : x ∈ Body k 1) : |f x| ≤ |B| := (hB x hx).trans (le_abs_self _)
  have he : Tendsto (fun i => discretePair (N i) f q (s i) - gridPair (N i) H f q (s i))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (|B| * |C|+1)
    have hd : 0 < δ := by unfold δ; positivity
    filter_upwards [orbit_approx (b := t+1) h f hb (half_pos ht) hd,
      hs.eventually (Icc_mem_nhds (half_lt_self ht) (by linarith : t < t+1)),
      h.margins.eventually (eventually_ge_atTop 1)] with i hi hi' hn
    rw [dist_zero_right, Real.norm_eq_abs, discretePair, gridPair, pair_comm,
      pair_comm (fun x => pairing _ _), ← pair_sub]
    have hc (x : Table k (N i)) : |sample (N i) (q (s i)) x| ≤ |C| :=
      (hC (s i,embed x) ⟨hi',embed_mem x hn⟩).trans (le_abs_self _)
    refine (pairing_bound hc (hi _ hi')).trans_lt ?_
    have he : δ * (|B| * |C| + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  simpa only [zero_add, sub_add_cancel] using he.add (gridPair_limit hk h ht hs hf hq)

def tick (n j : ℕ) : ℝ := j * mesh n

theorem tick_steps (hn : 0 < n) (j : ℕ) : steps (tick n j) n = j := by
  unfold steps tick
  rw [mul_div_cancel_right₀ _ (mesh_pos hn).ne', Nat.floor_natCast]

theorem next_tick {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => tick n (steps t n + 1)) atTop (𝓝 t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ mesh_zero
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h₁ := (le_div_iff₀ (mesh_pos hn)).mp
      (show (steps t n : ℝ) ≤ t / mesh n from Nat.floor_le (div_nonneg ht (mesh_pos hn).le))
    have h₂ : t < ((steps t n : ℝ)+1)*mesh n :=
      (div_lt_iff₀ (mesh_pos hn)).mp (Nat.lt_floor_add_one _)
    simp only [tick, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr h₂)]
    exact (show ((steps t n : ℝ)+1)*mesh n - t ≤ mesh n by linarith)

open Set

def cells (n j : ℕ) := Ico (tick n j) (tick n (j+1))

def staircase (n l : ℕ) (v : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ range l, (cells n j).indicator (fun _ => v (j+1)) t

theorem staircase_meas (n l : ℕ) (v : ℕ → ℝ) : Measurable (staircase n l v) := by
  unfold staircase
  exact Finset.measurable_fun_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ico)

theorem staircase_eq (hn : 0 < n) (l : ℕ) (v : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    staircase n l v t = if steps t n < l then v (steps t n + 1) else 0 := by
  have hm (j : ℕ) : t ∈ cells n j ↔ steps t n = j := by
    simp only [cells, Set.mem_Ico, tick, Nat.cast_add, Nat.cast_one, steps,
      Nat.floor_eq_iff (div_nonneg ht (mesh_pos hn).le), le_div_iff₀ (mesh_pos hn),
      div_lt_iff₀ (mesh_pos hn)]
  simp only [staircase, Set.indicator, hm, Finset.sum_ite_eq, Finset.mem_range]

theorem staircase_integral (hn : 0 < n) {l : ℕ} {T : ℝ} (hl : tick n l ≤ T) (v : ℕ → ℝ) :
    (∫ t in Ioo 0 T, staircase n l v t) = mesh n * ∑ j ∈ range l, v (j+1) := by
  rw [← integral_Ico_eq_integral_Ioo]
  unfold staircase
  have hi (j : ℕ) : Integrable ((cells n j).indicator (fun _ => v (j+1))) (volume.restrict (Set.Ico 0 T)) :=
    (integrable_const _).indicator measurableSet_Ico
  rw [integral_finsetSum _ (fun j _ => hi j),
    mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hs : cells n j ⊆ Ico 0 T := by
    intro t ht
    have hle : tick n (j+1) ≤ tick n l := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j+1 ≤ l from Finset.mem_range.mp hj)) (mesh_pos hn).le
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) (mesh_pos hn).le).trans ht.1,
      ht.2.trans_le (hle.trans hl)⟩
  rw [integral_indicator (show MeasurableSet (cells n j) from measurableSet_Ico), Measure.restrict_restrict (show MeasurableSet (cells n j) from measurableSet_Ico),
    Set.inter_eq_self_of_subset_left hs, setIntegral_const, cells, Real.volume_real_Ico,
    smul_eq_mul]
  simp only [tick, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left,
    max_eq_left (mesh_pos hn).le]

theorem early_steps {t T : ℝ} (ht : 0 < t) (hlt : t < T) :
    ∀ᶠ n in atTop, steps t n < steps T n - 1 := by
  filter_upwards [eventually_gt_atTop 0, mesh_zero.eventually
    (gt_mem_nhds (by linarith : (0:ℝ) < (T-t)/2))] with n hn h
  by_contra he
  have hle : tick n (steps T n - 1) ≤ tick n (steps t n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt he) (mesh_pos hn).le
  unfold tick at hle
  linarith [(abs_le.mp (terminal_mesh (ht.trans hlt) hn)).1, floor_bound ht hn]

theorem timeSample_limit (hk : 2 ≤ k) {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) {T : ℝ} (hT : 0 < T)
    {f : E k → ℝ} (hf : Continuous f) {q : ℝ → E k → ℝ} (hq : Continuous (Function.uncurry q)) :
    Tendsto (fun i => timeSample (sample (N i) f) (test (N i) q) (steps T (N i) - 1)) atTop
      (𝓝 (∫ t in Set.Ioo 0 T, limitPair H f q t)) := by
  let v := fun n j => pairing (orbit (sample n f) j) (test n q j)
  let F := fun n => staircase n (steps T n - 1) (v n)
  obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (compact_body k 1) :
    IsCompact (Set.Icc 0 T ×ˢ Body k 1)).exists_bound_of_continuousOn hq.continuousOn
  have hm (n : ℕ) (hn : 0 < n) : tick n (steps T n - 1) ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (steps T n) 1 :
      ((steps T n - 1 : ℕ):ℝ) ≤ (steps T n : ℝ)) (mesh_pos hn).le).trans (floor_bound hT hn)
  have he : ∀ᶠ i in atTop, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ‖F (N i) t‖ ≤ |B| * |C| := by
    filter_upwards [h.margins.eventually (eventually_gt_atTop 0)] with i hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show F (N i) t = _ from staircase_eq hn _ (v (N i)) ht.1.le]
    split
    next hj =>
      have hle : tick (N i) (steps t (N i)+1) ≤ tick (N i) (steps T (N i)-1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show steps t (N i)+1 ≤ steps T (N i)-1
          from hj)) (mesh_pos hn).le
      have ht' : tick (N i) (steps t (N i)+1) ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg _) (mesh_pos hn).le, hle.trans (hm _ hn)⟩
      rw [Real.norm_eq_abs]
      exact pairing_bound (orbit_bound hk (fun x => (hB _ (embed_mem x hn)).trans (le_abs_self _)) _)
        (fun x => (hC (_,embed x) ⟨ht',embed_mem x hn⟩).trans (le_abs_self _))
    next => simp; positivity
  have hl : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      Tendsto (fun i => F (N i) t) atTop (𝓝 (limitPair H f q t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hu := discretePair_limit hk h ht.1 ((next_tick ht.1.le).comp h.margins) hf hq
    refine hu.congr' ?_
    filter_upwards [h.margins.eventually (early_steps ht.1 ht.2),
      h.margins.eventually (eventually_gt_atTop 0)] with i hi hn
    simp only [F, staircase_eq hn _ _ ht.1.le, ite_eq_left hi, Function.comp_def,
      discretePair, tick_steps hn]
    rfl
  have hi := tendsto_integral_filter_of_dominated_convergence
    (F := fun i => F (N i)) (fun _ => |B| * |C|)
    (Eventually.of_forall fun i => (staircase_meas _ _ _).aestronglyMeasurable)
    he (integrable_const _) hl
  refine hi.congr' ?_
  filter_upwards [h.margins.eventually (eventually_gt_atTop 0)] with i hn
  exact staircase_integral hn (hm _ hn) (v (N i))

/-- Backward Taylor remainder, evaluated at the same time as the evolving row. -/
def TimeTaylor (T A : ℝ) (φ q : ℝ → E k → ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x ∈ Body k 1,
    |φ t x - φ s x - (t-s) * q t x| ≤ A * (t-s)^2

theorem timeSum_limit (hk : 2 ≤ k) {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    {f : E k → ℝ} (hf : Continuous f) {φ q : ℝ → E k → ℝ}
    (hq : Continuous (Function.uncurry q)) (ht : TimeTaylor T A φ q) :
    Tendsto (fun i => timeSum (sample (N i) f) (test (N i) φ) (steps T (N i))) atTop
      (𝓝 (∫ t in Set.Ioo 0 T, limitPair H f q t)) := by
  obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hf.continuousOn
  have he : Tendsto (fun n => timeSum (sample n f) (test n φ) (steps T n) -
      timeSample (sample n f) (test n q) (steps T n - 1)) atTop (𝓝 0) := by
    have hu := mesh_zero.const_mul (T * |B| * A)
    rw [mul_zero] at hu
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hm := mesh_pos hn
    have hb (x : Table k n) : |sample n f x| ≤ |B| :=
      (hB _ (embed_mem x hn)).trans (le_abs_self _)
    have hbound : ((steps T n - 1 : ℕ):ℝ) * mesh n ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (steps T n) 1 :
        ((steps T n - 1 : ℕ):ℝ) ≤ (steps T n : ℝ)) hm.le).trans (floor_bound hT hn)
    rw [Real.norm_eq_abs]
    apply le_trans (time_shift hk hb (steps T n) (φ := test n φ) (q := test n q) (C := A) ?_)
    · calc
        _ = ((steps T n - 1 : ℕ):ℝ) * mesh n * (|B| * A * mesh n) := by ring
        _ ≤ T * (|B| * A * mesh n) := mul_le_mul_of_nonneg_right hbound (by positivity)
        _ = _ := by ring
    · intro j hj x
      have hs : tick n (j+1) - tick n j = mesh n := by simp [tick, add_mul]
      have hl : tick n (j+1) ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ steps T n - 1 from hj) :
          ((j+1 : ℕ):ℝ) ≤ ((steps T n-1 : ℕ):ℝ)) hm.le).trans hbound
      have hy := ht (tick n j) (tick n (j+1)) (mul_nonneg (Nat.cast_nonneg _) hm.le)
        (by linarith) hl _ (embed_mem x hn)
      rw [hs] at hy
      exact hy
  simpa only [Function.comp_def, zero_add, sub_add_cancel] using
    (he.comp h.margins).add (timeSample_limit hk h hT hf hq)

/-- The limit on gradient tests is determined before identifying the weak
spatial gradient. Tests may take arbitrary values on the faces. -/
theorem gradient_test_limit (hk : 2 ≤ k) {N : ℕ → ℕ} {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) {T A C B L : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    {f : E k → ℝ} (hf : Continuous f) (hb : ∀ x ∈ Body k 1, |f x| ≤ B)
    {φ q : ℝ → E k → ℝ} {G : ℝ → E k → V k} (hp : Continuous (φ 0))
    (hend : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Body k 1, |φ t x| ≤ L * |t-T|)
    (hg : TaylorBound T C φ G) (hq : Continuous (Function.uncurry q)) (ht : TimeTaylor T A φ q) :
    Tendsto (fun i => testedSum (sample (N i) f) (gradientTest (N i) G) (steps T (N i))) atTop
      (𝓝 ((∫ x, f x * φ 0 x ∂bodyUniform k 1) + ∫ t in Set.Ioo 0 T, limitPair H f q t)) := by
  have hu := (weak_sum hk h hT hC hL hf hb hp hend hg).add (timeSum_limit hk h hT hA hf hq ht)
  refine hu.congr' (Eventually.of_forall fun i => ?_)
  ring

def avg (n : ℕ) (F : E k → ℝ) :=
  (∑ x : Table k n, F (embed x)) / Fintype.card (Table k n)

theorem moving_avg (hk : 2 ≤ k) {s : ℕ → ℝ} {t T : ℝ}
    (ht : t ∈ Set.Ioo 0 T) (hs : Tendsto s atTop (𝓝 t))
    {F : ℝ → E k → ℝ} (hc : Continuous (Function.uncurry F)) :
    Tendsto (fun n => avg n (F (s n))) atTop (𝓝 (∫ x, F t x ∂bodyUniform k 1)) := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  have h := slab_limit hk tendsto_id hs (Set.Ioo_subset_Icc_self ht)
    (hs.eventually (Icc_mem_nhds ht.1 ht.2)) (fun p => F p.1 p.2.1)
    (hc.comp (continuous_fst.prodMk continuous_snd.fst)).continuousOn
  have he (n : ℕ) (a : ℝ) :
      (∑ _ : Table k n, a) / Fintype.card (Table k n) = a := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀]
    exact_mod_cast Fintype.card_ne_zero
  simpa only [id_eq, he, avg, integral_const, probReal_univ, one_smul] using h

theorem time_grid_limit (hk : 2 ≤ k) {T : ℝ} (hT : 0 < T)
    {F : ℝ → E k → ℝ} (hc : Continuous (Function.uncurry F)) :
    Tendsto (fun n => mesh n * ∑ j ∈ Finset.range (steps T n), avg n (F (tick n j))) atTop
      (𝓝 (∫ t in Set.Ioo 0 T, ∫ x, F t x ∂bodyUniform k 1)) := by
  let v := fun n (j : ℕ) => avg n (F (tick n (j-1)))
  let S := fun n => staircase n (steps T n) (v n)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (compact_body k 1) :
    IsCompact (Set.Icc 0 T ×ˢ Body k 1)).exists_bound_of_continuousOn hc.continuousOn
  have he : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ‖S n t‖ ≤ |C| := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show S n t = _ from staircase_eq hn _ (v n) ht.1.le]
    split
    · have ht' : tick n (steps t n) ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg _) (mesh_pos hn).le, (floor_bound ht.1 hn).trans ht.2.le⟩
      have hbound (x : Table k n) : |F (tick n (steps t n)) (embed x)| ≤ |C| :=
        (hC (_,embed x) ⟨ht',embed_mem x hn⟩).trans (le_abs_self _)
      simp only [v, Nat.add_sub_cancel, avg, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (Table k n))]
      apply (abs_sum_le_sum_abs _ _).trans
      simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using
        sum_le_sum (s := univ) (fun x _ => hbound x)
    · simp
  have hl : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      Tendsto (fun n => S n t) atTop (𝓝 (∫ x, F t x ∂bodyUniform k 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hm : Tendsto (fun n => tick n (steps t n)) atTop (𝓝 t) := by
      have h := (next_tick ht.1.le).sub mesh_zero
      rw [sub_zero] at h
      exact h.congr' (Eventually.of_forall fun n => by simp [tick,add_mul])
    refine (moving_avg hk ht hm hc).congr' ?_
    filter_upwards [early_steps ht.1 ht.2, eventually_gt_atTop 0] with n hi hn
    simp only [S, staircase_eq hn _ _ ht.1.le, ite_eq_left (show steps t n < steps T n by omega),
      v, Nat.add_sub_cancel]
  have hi := tendsto_integral_filter_of_dominated_convergence
    (F := S) (fun _ => |C|)
    (Eventually.of_forall fun n => (staircase_meas _ _ _).aestronglyMeasurable)
    he (integrable_const _) hl
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [v, S, Nat.add_sub_cancel] using
    staircase_integral hn (l := steps T n) (floor_bound hT hn) (v n)

def spacetime (k : ℕ) (T : ℝ) : Measure (ℝ × E k) :=
  (volume.restrict (Set.Ioo 0 T)).prod (bodyUniform k 1)

abbrev Field (k : ℕ) (T : ℝ) := Lp (V k) 2 (spacetime k T)

set_option backward.isDefEq.respectTransparency false in
theorem gradient_norm_step (hk : 2 ≤ k) (G : ℝ → E k → V k) (n j : ℕ) :
    p k * ∑ g, pairing (gradientTest n G j g) (gradientTest n G j g) =
      (d k : ℝ)⁻¹ * avg n (fun x => ‖G (tick n j) x‖^2) := by
  unfold pairing avg
  rw [sum_comm, div_eq_inv_mul, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [uniformMass, mul_assoc, ← mul_sum, gradientTest, tick]
  rw [mul_left_comm, frame_pair hk, real_inner_self_eq_norm_sq, mul_left_comm]

set_option backward.isDefEq.respectTransparency false

theorem field_integral (hk : 2 ≤ k) {T : ℝ} {G : ℝ → E k → V k}
    {u : Field k T} (hu : Function.uncurry G =ᵐ[spacetime k T] u) :
    (∫ t in Set.Ioo 0 T, ∫ x, ‖G t x‖^2 ∂bodyUniform k 1) = ‖u‖^2 := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  have hi : Integrable (fun p => ‖Function.uncurry G p‖^2) (spacetime k T) := by
    apply (L2.integrable_inner (𝕜 := ℝ) u u).congr
    filter_upwards [hu] with p hp
    simp only [hp, real_inner_self_eq_norm_sq]
  refine (integral_prod (fun p => ‖Function.uncurry G p‖^2) hi).symm.trans ?_
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with p hp
  rw [hp, real_inner_self_eq_norm_sq]

theorem gradient_norm_limit (hk : 2 ≤ k) {T : ℝ} (hT : 0 < T)
    {G : ℝ → E k → V k} (hc : Continuous (Function.uncurry G))
    {u : Field k T} (hu : Function.uncurry G =ᵐ[spacetime k T] u) :
    Tendsto (fun n => testNormSq (gradientTest n G) (steps T n)) atTop (𝓝 ((d k : ℝ)⁻¹ * ‖u‖^2)) := by
  have h := (time_grid_limit hk hT (F := fun t x => ‖G t x‖^2) (by change Continuous (fun p => ‖Function.uncurry G p‖^2); fun_prop)).const_mul (d k : ℝ)⁻¹
  rw [field_integral hk hu] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [testNormSq, gradient_norm_step hk, ← mul_sum]
  ring

def fluxValue (f : E k → ℝ) (T : ℝ) (n : ℕ) (G : ℝ → E k → V k) :=
  testedSum (sample n f) (gradientTest n G) (steps T n)

def FluxLimit (N : ℕ → ℕ) (f : E k → ℝ) (T : ℝ) (u : Field k T) (a : ℝ) : Prop :=
  ∃ G : ℝ → E k → V k, Continuous (Function.uncurry G) ∧
    Function.uncurry G =ᵐ[spacetime k T] u ∧
    Tendsto (fun i => fluxValue f T (N i) G) atTop (𝓝 a)

variable {N : ℕ → ℕ} {f : E k → ℝ} {T : ℝ} {u v : Field k T} {a b : ℝ}

theorem FluxLimit.bound (h : FluxLimit N f T u a) (hk : 2 ≤ k)
    (hN : Tendsto N atTop atTop) (hT : 0 < T) (hf : Continuous f) :
    a^2 ≤ ((∫ x, f x * f x ∂bodyUniform k 1) * (d k : ℝ)⁻¹) * ‖u‖^2 := by
  obtain ⟨G,hc,hu,ha⟩ := h
  have hinit : Tendsto (fun i => pairing (sample (N i) f) (sample (N i) f)) atTop
      (𝓝 (∫ x, f x * f x ∂bodyUniform k 1)) := by
    have hi := (weakUniform (by omega : 1 ≤ k) (fun x => f x * f x) (hf.mul hf)).comp hN
    simpa only [Function.comp_def, sample, pairing, uniformMass, mul_assoc, ← mul_sum, div_eq_inv_mul]
      using hi
  rw [mul_assoc]
  apply le_of_tendsto_of_tendsto (ha.pow 2) (hinit.mul ((gradient_norm_limit hk hT hc hu).comp hN))
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
  exact functional_sq hk hi _ _ _

theorem FluxLimit.zero (N : ℕ → ℕ) (f : E k → ℝ) (T : ℝ) : FluxLimit N f T 0 0 := by
  refine ⟨fun _ _ => 0, continuous_const, Filter.EventuallyEq.symm (Lp.coeFn_zero _ _ _), ?_⟩
  simp [fluxValue, testedSum, tested, pairing, gradientTest]

theorem FluxLimit.add (h : FluxLimit N f T u a) (h' : FluxLimit N f T v b) :
    FluxLimit N f T (u+v) (a+b) := by
  obtain ⟨G,hg,hgu,ha⟩ := h
  obtain ⟨D,hd,hdv,hb⟩ := h'
  refine ⟨fun t x => G t x + D t x, hg.add hd,
    (hgu.add hdv).trans (Lp.coeFn_add u v).symm, ?_⟩
  refine (ha.add hb).congr' (Eventually.of_forall fun i => ?_)
  simp only [fluxValue, testedSum, tested, pairing, gradientTest, inner_add_left,
    mul_add, sum_add_distrib]

theorem FluxLimit.smul (h : FluxLimit N f T u a) (r : ℝ) :
    FluxLimit N f T (r • u) (r * a) := by
  obtain ⟨G,hg,hgu,ha⟩ := h
  refine ⟨fun t x => r • G t x, (by change Continuous (fun p => r • Function.uncurry G p); fun_prop), ?_, ?_⟩
  · filter_upwards [hgu, Lp.coeFn_smul r u] with p hp hr
    simp only [hr, Pi.smul_apply, ← hp, Function.uncurry_def]
  · refine (ha.const_mul r).congr' (Eventually.of_forall fun i => ?_)
    simp only [fluxValue, testedSum, tested, pairing, gradientTest, real_inner_smul_left,
      mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun g _ => sum_congr rfl fun x _ => ?_
    ring

theorem FluxLimit.unique (h : FluxLimit N f T u a) (h' : FluxLimit N f T u b)
    (hk : 2 ≤ k) (hN : Tendsto N atTop atTop) (hT : 0 < T) (hf : Continuous f) : a = b := by
  have hz := (h.add (h'.smul (-1))).bound hk hN hT hf
  simp only [neg_one_smul, add_neg_cancel, norm_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, mul_zero] at hz
  nlinarith [sq_nonneg (a-b)]

def fluxDomain (N : ℕ → ℕ) (f : E k → ℝ) (T : ℝ) : Submodule ℝ (Field k T) where
  carrier := {u | ∃ a, FluxLimit N f T u a}
  zero_mem' := ⟨0, FluxLimit.zero _ _ _⟩
  add_mem' := by rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨a+b,ha.add hb⟩
  smul_mem' := by rintro r _ ⟨a,ha⟩; exact ⟨r*a,ha.smul r⟩

/-- One L² field represents all converging continuous vector tests simultaneously. -/
theorem flux_representation (hk : 2 ≤ k) (hN : Tendsto N atTop atTop)
    (hT : 0 < T) (hf : Continuous f) :
    ∃ w : Field k T, ∀ (u : Field k T) (a : ℝ), FluxLimit N f T u a → ⟪w,u⟫ = a := by
  let P := fluxDomain N f T
  have hx (x : P) : ∃ a, FluxLimit N f T x.val a := x.property
  choose F hF using hx
  let L : P →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := fun x y => (hF (x+y)).unique ((hF x).add (hF y)) hk hN hT hf
      map_smul' := fun r x => (hF (r • x)).unique ((hF x).smul r) hk hN hT hf }
  let C := (∫ x, f x * f x ∂bodyUniform k 1) * (d k : ℝ)⁻¹
  have hl (x : P) : ‖L x‖ ≤ Real.sqrt C * ‖x‖ := by
    change ‖F x‖ ≤ Real.sqrt C * ‖x.val‖
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x.val),
      ← Real.sqrt_mul' _ (sq_nonneg _)]
    exact Real.sqrt_le_sqrt ((hF x).bound hk hN hT hf)
  obtain ⟨g,hg,_⟩ := exists_extension_norm_eq (𝕜 := ℝ) (E := Field k T) P (L.mkContinuous _ hl)
  refine ⟨(InnerProductSpace.toDual ℝ (Field k T)).symm g, fun u a ha => ?_⟩
  let x : P := ⟨u,a,ha⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hg x).trans ((hF x).unique ha hk hN hT hf)

theorem field_mem (hk : 2 ≤ k) (T : ℝ) {G : ℝ → E k → V k}
    (hc : Continuous (Function.uncurry G)) :
    MemLp (Function.uncurry G) 2 (spacetime k T) := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  let S := Set.Icc 0 T ×ˢ Body k 1
  have hs : IsCompact S := isCompact_Icc.prod (compact_body k 1)
  have ha : ∀ᵐ z ∂spacetime k T, z ∈ S := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hs.measurableSet).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (body_ae hk).mono fun x hx => ⟨Set.Ioo_subset_Icc_self ht,hx⟩
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  unfold spacetime
  exact MemLp.of_bound hc.aestronglyMeasurable C (ha.mono hC)

/-- The normalization is chosen so that the representing field is the
candidate gradient, with the diffusivity kept outside the pairing. -/
def Represents (N : ℕ → ℕ) (f : E k → ℝ) (T : ℝ) (w : Field k T) : Prop :=
  ∀ G : ℝ → E k → V k, Continuous (Function.uncurry G) → ∀ a : ℝ,
    Tendsto (fun i => fluxValue f T (N i) G) atTop (𝓝 a) →
    (d k : ℝ)⁻¹ * (∫ z, ⟪w z, Function.uncurry G z⟫ ∂spacetime k T) = a

theorem represents_exists (hk : 2 ≤ k) (hN : Tendsto N atTop atTop)
    (hT : 0 < T) (hf : Continuous f) : ∃ w : Field k T, Represents N f T w := by
  obtain ⟨w,hw⟩ := flux_representation hk hN hT hf
  refine ⟨(d k : ℝ) • w, fun G hc a ha => ?_⟩
  let p := field_mem hk T hc
  let u := p.toLp (Function.uncurry G)
  have hu : Function.uncurry G =ᵐ[spacetime k T] u := p.coeFn_toLp.symm
  have he := hw u a ⟨G,hc,hu,ha⟩
  have hd : (d k : ℝ) ≠ 0 := by
    exact_mod_cast (show d k ≠ 0 by unfold d; exact pow_ne_zero _ (by omega))
  have hi : (∫ z, ⟪((d k : ℝ) • w : Field k T) z, Function.uncurry G z⟫ ∂spacetime k T) =
      ⟪(d k : ℝ) • w,u⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with z hz
    rw [hz]
  rw [hi, real_inner_smul_left, inv_mul_cancel_left₀ hd, he]

/-- Integrated equation for the represented flux. No spatial boundary
condition is imposed on the test. -/
theorem represented_equation (hk : 2 ≤ k) {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (hT : 0 < T) (hf : Continuous f)
    {w : Field k T} (hw : Represents N f T w)
    {A C B L : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hb : ∀ x ∈ Body k 1, |f x| ≤ B)
    {φ q : ℝ → E k → ℝ} {G : ℝ → E k → V k} (hp : Continuous (φ 0))
    (hend : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Body k 1, |φ t x| ≤ L * |t-T|)
    (hg : TaylorBound T C φ G) (hc : Continuous (Function.uncurry G))
    (hq : Continuous (Function.uncurry q)) (ht : TimeTaylor T A φ q) :
    -(∫ t in Set.Ioo 0 T, limitPair H f q t) +
      (d k : ℝ)⁻¹ * (∫ z, ⟪w z, Function.uncurry G z⟫ ∂spacetime k T) =
      ∫ x, f x * φ 0 x ∂bodyUniform k 1 := by
  rw [hw G hc _ (gradient_test_limit hk h hT hA hC hL hf hb hp hend hg hq ht)]
  ring

/-- Interior probes are zero when any entry is nonpositive, including one
lattice step outside the polytope. This restriction is not used for heat tests. -/
def Interior (ψ : E k → ℝ) : Prop :=
  ∀ x, ψ x ≠ 0 → ∀ a : Cell k, 0 < x a

def backPoint (g : Rectangle k) (y : Table k n) :=
  embed y - (n : ℝ)⁻¹ • (direction g).val

theorem shift_interior (hn : 0 < n) (g : Rectangle k) (u : Table k n → ℝ)
    {ψ : E k → ℝ} (hψ : Interior ψ) :
    pairing (diff g u) (sample n ψ) =
      -pairing u (fun x => n * (ψ (embed x) - ψ (backPoint g x))) := by
  apply shift g u (sample n ψ) (fun x => ψ (backPoint g x))
  · intro x hx
    by_contra h
    have hp (i j : Fin k) : 0 < x.entry i j := by
      have hpos : 0 < (x.entry i j : ℝ) / (n:ℝ) := hψ _ h (i,j)
      simpa using (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hpos
    exact hx (rect_legal x g.1.property.ne g.2.property.ne (hp _ _) (hp _ _))
  · intro y hy
    by_contra h
    obtain ⟨⟨⟨i,j⟩,hij⟩,⟨⟨l,m⟩,hlm⟩⟩ := g
    change i < j at hij
    change l < m at hlm
    let r : Rectangle k := (⟨(i,j),hij⟩,⟨(l,m),hlm⟩)
    have hp (a b : Fin k) (he : delta (forward r) a b = 1) : 0 < y.entry a b := by
      have hpos : 0 < (y.entry a b : ℝ) / (n:ℝ) -
          (n:ℝ)⁻¹ * (delta (forward r) a b : ℝ) := hψ _ h (a,b)
      rw [he, Int.cast_one, mul_one] at hpos
      have ha : 0 < (y.entry a b : ℝ) / (n:ℝ) := by
        have : 0 < (n:ℝ)⁻¹ := by positivity
        linarith
      simpa using (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp ha
    obtain ⟨x,hx⟩ := rect_legal y hij.ne hlm.ne'
      (hp i l (by simp [delta,forward,r,rect,line,hij.ne,hlm.ne]))
      (hp j m (by simp [delta,forward,r,rect,line,hij.ne',hlm.ne']))
    exact hy ⟨x, (reverse r y x).mpr hx⟩
  · intro x y he
    simp [backPoint, embed_edge he, sample]

theorem left_sample_limit (hk : 2 ≤ k) {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (hT : 0 < T) (hf : Continuous f)
    {q : ℝ → E k → ℝ} (hq : Continuous (Function.uncurry q)) :
    Tendsto (fun i => mesh (N i) * ∑ j ∈ Finset.range (steps T (N i)),
      pairing (orbit (sample (N i) f) j) (test (N i) q j)) atTop
      (𝓝 (∫ t in Set.Ioo 0 T, limitPair H f q t)) := by
  have hq0 : Continuous (q 0) := hq.comp (continuous_const.prodMk continuous_id)
  have hi := (timeSample_limit hk h hT hf hq).add
    ((mesh_zero.comp h.margins).mul (initial hk h f (q 0) hf hq0))
  rw [zero_mul,add_zero] at hi
  refine hi.congr' ?_
  filter_upwards [h.margins.eventually (steps_pos hT)] with i hm
  have he := sum_range_succ' (fun j => pairing (orbit (sample (N i) f) j)
    (test (N i) q j)) (steps T (N i)-1)
  rw [Nat.sub_add_cancel hm, orbit_zero, show test (N i) q 0 = sample (N i) (q 0) by simp [test]] at he
  rw [he, mul_add]
  rfl

def backwardDiff (n : ℕ) (ψ : E k → ℝ) (g : Rectangle k) (x : Table k n) :=
  n * (ψ (embed x) - ψ (backPoint g x))

def adjoint (n : ℕ) (ψ : E k → ℝ) (v : V k) (x : Table k n) :=
  p k * ∑ g : Rectangle k, backwardDiff n ψ g x * ⟪v,direction g⟫

theorem shift_vector (hn : 0 < n) (u : Table k n → ℝ)
    {ψ : E k → ℝ} (hψ : Interior ψ) (v : V k) :
    tested u (fun g x => ⟪ψ (embed x) • v,direction g⟫) = -pairing u (adjoint n ψ v) := by
  have he (g : Rectangle k) :
      pairing (diff g u) (fun x => ⟪ψ (embed x) • v,direction g⟫) =
        -pairing u (backwardDiff n ψ g) * ⟪v,direction g⟫ := by
    rw [show -pairing u (backwardDiff n ψ g) = pairing (diff g u) (sample n ψ)
      from (shift_interior hn g u hψ).symm]
    simp only [pairing, sample, real_inner_smul_left, sum_mul, mul_assoc]
  unfold tested
  simp_rw [he]
  simp only [pairing, adjoint, neg_mul, sum_mul, mul_sum, sum_neg_distrib, mul_neg]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun g _ => by ring

/-- Remainder for the backward test difference. The translated point may lie
outside the body, where the interior test is extended by zero. -/
def BackTaylor (T C : ℝ) (ψ : ℝ → E k → ℝ) (D : ℝ → E k → V k) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Body k 1, ∀ g : Rectangle k, ∀ r : ℝ, 0 < r →
    |ψ t x - ψ t (x - r • (direction g).val) - r * ⟪D t x,direction g⟫| ≤ C*r^2

def cost (v : V k) := p k * ∑ g : Rectangle k, |⟪v,direction g⟫|

theorem adjoint_error (hk : 2 ≤ k) (hn : 0 < n)
    {C : ℝ} {ψ : ℝ → E k → ℝ} {D : ℝ → E k → V k} (h : BackTaylor T C ψ D)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (v : V k) (x : Table k n) :
    |adjoint n (ψ t) v x - (d k : ℝ)⁻¹ * ⟪D t (embed x),v⟫| ≤ C / n * cost v := by
  have hb (g : Rectangle k) :
      |backwardDiff n (ψ t) g x - ⟪D t (embed x),direction g⟫| ≤ C / n := by
    have hu := h t ht _ (embed_mem x hn) g (n:ℝ)⁻¹ (by positivity)
    have hh := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hh
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_sub, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0), one_mul] at hh
    unfold backwardDiff backPoint
    rw [mul_sub]
    exact hh.trans (by exact le_of_eq (by field_simp))
  rw [adjoint, ← frame_pair hk, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (p_pos hk),
    cost, mul_left_comm (C / n), mul_sum (s := univ) (a := C / n)]
  apply mul_le_mul_of_nonneg_left _ (p_pos hk).le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb g) (abs_nonneg _)

def projected (D : ℝ → E k → V k) (v : V k) (t : ℝ) (x : E k) := ⟪D t x,v⟫
def probe (ψ : ℝ → E k → ℝ) (v : V k) (t : ℝ) (x : E k) := ψ t x • v

theorem interior_limit (hk : 2 ≤ k) {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (hT : 0 < T) (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) {ψ : ℝ → E k → ℝ} {D : ℝ → E k → V k}
    (hi : ∀ t ∈ Set.Icc 0 T, Interior (ψ t)) (hd : Continuous (Function.uncurry D))
    (hb : BackTaylor T C ψ D) (v : V k) :
    Tendsto (fun i => fluxValue f T (N i) (probe ψ v)) atTop
      (𝓝 (-((d k : ℝ)⁻¹ * ∫ t in Set.Ioo 0 T, limitPair H f (projected D v) t))) := by
  let q := projected D v
  have hq : Continuous (Function.uncurry q) := hd.inner continuous_const
  let M := fun n => mesh n * ∑ j ∈ Finset.range (steps T n),
    pairing (orbit (sample n f) j) (test n q j)
  obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hf.continuousOn
  have hc : 0 ≤ cost v := mul_nonneg (p_pos hk).le (sum_nonneg fun _ _ => abs_nonneg _)
  have hz : Tendsto (fun n => fluxValue f T n (probe ψ v) + (d k : ℝ)⁻¹ * M n)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hu := ((h0.mul_const (cost v)).const_mul |B|).const_mul T
    simp only [zero_mul,mul_zero] at hu
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [eventually_gt_atTop 0] with n hn
    let U := orbit (sample n f)
    have hstep (j : ℕ) (hj : j ∈ Finset.range (steps T n)) :
        |tested (U j) (gradientTest n (probe ψ v) j) +
          (d k : ℝ)⁻¹ * pairing (U j) (test n q j)| ≤ |B| * (C / n * cost v) := by
      have ht : tick n j ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg _) (mesh_pos hn).le,
          (le_div_iff₀ (mesh_pos hn)).mp (Nat.lt_of_lt_floor (Finset.mem_range.mp hj)).le⟩
      have he : (d k : ℝ)⁻¹ * pairing (U j) (test n q j) =
          pairing (U j) (fun x => (d k : ℝ)⁻¹ * ⟪D (tick n j) (embed x),v⟫) := by
        unfold pairing test sample q projected tick
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [he, show tested (U j) (gradientTest n (probe ψ v) j) = _ from
        shift_vector hn (U j) (hi _ ht) v, neg_add_eq_sub, abs_sub_comm, ← pair_sub]
      exact pairing_bound (orbit_bound hk
        (fun x => (hB _ (embed_mem x hn)).trans (le_abs_self _)) j)
        (adjoint_error hk hn hb ht v)
    have ha := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hstep)
    rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at ha
    unfold fluxValue testedSum M
    rw [Real.norm_eq_abs, mul_left_comm (d k : ℝ)⁻¹, ← mul_add, abs_mul, abs_of_pos (mesh_pos hn)]
    refine (mul_le_mul_of_nonneg_left ha (mesh_pos hn).le).trans ?_
    rw [← mul_assoc, mul_comm (mesh n)]
    exact mul_le_mul_of_nonneg_right (floor_bound hT hn) (by positivity)
  have hl := (hz.comp h.margins).sub ((left_sample_limit hk h hT hf hq).const_mul (d k : ℝ)⁻¹)
  simpa only [Function.comp_def, M, q, zero_sub, add_sub_cancel_right] using hl

/-- Distributional derivative identity for interior probes in every tangent direction. -/
theorem interior_derivative (hk : 2 ≤ k) {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (hT : 0 < T) (hf : Continuous f)
    {w : Field k T} (hw : Represents N f T w)
    {C : ℝ} (hC : 0 ≤ C) {ψ : ℝ → E k → ℝ} {D : ℝ → E k → V k}
    (hi : ∀ t ∈ Set.Icc 0 T, Interior (ψ t)) (hp : Continuous (Function.uncurry ψ))
    (hd : Continuous (Function.uncurry D)) (hb : BackTaylor T C ψ D) (v : V k) :
    (∫ z, ψ z.1 z.2 * ⟪w z,v⟫ ∂spacetime k T) =
      -(∫ t in Set.Ioo 0 T, limitPair H f (projected D v) t) := by
  have hc : Continuous (Function.uncurry (probe ψ v)) := by
    change Continuous (fun z => Function.uncurry ψ z • v)
    fun_prop
  have he := hw _ hc _ (interior_limit hk h hT hf hC hi hd hb v)
  simp only [Function.uncurry_def, probe, real_inner_smul_right, ← mul_neg] at he
  apply mul_left_cancel₀ (inv_ne_zero (by
    exact_mod_cast (show d k ≠ 0 by unfold d; exact pow_ne_zero _ (by omega)) :
      (d k : ℝ) ≠ 0))
  exact he

def positiveRegion (k : ℕ) := Set.Ioi (0:ℝ) ×ˢ Body k 1

theorem solution_continuous (hk : 2 ≤ k) {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (hf : Continuous f) :
    ContinuousOn (Function.uncurry (solution H f)) (positiveRegion k) := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  intro z hz
  have ht : 0 < z.1 := hz.1
  let g : Space k → ℝ := fun p => H p.1 p.2.1 p.2.2 * f p.2.2
  have hg : ContinuousOn g (slab k (z.1/2) (z.1+1)) :=
    (h.continuous.mono (fun _ (hp : _ ∈ slab k (z.1/2) (z.1+1)) =>
      ⟨(half_pos ht).trans_le hp.1.1,hp.2⟩)).mul (hf.comp continuous_snd.snd).continuousOn
  obtain ⟨G,hG⟩ := extension g hg
  have hc : Continuous (fun p : ℝ × E k => ∫ y, G (p.1,p.2,y) ∂bodyUniform k 1) := by
    apply continuous_of_dominated (bound := fun _ => ‖G‖)
    · intro x
      exact (show Continuous (fun y => G (x.1,x.2,y)) by fun_prop).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => G.norm_coe_le_norm _
    · exact integrable_const _
    · exact Eventually.of_forall fun _ => by fun_prop
  apply hc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hz
  have ha : ∀ᶠ p in 𝓝[positiveRegion k] z, p.1 ∈ Set.Icc (z.1/2) (z.1+1) :=
    (continuous_fst.continuousWithinAt : ContinuousWithinAt Prod.fst (positiveRegion k) z).eventually
      (Icc_mem_nhds (half_lt_self ht) (by linarith : z.1 < z.1+1))
  filter_upwards [ha, self_mem_nhdsWithin] with p hp hx
  exact integral_congr_ae ((body_ae hk).mono fun y hy => (hG (p.1,p.2,y) ⟨hp,hx.2,hy⟩).symm)

theorem nearest_limit (hk : 2 ≤ k) {x : E k} (hx : x ∈ Body k 1) :
    Tendsto (fun n => embed (nearest n x)) atTop (𝓝 x) := by
  obtain ⟨C,_,hc⟩ := coverRadius (show 1 ≤ k by omega)
  rw [tendsto_iff_dist_tendsto_zero]
  have hz : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨y,hy⟩ := hc n hn x hx
  exact (nearest_le x y).trans hy

theorem solution_bound (hk : 2 ≤ k) {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (hf : Continuous f) {B : ℝ} (hB : ∀ x ∈ Body k 1, |f x| ≤ B)
    {t : ℝ} (ht : 0 < t) {x : E k} (hx : x ∈ Body k 1) :
    |solution H f t x| ≤ B := by
  let X := fun n => embed (nearest n x)
  let g : Space k → ℝ := fun p => H p.1 p.2.1 p.2.2 * f p.2.2
  have hg : ContinuousOn g (slab k t t) :=
    (h.continuous.mono (fun _ (hp : _ ∈ slab k t t) => ⟨ht.trans_le hp.1.1,hp.2⟩)).mul
      (hf.comp continuous_snd.snd).continuousOn
  obtain ⟨G,hG⟩ := extension g hg
  let μ : E k → ProbabilityMeasure (E k) := fun y => ⟨Measure.dirac y, inferInstance⟩
  have hm : Tendsto (fun n => μ (X n)) atTop (𝓝 (μ x)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    simpa [μ,X,Function.comp_def] using F.continuous.continuousAt.tendsto.comp (nearest_limit hk hx)
  let F := G.compContinuous (⟨fun p : E k × E k => (t,p), continuous_const.prodMk continuous_id⟩)
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hm.prodMk_nhds (grid_limit hk))) F
  have he (z : E k) (ν : ProbabilityMeasure (E k)) :
      (∫ p, F p ∂((μ z).prod ν : Measure (E k × E k))) =
        ∫ y, G (t,z,y) ∂(ν : Measure (E k)) := by
    rw [ProbabilityMeasure.toMeasure_prod, integral_prod _ (F.integrable _)]
    change (∫ w, _ ∂Measure.dirac z) = _
    rw [integral_dirac]
    rfl
  simp only [Function.comp_def,he,grid_integral] at hlim
  have ha : (∫ y, G (t,x,y) ∂(law hk : Measure (E k))) = solution H f t x :=
    integral_congr_ae ((body_ae hk).mono fun y hy => hG (t,x,y) ⟨⟨le_rfl,le_rfl⟩,hx,hy⟩)
  rw [ha] at hlim
  have hrow : Tendsto (fun i => pairing (sample (N i) (H t (X (N i)))) (sample (N i) f))
      atTop (𝓝 (solution H f t x)) := by
    refine (hlim.comp h.margins).congr' ?_
    filter_upwards [h.margins.eventually (eventually_ge_atTop 1)] with i hn
    simp only [Function.comp_def, pairing, sample, uniformMass, mul_assoc, ← mul_sum,
      div_eq_inv_mul, fun y : Table k (N i) => hG (t,X (N i),embed y)
        ⟨⟨le_rfl,le_rfl⟩,embed_mem _ hn,embed_mem _ hn⟩,g]
  have hu : Tendsto (fun n : ℕ => B + B * (1 / ((n:ℝ) + 1))) atTop (𝓝 B) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).const_add B
  apply ge_of_tendsto hu
  filter_upwards with n
  apply le_of_tendsto hrow.abs
  filter_upwards [orbit_approx (b := t) h f hB ht (by positivity : 0 < 1 / ((n:ℝ)+1)),
    h.margins.eventually (eventually_ge_atTop 1)] with i hi hn
  have hb := orbit_bound hk (f := sample (N i) f) (fun y => hB _ (embed_mem y hn))
    (steps t (N i)) (nearest (N i) x)
  have hd := hi t ⟨le_rfl,le_rfl⟩ (nearest (N i) x)
  unfold X
  rw [abs_le] at hb hd ⊢
  constructor <;> linarith

theorem solution_mem (hk : 2 ≤ k) {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (hf : Continuous f) (T : ℝ) :
    MemLp (Function.uncurry (solution H f)) 2 (spacetime k T) := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  have hs : MeasurableSet (positiveRegion k) :=
    measurableSet_Ioi.prod (closed_body k 1).measurableSet
  have ha : ∀ᵐ z ∂spacetime k T, z ∈ positiveRegion k := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hs).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (body_ae hk).mono fun x hx => ⟨ht.1,hx⟩
  have hm := (solution_continuous hk h hf).aestronglyMeasurable (μ := spacetime k T) hs
  rw [Measure.restrict_eq_self_of_ae_mem ha] at hm
  obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hf.continuousOn
  let : IsFiniteMeasure (spacetime k T) := by unfold spacetime; infer_instance
  exact MemLp.of_bound hm B (ha.mono fun _ hz => solution_bound hk h hf hB hz.1 hz.2)

def faces (k : ℕ) := translate 1 '' frontier (relativeBody k 1)

theorem faces_closed (k : ℕ) : IsClosed (faces k) := by
  have h := compact_relativeBody k 1
  exact ((h.of_isClosed_subset isClosed_frontier h.isClosed.frontier_subset).image
    continuous_translate).isClosed

theorem faces_null (k : ℕ) : bodyUniform k 1 (faces k) = 0 := by
  have hin : Function.Injective (translate (k := k) 1) :=
    fun _ _ he => Subtype.ext (add_left_cancel he)
  rw [bodyUniform, Measure.map_apply continuous_translate.measurable (faces_closed k).measurableSet,
    faces, Set.preimage_image_eq _ hin, relativeUniform, smul_apply, smul_eq_mul,
    Measure.restrict_apply isClosed_frontier.measurableSet]
  rw [measure_mono_null (Set.inter_subset_left (s := frontier (relativeBody k 1))
    (t := relativeBody k 1)) ((convex_relativeBody k 1).addHaar_frontier volume), mul_zero]

theorem boundary_strip (hk : 2 ≤ k) :
    Tendsto (fun r => bodyUniform k 1 (Metric.thickening r (faces k))) (𝓝[>] 0) (𝓝 0) := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  simpa only [faces_null] using tendsto_measure_thickening_of_isClosed
    (μ := bodyUniform k 1) ⟨1,one_pos,measure_ne_top _ _⟩ (faces_closed k)

theorem terminal_control {φ q : ℝ → E k → ℝ} {A : ℝ} (hA : 0 ≤ A) (hT : 0 < T)
    (ht : TimeTaylor T A φ q) (hq : Continuous (Function.uncurry q))
    (hz : ∀ x ∈ Body k 1, φ T x = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Body k 1, |φ t x| ≤ L * |t-T| := by
  have hc : Continuous (q T) := hq.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B| + A*T, by positivity, fun t h x hx => ?_⟩
  have he := ht t T h.1 h.2 le_rfl x hx
  rw [hz x hx,abs_le] at he
  have hb := abs_le.mp ((show |q T x| ≤ B from hB x hx).trans (le_abs_self _))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.2),abs_le]
  have hp := sub_nonneg.mpr h.2
  have ha := mul_nonneg (mul_nonneg hA h.1) hp
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hb.1 hp, mul_le_mul_of_nonneg_right hb.2 hp]

theorem boundary_integral (hk : 2 ≤ k) (w u : Field k T) :
    Tendsto (fun r => ∫ z in (Set.univ ×ˢ Metric.thickening r (faces k)),
      ⟪w z,u z⟫ ∂spacetime k T) (𝓝[>] 0) (𝓝 0) := by
  have := bodyUniform_prob (by omega : 0 < k) (by norm_num : (0:ℝ) < 1)
  apply (L2.integrable_inner (𝕜 := ℝ) w u).tendsto_setIntegral_nhds_zero
  have hz := ENNReal.Tendsto.const_mul
    (a := (volume.restrict (Set.Ioo 0 T)) Set.univ) (boundary_strip hk)
    (Or.inr (measure_ne_top _ _))
  simpa only [Function.comp_def, spacetime, Measure.prod_prod, mul_zero] using hz

/-- Distributional spatial gradient on the open body. A scalar probe is
tested against each constant tangent vector. The backward Taylor bound
specifies the derivative used in the integration by parts identity. -/
def IsWeakGradient (H : ℝ → E k → E k → ℝ) (f : E k → ℝ) (T : ℝ) (w : Field k T) : Prop :=
  ∀ (ψ : ℝ → E k → ℝ) (D : ℝ → E k → V k),
    (∀ t ∈ Set.Icc 0 T, Interior (ψ t)) → Continuous (Function.uncurry ψ) →
    Continuous (Function.uncurry D) → (∃ C ≥ 0, BackTaylor T C ψ D) →
    ∀ v : V k, (∫ z, ψ z.1 z.2 * ⟪w z,v⟫ ∂spacetime k T) =
      -(∫ t in Set.Ioo 0 T, limitPair H f (projected D v) t)

/-- Chapter 23, integrated Neumann equation. This uses affine coordinates
and a space-time gradient. The test vanishes at T and is unrestricted on faces. -/
def IntegratedNeumann (H : ℝ → E k → E k → ℝ) (f : E k → ℝ) (T : ℝ) : Prop :=
  MemLp (Function.uncurry (solution H f)) 2 (spacetime k T) ∧
  ∃ w : Field k T, IsWeakGradient H f T w ∧
    ∀ (φ q : ℝ → E k → ℝ) (G : ℝ → E k → V k),
      Continuous (φ 0) → (∀ x ∈ Body k 1, φ T x = 0) →
      Continuous (Function.uncurry G) → Continuous (Function.uncurry q) →
      (∃ C ≥ 0, TaylorBound T C φ G) → (∃ A ≥ 0, TimeTaylor T A φ q) →
      -(∫ t in Set.Ioo 0 T, limitPair H f q t) +
        (d k : ℝ)⁻¹ * (∫ z, ⟪w z, Function.uncurry G z⟫ ∂spacetime k T) =
        ∫ x, f x * φ 0 x ∂bodyUniform k 1

theorem kernelLimit_weak (hk : 2 ≤ k) {H : ℝ → E k → E k → ℝ}
    (h : KernelLimit k N H) (hT : 0 < T) (hf : Continuous f) :
    IntegratedNeumann H f T := by
  obtain ⟨w,hw⟩ := represents_exists hk h.margins hT hf
  refine ⟨solution_mem hk h hf T, w, ?_, ?_⟩
  · rintro ψ D hi hp hd ⟨C,hC,hb⟩ v
    exact interior_derivative hk h hT hf hw hC hi hp hd hb v
  · rintro φ q G hp hz hc hq ⟨C,hC,hg⟩ ⟨A,hA,ht⟩
    obtain ⟨L,hL,hend⟩ := terminal_control hA hT ht hq hz
    obtain ⟨B,hB⟩ := (compact_body k 1).exists_bound_of_continuousOn hf.continuousOn
    exact represented_equation hk h hT hf hw hA hC hL hB hp hend hg hc hq ht

end BirkhoffMix.WalkWeak
