module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace BirkhoffMix
open scoped RealInnerProductSpace

abbrev Cell (k : ℕ) := Fin k × Fin k
abbrev E (k : ℕ) := EuclideanSpace ℝ (Cell k)
def d (k : ℕ) := (k - 1)^2

def matrixEquiv (k : ℕ) : Matrix (Fin k) (Fin k) ℝ ≃ₗ[ℝ] E k where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k : ℕ}

theorem norm_sq (x : E k) : ‖x‖^2 = ∑ p, x p ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]

def V (k : ℕ) : Submodule ℝ (E k) where
  carrier := {x | (∀ i, ∑ j, x (i,j) = 0) ∧ ∀ j, ∑ i, x (i,j) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    simp [Finset.sum_add_distrib, hx, hx', hy, hy']
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    simp [← Finset.mul_sum, hx, hx']

/-- Complete a line by appending its negative sum. -/
def completeLine (f : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.lastCases (-(∑ i, f i)) f

@[simp] theorem completeLine_castSucc (f : Fin k → ℝ) (i : Fin k) :
    completeLine f i.castSucc = f i := by simp [completeLine]

@[simp] theorem sum_completeLine (f : Fin k → ℝ) : ∑ i, completeLine f i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [completeLine]

private theorem line_ext {f g : Fin (k+1) → ℝ} (hf : ∑ i, f i = 0)
    (hg : ∑ i, g i = 0) (h : ∀ i : Fin k, f i.castSucc = g i.castSucc) : f = g := by
  funext i
  refine Fin.lastCases ?_ h i
  rw [Fin.sum_univ_castSucc] at hf hg
  simp_rw [h] at hf
  exact add_left_cancel (hf.trans hg.symm)

@[simp] theorem completeLine_last (f : Fin k → ℝ) :
    completeLine f (Fin.last k) = -∑ i, f i := by simp [completeLine]

def completeBlock (a : Cell k → ℝ) : V (k+1) :=
  ⟨WithLp.toLp 2 fun p => completeLine
    (fun i => completeLine (fun j => a (i,j)) p.2) p.1, by
    constructor
    · intro i
      induction i using Fin.lastCases with
      | cast i => simp
      | last =>
        simp only [completeLine_last, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        simp
    · intro j
      exact sum_completeLine (fun i => completeLine (fun t => a (i,t)) j)⟩

def blockEquiv (k : ℕ) : V (k+1) ≃ₗ[ℝ] (Cell k → ℝ) where
  toFun x p := x.val (p.1.castSucc,p.2.castSucc)
  invFun := completeBlock
  left_inv x := by
    apply Subtype.ext
    let y := completeBlock (fun p : Cell k => x.val (p.1.castSucc,p.2.castSucc))
    have hr (i : Fin k) : (fun j => y.val (i.castSucc,j)) =
        fun j => x.val (i.castSucc,j) :=
      line_ext (y.property.1 _) (x.property.1 _) (by intro j; simp [y, completeBlock])
    ext ⟨i,j⟩
    exact congrFun (line_ext (f := fun t => y.val (t,j)) (g := fun t => x.val (t,j))
      (y.property.2 j) (x.property.2 j) (fun t => congrFun (hr t) j)) i
  right_inv a := by funext p; simp [completeBlock]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_V (k : ℕ) : Module.finrank ℝ (V k) = d k := by
  cases k with
  | zero =>
    simp [d, Submodule.eq_bot_iff]
    intro x _
    ext p
    exact Fin.elim0 p.1
  | succ n => rw [(blockEquiv n).finrank_eq]; simp [Cell, d, pow_two]

/-- Orthogonal projection onto the zero-margin subspace. -/
def «Π» (k : ℕ) : E k →L[ℝ] E k := (V k).starProjection

theorem proj_mem (x : E k) : «Π» k x ∈ V k := (V k).starProjection_apply_mem x

theorem proj_idempotent (x : E k) : «Π» k («Π» k x) = «Π» k x :=
  Submodule.starProjection_eq_self_iff.mpr (proj_mem x)

theorem proj_symmetric (x y : E k) : ⟪«Π» k x, y⟫ = ⟪x, «Π» k y⟫ := by
  have h := Submodule.starProjection_inner_eq_zero x _ (proj_mem y)
  have g := Submodule.starProjection_inner_eq_zero y _ (proj_mem x)
  rw [inner_sub_left, sub_eq_zero] at h g
  rw [real_inner_comm, g, real_inner_comm, h]
  rfl

def rowSum (x : E k) (i : Fin k) := ∑ j, x (i,j)
def colSum (x : E k) (j : Fin k) := ∑ i, x (i,j)
def total (x : E k) := ∑ i, rowSum x i

theorem sum_colSum (x : E k) : ∑ j, colSum x j = total x := Finset.sum_comm

theorem proj_apply (x : E k) (i j : Fin k) :
    «Π» k x (i,j) = x (i,j) - rowSum x i / k - colSum x j / k + total x / (k : ℝ)^2 := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  let z : E k := WithLp.toLp 2 fun p =>
    x p - rowSum x p.1 / k - colSum x p.2 / k + total x / (k : ℝ)^2
  have hz : z ∈ V k := by
    constructor
    · intro a
      simp only [z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div, sum_colSum]
      unfold rowSum
      field_simp
      ring
    · intro b
      simp only [z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div]
      unfold colSum total
      field_simp
      ring
  suffices «Π» k x = z by rw [this]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hz
  intro w hw
  let r := fun a => rowSum x a / k - total x / (k : ℝ)^2
  let c := fun b => colSum x b / k
  have he (a b : Fin k) : (x - z) (a,b) = r a + c b := by
    simp [z,r,c]; ring
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [he, RCLike.inner_apply, conj_trivial, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => w (a,b) * c b)]
  simp [← Finset.sum_mul, hw.1, hw.2]

def cellUnit (i j : Fin k) : E k :=
  WithLp.toLp 2 fun p => (if p.1 = i then 1 else 0) * (if p.2 = j then 1 else 0 : ℝ)

theorem proj_cellUnit (i j a b : Fin k) :
    «Π» k (cellUnit i j) (a,b) =
      if a = i then
        if b = j then (1 - 1 / (k : ℝ))^2 else -((k : ℝ)-1) / (k : ℝ)^2
      else
        if b = j then -((k : ℝ)-1) / (k : ℝ)^2 else 1 / (k : ℝ)^2 := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  have hr (t) : rowSum (cellUnit i j) t = if t = i then 1 else 0 := by
    simp [rowSum, cellUnit]
  have hc (t) : colSum (cellUnit i j) t = if t = j then 1 else 0 := by
    simp [colSum, cellUnit]
  have ht : total (cellUnit i j) = 1 := by simp [total, hr]
  rw [proj_apply, hr, hc, ht]
  simp only [cellUnit, WithLp.ofLp_toLp]
  split_ifs <;> simp <;> field_simp <;> ring

theorem abs_proj_cellUnit_two (i j a b : Fin 2) :
    |«Π» 2 (cellUnit i j) (a,b)| = 1/4 := by
  rw [proj_cellUnit]
  split_ifs <;> norm_num

theorem coeff_order (hk : 2 < k) :
    1 / (k : ℝ)^2 < |-((k : ℝ)-1) / (k : ℝ)^2| ∧
    |-((k : ℝ)-1) / (k : ℝ)^2| < (1 - 1 / (k : ℝ))^2 := by
  have h : (2 : ℝ) < k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < k - 1 by linarith),
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ)^2)]
  constructor <;> field_simp <;> nlinarith

end BirkhoffMix
