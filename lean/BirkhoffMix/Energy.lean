module
public import BirkhoffMix.Walk

@[expose] public section
noncomputable section
namespace BirkhoffMix.Energy
open Finset
open scoped Classical RealInnerProductSpace
variable {k n : ℕ}

abbrev Pair (k : ℕ) := {r : Cell k // r.1 < r.2}
abbrev Rectangle (k : ℕ) := Pair k × Pair k

def forward (g : Rectangle k) : Proposal k := (g.1, ⟨g.2.val, g.2.property.ne⟩)
def backward (g : Rectangle k) : Proposal k :=
  (g.1, ⟨g.2.val.swap, g.2.property.ne'⟩)

def Edge (g : Rectangle k) (x y : Table k n) := y.entry = x.entry + delta (forward g)

lemma reverse (g : Rectangle k) (x y : Table k n) :
    Edge g y x ↔ y.entry = x.entry + delta (backward g) := by
  unfold Edge
  constructor <;> intro h <;> rw [h] <;> funext a b <;>
    simp only [Pi.add_apply, forward, backward, delta, rect, line, Prod.swap] <;> ring

lemma orientations (x y : Table k n) :
    Move x y ↔ (∃ g, Edge g x y) ∨ ∃ g, Edge g y x := by
  constructor
  · rintro ⟨⟨r,⟨⟨i,j⟩,h⟩⟩,e⟩
    change i ≠ j at h
    rcases lt_or_gt_of_ne h with h|h
    · exact .inl ⟨(r,⟨(i,j),h⟩),e⟩
    · exact .inr ⟨(r,⟨(j,i),h⟩),(reverse _ _ _).mpr e⟩
  · rintro (⟨g,e⟩|⟨g,e⟩)
    · exact ⟨forward g,e⟩
    · exact Move.symm ⟨forward g,e⟩

lemma unique {x y : Table k n} {g r : Rectangle k} (a : Edge g x y) (b : Edge r x y) :
    g = r := by
  have e : forward g = forward r := delta_injective (add_left_cancel (a.symm.trans b))
  exact Prod.ext (congrArg (fun q : Proposal k => q.1) e) (Subtype.ext (congrArg (fun q : Proposal k => q.2.val) e))

lemma exclusive {x y : Table k n} {g r : Rectangle k} (a : Edge g x y) (b : Edge r y x) :
    False := by
  have e : forward g = backward r :=
    delta_injective (add_left_cancel (a.symm.trans ((reverse r x y).mp b)))
  have h : g.2.val = r.2.val.swap := congrArg (fun q : Proposal k => q.2.val) e
  have t := g.2.property
  rw [h] at t
  exact (not_lt_of_ge r.2.property.le) t

/-- Forward difference with zero contribution at missing edges only. -/
def diff (g : Rectangle k) (f : Table k n → ℝ) (x : Table k n) : ℝ :=
  ∑ y, if Edge g x y then n * (f y - f x) else 0

lemma diff_edge (f : Table k n → ℝ) {x y} {g : Rectangle k} (e : Edge g x y) :
    diff g f x = n * (f y - f x) := by
  unfold diff
  rw [sum_eq_single_of_mem y (mem_univ _), ite_eq_left e]
  intro z _ hz
  exact ite_eq_right fun h => hz (Table.ext (h.trans e.symm))

lemma diff_missing (f : Table k n → ℝ) {x} {g : Rectangle k} (e : ¬ ∃ y, Edge g x y) :
    diff g f x = 0 :=
  sum_eq_zero fun y _ => ite_eq_right fun h => e ⟨y,h⟩

def flux (F : Table k n → Table k n → ℝ) (x y : Table k n) :=
  ∑ g, if Edge g x y then F x y else 0

lemma flux_eq (F : Table k n → Table k n → ℝ) {x y} (e : ∃ g, Edge g x y) :
    flux F x y = F x y ∧ flux F y x = 0 := by
  obtain ⟨g,h⟩ := e
  unfold flux
  constructor
  · rw [sum_eq_single_of_mem g (mem_univ _), ite_eq_left h]
    intro r _ hr
    exact ite_eq_right fun a => hr (unique a h)
  · exact sum_eq_zero fun _ _ => ite_eq_right (exclusive h)

lemma split_kernel (F : Table k n → Table k n → ℝ) (hf : ∀ x, F x x = 0)
    (x y : Table k n) :
    K k n x y * F x y = p k * (flux F x y + flux (flip F) y x) := by
  by_cases h : Move x y
  · rw [K_move h]
    rcases (orientations x y).mp h with e|e
    · rw [(flux_eq F e).1, (flux_eq (flip F) e).2, add_zero]
    · rw [(flux_eq F e).2, (flux_eq (flip F) e).1, zero_add]; rfl
  have a := not_or.mp (mt (orientations x y).mpr h)
  unfold flux
  rw [sum_eq_zero (fun g _ => ite_eq_right (fun b => a.1 ⟨g,b⟩)),
      sum_eq_zero (fun g _ => ite_eq_right (fun b => a.2 ⟨g,b⟩))]
  by_cases e : x = y
  · subst y; simp [hf]
  · simp [K, e, h]

def pairing (f h : Table k n → ℝ) := ∑ x, uniformMass x * f x * h x

def DirichletIdentity (k n : ℕ) : Prop :=
  ∀ f h : Table k n → ℝ,
    (n : ℝ)^2 * pairing f (h - (K k n).mulVec h) =
      p k * ∑ g : Rectangle k, pairing (diff g f) (diff g h)

theorem dirichlet (k n : ℕ) : DirichletIdentity k n := by
  intro f h
  let F := fun x y => (n : ℝ)^2 * uniformMass x * f x * (h x - h y)
  have hf : ∀ x, F x x = 0 := by simp [F]
  have hs (x : Table k n) :
      (n : ℝ)^2 * (uniformMass x * f x * (h - (K k n).mulVec h) x) =
        ∑ y, K k n x y * F x y := by
    simp only [F, Pi.sub_apply, Matrix.mulVec, dotProduct]
    simp_rw [show ∀ y, K k n x y * ((n : ℝ)^2 * uniformMass x * f x * (h x - h y)) =
        (n : ℝ)^2 * uniformMass x * f x * (K k n x y * h x - K k n x y * h y) by
      intro y; ring]
    rw [← mul_sum, sum_sub_distrib, ← sum_mul, K_sum]
    ring
  unfold pairing
  rw [mul_sum]
  simp_rw [hs, split_kernel F hf, ← mul_sum, sum_add_distrib]
  rw [sum_comm (f := fun x y => flux (flip F) y x), ← sum_add_distrib,
    sum_comm (f := fun g x => uniformMass x * diff g f x * diff g h x)]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold flux
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases e : ∃ y, Edge g x y
  · obtain ⟨y,e⟩ := e
    rw [sum_eq_single_of_mem y (mem_univ _), ite_eq_left e, ite_eq_left e, diff_edge f e, diff_edge h e]
    · simp only [flip, F, uniformMass]; ring
    · intro z _ hz
      have hz' : ¬ Edge g x z := fun a => hz (Table.ext (a.trans e.symm))
      simp [hz']
  · rw [diff_missing f e, mul_zero, zero_mul]
    exact sum_eq_zero fun y _ => by simp [show ¬ Edge g x y from fun a => e ⟨y,a⟩]

/-- Action of the complete graph Laplacian on one coordinate. -/
lemma line_frame (w : Fin k → ℝ) (a : Fin k) :
    ∑ r : Pair k, (w r.val.1 - w r.val.2) * (line r.val.1 r.val.2 a : ℝ) =
      k * w a - ∑ i, w i := by
  let F (i j : Fin k) := (w i - w j) * (line i j a : ℝ)
  let T (i j : Fin k) := if i < j then F i j else 0
  have ht (i j : Fin k) : T i j + T j i = F i j := by
    rcases lt_trichotomy i j with h|h|h
    · simp [T,h,h.not_gt]
    · subst j; simp [T,F]
    · simp [T,h,h.not_gt,F,line]; ring
  have hs : (∑ r : Pair k, (w r.val.1 - w r.val.2) * (line r.val.1 r.val.2 a : ℝ)) =
      ∑ i, ∑ j, T i j := by
    rw [← sum_subtype (univ.filter (fun r : Cell k => r.1 < r.2))
      (by intro r; simp) (fun r => F r.1 r.2), sum_filter, Fintype.sum_prod_type]
  have he (i j : Fin k) : F i j =
      (if a = i then w i - w j else 0) - (if a = j then w i - w j else 0) := by
    simp [F,line,mul_sub]
  have hd : (∑ i, ∑ j, F i j) = (∑ i, ∑ j, T i j) + ∑ i, ∑ j, T i j := by
    simp_rw [← ht, sum_add_distrib]
    rw [sum_comm (f := fun i j => T j i)]
  simp_rw [he, sum_sub_distrib] at hd
  rw [sum_comm (f := fun i j => if a = i then w i - w j else 0)] at hd
  simp [sum_sub_distrib] at hd
  rw [hs]
  linarith

def direction (g : Rectangle k) : V k :=
  ⟨WithLp.toLp 2 (fun a => (delta (forward g) a.1 a.2 : ℝ)), by
    constructor <;> intro i <;>
      simp only [forward, delta, rect, Int.cast_mul]
    · rw [← mul_sum]; simp [line, sum_sub_distrib]
    · rw [← sum_mul]; simp [line, sum_sub_distrib]⟩

lemma embed_edge {x y : Table k n} {g : Rectangle k} (e : Edge g x y) :
    embed y = embed x + (n : ℝ)⁻¹ • (direction g).val := by
  ext a
  change (y.entry a.1 a.2 : ℝ) / n = (x.entry a.1 a.2 : ℝ) / n +
    (n : ℝ)⁻¹ * (delta (forward g) a.1 a.2 : ℝ)
  rw [e, Pi.add_apply, Pi.add_apply, Int.cast_add, add_div, div_eq_mul_inv _ (n : ℝ)]
  ring

lemma line_dot (i j : Fin k) (w : Fin k → ℝ) :
    ∑ a, (line i j a : ℝ) * w a = w i - w j := by
  simp [line, sub_mul, sum_sub_distrib]

lemma direction_inner (x : V k) (r c : Pair k) :
    ⟪x, direction (r,c)⟫ =
      (x.val (r.val.1,c.val.1) - x.val (r.val.1,c.val.2)) -
      (x.val (r.val.2,c.val.1) - x.val (r.val.2,c.val.2)) := by
  change ⟪x.val, (direction (r,c)).val⟫ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [direction, forward, delta, rect, WithLp.ofLp_toLp, RCLike.inner_apply,
    conj_trivial, Int.cast_mul, mul_assoc, ← mul_sum, line_dot]

/-- The sum of rank-one operators, evaluated on each tangent vector. -/
def FrameIdentity (k : ℕ) : Prop :=
  ∀ x : V k, p k • (∑ g : Rectangle k, ⟪x, direction g⟫ • direction g) =
    (d k : ℝ)⁻¹ • x

theorem frame (hk : 2 ≤ k) : FrameIdentity k := by
  intro x
  apply Subtype.ext
  ext ⟨a,b⟩
  let ev : V k →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (a,b)).toLinearMap.comp (V k).subtype
  change ev (p k • ∑ g : Rectangle k, ⟪x, direction g⟫ • direction g) = ev ((d k : ℝ)⁻¹ • x)
  rw [map_smul, map_smul, Fintype.sum_prod_type, map_sum]
  have hc (r : Pair k) :
      ∑ c : Pair k, ev (⟪x, direction (r,c)⟫ • direction (r,c)) =
        (k * (x.val (r.val.1,b) - x.val (r.val.2,b))) * (line r.val.1 r.val.2 a : ℝ) := by
    have h := line_frame (fun j => x.val (r.val.1,j) - x.val (r.val.2,j)) b
    rw [sum_sub_distrib, x.property.1, x.property.1, sub_zero, sub_zero] at h
    rw [← h, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [map_smul, direction_inner, smul_eq_mul]
    change _ * (delta (forward (r,c)) a b : ℝ) = _
    simp only [delta, forward, rect, Int.cast_mul]
    ring
  simp_rw [map_sum, hc]
  have h := line_frame (fun i => x.val (i,b)) a
  rw [x.property.2, sub_zero] at h
  simp only [smul_eq_mul, mul_assoc, ← mul_sum, h]
  change p k * ((k : ℝ) * (k * x.val (a,b))) = _ * x.val (a,b)
  rw [p_formula, d]
  push_cast
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp

theorem energy (hk : 2 ≤ k) (n : ℕ) : DirichletIdentity k n ∧ FrameIdentity k :=
  ⟨dirichlet k n, frame hk⟩

end BirkhoffMix.Energy
