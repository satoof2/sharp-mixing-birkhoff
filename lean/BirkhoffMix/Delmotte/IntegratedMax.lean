module
public import BirkhoffMix.Delmotte.PoissonKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
noncomputable section
namespace BirkhoffMix.DelmotteGraph
open scoped Classical

variable {V : Type*} (G : DelmotteGraph V)

/-- Delmotte (3.16), with dK the time derivative. -/
def AdmissibleWeight (K dK : V → ℝ) : Prop :=
  (∀ x, 0 < K x) ∧ (∀ x, dK x ≤ 0) ∧
  ∀ x y, 0 < G.weight x y →
    (K x + K y)^2 ≤ (2 * K x - dK x) * (2 * K y - dK y)

def edgeRate (u K dK : V → ℝ) (x y : V) : ℝ :=
  G.weight x y * (2 * K x * u x * (u y - u x) + dK x * u x ^ 2)

theorem edgeRate_pair (u K dK : V → ℝ) (ha : G.AdmissibleWeight K dK) (x y : V) :
    G.edgeRate u K dK x y + G.edgeRate u K dK y x ≤ 0 := by
  unfold edgeRate
  rw [G.weight_symm y x, ← mul_add]
  rcases (G.weight_nonneg x y).eq_or_lt with he | hp
  · rw [← he, zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos hp.le
  have hx : 0 < 2 * K x - dK x := by linarith [ha.1 x, ha.2.1 x]
  apply (mul_le_mul_iff_of_pos_left hx).mp
  have hb := mul_le_mul_of_nonneg_right (ha.2.2 x y hp) (sq_nonneg (u y))
  linarith only [hb, sq_nonneg ((2 * K x - dK x) * u x - (K x + K y) * u y)]

/-- Absolute summability permits reversal of both endpoints on the infinite graph. -/
theorem edgeRate_nonpos (u K dK : V → ℝ) (ha : G.AdmissibleWeight K dK)
    (hs : Summable (Function.uncurry (G.edgeRate u K dK))) :
    (∑' x, ∑' y, G.edgeRate u K dK x y) ≤ 0 := by
  let f := G.edgeRate u K dK
  have hv : Summable (fun p : V × V ↦ f p.2 p.1) := hs.prod_symm
  have hn : (∑' p : V × V, (f p.1 p.2 + f p.2 p.1)) ≤ 0 :=
    tsum_nonpos fun p ↦ G.edgeRate_pair u K dK ha p.1 p.2
  have hf : Summable (fun p : V × V ↦ f p.1 p.2) := hs
  rw [hf.tsum_add hv, hf.tsum_prod, hv.tsum_prod] at hn
  change (∑' x, ∑' y, f x y) + (∑' y, ∑' x, f x y) ≤ 0 at hn
  rw [hs.tsum_comm] at hn
  change (∑' x, ∑' y, f x y) ≤ 0
  linarith

def heatRate (u : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighbors x, G.transition x y * u y - u x

theorem energy_deriv (u K : ℝ → V → ℝ) (dK : V → ℝ) (t : ℝ) (x : V)
    (hx : 0 < G.weight x x)
    (hu : HasDerivAt (fun b ↦ u b x) (G.heatRate (u t) x) t)
    (hk : HasDerivAt (fun b ↦ K b x) (dK x) t) :
    HasDerivAt (fun b ↦ G.mass x * (u b x ^ 2 * K b x))
      (∑' y, G.edgeRate (u t) (K t) dK x y) t := by
  have hz : ∀ y ∉ G.neighbors x, G.edgeRate (u t) (K t) dK x y = 0 := by
    intro y hy
    have he := le_antisymm (not_lt.mp (mt G.mem_neighbors.mpr hy)) (G.weight_nonneg x y)
    simp [edgeRate, he]
  rw [tsum_eq_sum hz]
  have hm : G.mass x * G.heatRate (u t) x =
      ∑ y ∈ G.neighbors x, G.weight x y * (u t y - u t x) := by
    unfold heatRate
    rw [mul_sub, Finset.mul_sum]
    simp only [transition, ← mul_assoc, mul_div_cancel₀ _ (G.mass_pos hx).ne',
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have he : (∑ y ∈ G.neighbors x, G.edgeRate (u t) (K t) dK x y) =
      2 * K t x * u t x * (G.mass x * G.heatRate (u t) x) +
      G.mass x * (dK x * u t x ^ 2) := by
    rw [hm, Finset.mul_sum, mass, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by unfold edgeRate; ring
  rw [he]
  convert ((hu.pow 2).mul hk).const_mul (G.mass x) using 1
  norm_num
  ring

/-- Integrated maximum principle on a closed time interval. The majorants
control the endpoint values and the differentiated edge series separately. -/
theorem integrated_max {a b : ℝ} (u K dK : ℝ → V → ℝ)
    (hl : ∀ x, 0 < G.weight x x)
    (hu : ∀ t ∈ Set.Icc a b, ∀ x, HasDerivAt (fun s ↦ u s x) (G.heatRate (u t) x) t)
    (hk : ∀ t ∈ Set.Icc a b, ∀ x, HasDerivAt (fun s ↦ K s x) (dK t x) t)
    (ha : ∀ t ∈ Set.Icc a b, G.AdmissibleWeight (K t) (dK t))
    {M : V → ℝ} {N : V × V → ℝ} (hm : Summable M) (hn : Summable N)
    (hem : ∀ t ∈ Set.Icc a b, ∀ x, ‖G.mass x * (u t x ^ 2 * K t x)‖ ≤ M x)
    (hen : ∀ t ∈ Set.Icc a b, ∀ x y, ‖G.edgeRate (u t) (K t) (dK t) x y‖ ≤ N (x,y)) :
    AntitoneOn (fun t ↦ ∑' x, G.mass x * (u t x ^ 2 * K t x)) (Set.Icc a b) := by
  let F (x : V) (t : ℝ) := G.mass x * (u t x ^ 2 * K t x)
  let R (x : V) (t : ℝ) := ∑' y, G.edgeRate (u t) (K t) (dK t) x y
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) (x : V) : HasDerivAt (F x) (R x t) t :=
    G.energy_deriv u K (dK t) t x (hl x) (hu t ht x) (hk t ht x)
  have hs (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Summable (Function.uncurry (G.edgeRate (u t) (K t) (dK t))) :=
    Summable.of_norm_bounded hn fun p ↦ hen t ht p.1 p.2
  have hder (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (fun s ↦ ∑' x, F x s) (∑' x, R x t) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g := F) (g' := R) hn.prod
      isOpen_Ioo isPreconnected_Ioo (fun x s h ↦ hd s (Set.Ioo_subset_Icc_self h) x)
      ?_ ht (Summable.of_norm_bounded hm (hem t (Set.Ioo_subset_Icc_self ht))) ht
    intro x s h
    have hi := Set.Ioo_subset_Icc_self h
    have hnorm : Summable (fun y ↦ ‖G.edgeRate (u s) (K s) (dK s) x y‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hen s hi x) (hn.prod_factor x)
    exact (norm_tsum_le_tsum_norm hnorm).trans
      (hnorm.tsum_le_tsum (hen s hi x) (hn.prod_factor x))
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · exact continuousOn_tsum (f := F) (fun x t ht ↦ (hd t ht x).continuousAt.continuousWithinAt)
      hm (fun x t ht ↦ hem t ht x)
  · rw [interior_Icc]
    exact fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hi := Set.Ioo_subset_Icc_self ht
    exact (hder t ht).deriv.trans_le (G.edgeRate_nonpos _ _ _ (ha t hi) (hs t hi))

/-- An exponential weight has spatial slope q and temporal decay c.
The edge condition allows both quadratic and hyperbolic choices of c. -/
def TiltRate (q c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ d : ℝ, d^2 ≤ q^2 → 2 + 2 * Real.cosh d ≤ (2+c)^2

theorem quadratic_rate {q : ℝ} (hq : q^2 ≤ 1) : TiltRate q (q^2) := by
  refine ⟨sq_nonneg q, ?_⟩
  intro d hd
  have hc : Real.cosh d ≤ 1 + q^2 := by
    refine (Real.cosh_le_exp_half_sq _).trans
      ((Real.exp_le_exp.mpr (show d^2 / 2 ≤ q^2 / 2 by linarith)).trans ?_)
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - q^2 / 2)]
    nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq)]
  nlinarith [sq_nonneg (q^2)]

def rateTilt (φ : V → ℝ) (q c t : ℝ) (x : V) : ℝ := Real.exp (q * φ x - c * t)

theorem rateTilt_deriv (φ : V → ℝ) (q c t : ℝ) (x : V) :
    HasDerivAt (fun s ↦ rateTilt φ q c s x) (-c * rateTilt φ q c t x) t := by
  simpa [rateTilt, mul_comm] using
    (((hasDerivAt_id' t).const_mul c).const_sub (q * φ x)).exp

private lemma exp_pair {a b q c : ℝ} (hd : (a-b)^2 ≤ q^2) (hc : TiltRate q c) :
    (Real.exp a + Real.exp b)^2 ≤ ((2+c) * Real.exp a) * ((2+c) * Real.exp b) := by
  have he : (Real.exp a + Real.exp b)^2 =
      (2 + 2 * Real.cosh (a-b)) * (Real.exp a * Real.exp b) := by
    rw [Real.cosh_eq, ← Real.exp_add, add_mul, mul_assoc, div_mul_eq_mul_div, add_mul,
      ← Real.exp_add, ← Real.exp_add]
    rw [show a-b+(a+b) = a+a by ring, show -(a-b)+(a+b) = b+b by ring]
    simp only [Real.exp_add]
    ring
  rw [he, mul_mul_mul_comm (2+c) (Real.exp a)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [sq] using hc.2 (a-b) hd

theorem rateTilt_admissible (φ : V → ℝ)
    (hφ : ∀ x y, 0 < G.weight x y → |φ x - φ y| ≤ 1)
    {q c : ℝ} (hc : TiltRate q c) (t : ℝ) :
    G.AdmissibleWeight (rateTilt φ q c t) (fun x ↦ -c * rateTilt φ q c t x) := by
  refine ⟨fun x ↦ Real.exp_pos _, fun x ↦ mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc.1) (Real.exp_pos _).le, ?_⟩
  intro x y hxy
  simp only [neg_mul, sub_neg_eq_add, ← add_mul, rateTilt]
  apply exp_pair _ hc
  rw [sub_sub_sub_cancel_right, ← mul_sub, mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hφ x y hxy) 2

/-- The quadratic specialization for the discrete reachable range. -/
def tilt (φ : V → ℝ) (q t : ℝ) (x : V) : ℝ := rateTilt φ q (q^2) t x

theorem tilt_deriv (φ : V → ℝ) (q t : ℝ) (x : V) :
    HasDerivAt (fun s ↦ tilt φ q s x) (-(q^2) * tilt φ q t x) t :=
  rateTilt_deriv φ q (q^2) t x

theorem tilt_admissible (φ : V → ℝ)
    (hφ : ∀ x y, 0 < G.weight x y → |φ x - φ y| ≤ 1)
    {q : ℝ} (hq : q^2 ≤ 1) (t : ℝ) :
    G.AdmissibleWeight (tilt φ q t) (fun x ↦ -(q^2) * tilt φ q t x) :=
  G.rateTilt_admissible φ hφ (quadratic_rate hq) t

private theorem edge_majorant (f : V → ℝ)
    (hf : Summable fun x ↦ G.mass x * f x ^ 2) :
    Summable (fun p : V × V ↦ G.weight p.1 p.2 * (f p.1 ^ 2 + f p.2 ^ 2)) := by
  have hs : Summable (fun p : V × V ↦ G.weight p.1 p.2 * f p.1 ^ 2) := by
    have hr (x : V) : HasSum (fun y ↦ G.weight x y * f x ^ 2) (G.mass x * f x ^ 2) := by
      apply HasSum.mul_right
      apply hasSum_sum_of_ne_finset_zero
      intro y hy
      exact le_antisymm (not_lt.mp (mt G.mem_neighbors.mpr hy)) (G.weight_nonneg x y)
    exact (summable_prod_of_nonneg (fun p ↦ mul_nonneg (G.weight_nonneg _ _)
      (sq_nonneg _))).mpr ⟨fun x ↦ (hr x).summable, hf.congr fun x ↦ (hr x).tsum_eq.symm⟩
  exact (hs.add hs.prod_symm).congr fun p ↦ by
    simp only [Prod.swap, mul_add, G.weight_symm p.2 p.1]

/-- A uniform L² envelope suffices for all truncated distance tilts. -/
theorem rateTilt_max {T q c B : ℝ} (u : ℝ → V → ℝ) (φ f : V → ℝ)
    (hl : ∀ x, 0 < G.weight x x)
    (hu : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (G.heatRate (u t) x) t)
    (hf : Summable fun x ↦ G.mass x * f x ^ 2)
    (hb : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ f x)
    (hφ : ∀ x y, 0 < G.weight x y → |φ x - φ y| ≤ 1)
    (hB : ∀ x, q * φ x ≤ B) (hc : TiltRate q c) :
    AntitoneOn (fun t ↦ ∑' x, G.mass x * (u t x ^ 2 * rateTilt φ q c t x)) (Set.Icc 0 T) := by
  have hc₀ := hc.1
  have hk (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : V) : rateTilt φ q c t x ≤ Real.exp B :=
    Real.exp_le_exp.mpr ((sub_le_self _ (mul_nonneg hc₀ ht.1)).trans (hB x))
  have hs (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : V) : u t x ^ 2 ≤ f x ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb t ht x) 2
  refine G.integrated_max u (rateTilt φ q c) (fun t x ↦ -c * rateTilt φ q c t x) hl hu
    (fun t _ x ↦ rateTilt_deriv φ q c t x) (fun t _ ↦ G.rateTilt_admissible φ hφ hc t)
    (hf.mul_right (Real.exp B)) ((G.edge_majorant f hf).mul_right ((3+c) * Real.exp B)) ?_ ?_
  · intro t ht x
    have hpos : 0 < rateTilt φ q c t x := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.mass_nonneg x) (by positivity)),
      mul_assoc (G.mass x) (f x ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hs t ht x) (hk t ht x)
      hpos.le (sq_nonneg _)) (G.mass_nonneg x)
  · intro t ht x y
    have hpos : 0 < rateTilt φ q c t x := Real.exp_pos _
    dsimp only
    rw [edgeRate, Real.norm_eq_abs, abs_mul, abs_of_nonneg (G.weight_nonneg x y),
      mul_assoc (G.weight x y)]
    apply mul_le_mul_of_nonneg_left _ (G.weight_nonneg x y)
    rw [show 2 * rateTilt φ q c t x * u t x * (u t y - u t x) +
          -c * rateTilt φ q c t x * u t x ^ 2 =
        (2 * u t x * u t y - (2 + c) * u t x ^ 2) * rateTilt φ q c t x by ring,
      abs_mul, abs_of_pos hpos, ← mul_assoc _ (3+c) (Real.exp B)]
    apply mul_le_mul _ (hk t ht x) hpos.le (by positivity)
    rw [abs_le]
    constructor <;> nlinarith only [hs t ht x, hs t ht y, sq_nonneg (u t x + u t y),
      sq_nonneg (u t x - u t y), sq_nonneg (u t x), sq_nonneg (u t y),
      mul_nonneg hc₀ (sq_nonneg (f y)), mul_nonneg hc₀ (sq_nonneg (u t x)),
      mul_le_mul_of_nonneg_left (hs t ht x) hc₀]

theorem tilt_max {T q B : ℝ} (u : ℝ → V → ℝ) (φ f : V → ℝ)
    (hl : ∀ x, 0 < G.weight x x)
    (hu : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (G.heatRate (u t) x) t)
    (hf : Summable fun x ↦ G.mass x * f x ^ 2)
    (hb : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ f x)
    (hφ : ∀ x y, 0 < G.weight x y → |φ x - φ y| ≤ 1)
    (hB : ∀ x, q * φ x ≤ B) (hq : q^2 ≤ 1) :
    AntitoneOn (fun t ↦ ∑' x, G.mass x * (u t x ^ 2 * tilt φ q t x)) (Set.Icc 0 T) :=
  G.rateTilt_max u φ f hl hu hf hb hφ hB (quadratic_rate hq)

/-- Energy reaching a separated finite set. A clipped distance potential
vanishes on the initial support and is constant on the target. -/
theorem separated_rate {T R q c : ℝ} (hT : 0 < T) (hq : 0 ≤ q) (hc : TiltRate q c)
    (u : ℝ → V → ℝ) (φ f : V → ℝ) (A S : Finset V)
    (hl : ∀ x, 0 < G.weight x x)
    (hu : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (G.heatRate (u t) x) t)
    (hf : Summable fun x ↦ G.mass x * f x ^ 2)
    (hb : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ f x)
    (hφ : ∀ x y, 0 < G.weight x y → |φ x - φ y| ≤ 1)
    (hR : ∀ x, φ x ≤ R) (ha : ∀ x ∈ A, φ x = 0)
    (hz : ∀ x ∉ A, u 0 x = 0) (hs : ∀ x ∈ S, φ x = R) :
    (∑ x ∈ S, G.mass x * u T x ^ 2) ≤
      (∑ x ∈ A, G.mass x * u 0 x ^ 2) * Real.exp (-(q*R - c*T)) := by
  have hc₀ := hc.1
  have ht : T ∈ Set.Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  have hm := G.rateTilt_max u φ f hl hu hf hb hφ
    (fun x ↦ mul_le_mul_of_nonneg_left (hR x) hq) hc
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) T from ⟨le_rfl,hT.le⟩) ht hT.le
  let F (x : V) := G.mass x * (u T x ^ 2 * rateTilt φ q c T x)
  have hn (x : V) : 0 ≤ F x :=
    mul_nonneg (G.mass_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hsum : Summable F := by
    refine Summable.of_nonneg_of_le hn ?_ (hf.mul_right (Real.exp (q * R)))
    intro x
    rw [mul_assoc (G.mass x)]
    apply mul_le_mul_of_nonneg_left _ (G.mass_nonneg _)
    exact mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb T ht x) 2)
      (Real.exp_le_exp.mpr ((sub_le_self _ (by positivity : 0 ≤ c * T)).trans
        (mul_le_mul_of_nonneg_left (hR x) hq))) (Real.exp_pos _).le (sq_nonneg _)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), Finset.sum_mul]
  refine le_trans ?_ ((hsum.sum_le_tsum S (fun x _ ↦ hn x)).trans (hm.trans ?_))
  · refine Finset.sum_le_sum fun x hx ↦ le_of_eq ?_
    simp only [F, rateTilt, hs x hx, mul_assoc]
  · dsimp only
    rw [tsum_eq_sum (s := A) (f := fun x ↦ G.mass x * (u 0 x ^ 2 * rateTilt φ q c 0 x))
      (fun x hx ↦ by simp [hz x hx])]
    exact Finset.sum_le_sum fun x hx ↦ by simp [rateTilt, ha x hx]

theorem separated_energy {T R : ℝ} (hT : 0 < T) (hr : 0 ≤ R) (hrt : R ≤ 2*T)
    (u : ℝ → V → ℝ) (φ f : V → ℝ) (A S : Finset V)
    (hl : ∀ x, 0 < G.weight x x)
    (hu : ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (G.heatRate (u t) x) t)
    (hf : Summable fun x ↦ G.mass x * f x ^ 2)
    (hb : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ f x)
    (hφ : ∀ x y, 0 < G.weight x y → |φ x - φ y| ≤ 1)
    (hR : ∀ x, φ x ≤ R) (ha : ∀ x ∈ A, φ x = 0)
    (hz : ∀ x ∉ A, u 0 x = 0) (hs : ∀ x ∈ S, φ x = R) :
    (∑ x ∈ S, G.mass x * u T x ^ 2) ≤
      (∑ x ∈ A, G.mass x * u 0 x ^ 2) * Real.exp (-(R^2 / (4*T))) := by
  let q := R / (2*T)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr hrt
  have hq2 : q^2 ≤ 1 := by nlinarith
  have he : q * R - q^2 * T = R^2 / (4*T) := by unfold q; field_simp; ring
  rw [← he]
  exact G.separated_rate hT hq (quadratic_rate hq2) u φ f A S hl hu hf hb hφ hR ha hz hs

theorem separating_potential (A S : Finset V) (hA : A.Nonempty) (R : ℝ) (hr : 0 ≤ R)
    (hd : ∀ x ∈ A, ∀ y ∈ S, R ≤ (G.distance x y : ℝ)) :
    ∃ φ : V → ℝ, (∀ x y, 0 < G.weight x y → |φ x - φ y| ≤ 1) ∧
      (∀ x, φ x ≤ R) ∧ (∀ x ∈ A, φ x = 0) ∧ (∀ y ∈ S, φ y = R) := by
  let d (y : V) := A.inf' hA (fun x ↦ (G.distance x y : ℝ))
  have hstep (y z : V) (h : 0 < G.weight y z) : d z ≤ d y + 1 := by
    obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_inf' hA (fun x ↦ (G.distance x y : ℝ))
    have ht : G.distance x z ≤ G.distance x y + G.distance y z :=
      G.connected_graph.dist_triangle
    have hb := ht.trans (Nat.add_le_add_left (G.distance_le_one (G.mem_neighbors.mpr h)) _)
    unfold d
    rw [he]
    exact (Finset.inf'_le (fun w ↦ (G.distance w z : ℝ)) hx).trans (by exact_mod_cast hb)
  refine ⟨fun x ↦ min R (d x), ?_, fun _ ↦ min_le_left _ _, ?_, ?_⟩
  · intro x y h
    have hxy := hstep x y h
    have hyx := hstep y x (by rwa [G.weight_symm])
    rw [abs_le]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  · intro x hx
    have he : d x = 0 := by
      apply le_antisymm
      · exact (Finset.inf'_le (fun w ↦ (G.distance w x : ℝ)) hx).trans
          (by simp [distance])
      · exact Finset.le_inf' _ _ (fun _ _ ↦ by positivity)
    simp only [he, min_eq_right hr]
  · exact fun y hy ↦ min_eq_left (Finset.le_inf' _ _ (fun x hx ↦ hd x hx y hy))

end BirkhoffMix.DelmotteGraph

namespace BirkhoffMix.InfiniteGraphHyp

variable {V : Type*} {G : DelmotteGraph V} {D P α : ℝ}
    (h : InfiniteGraphHyp G D P α)
include h

theorem poisson_envelope {T : ℝ} (hT : 0 ≤ T) (y : V) :
    ∃ f : V → ℝ, Summable (fun x ↦ G.mass x * f x ^ 2) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, |G.poisson t x y| ≤ f x := by
  refine ⟨fun x ↦ Real.exp T * G.poisson T x y, ?_, ?_⟩
  · have hs := (h.poisson_hasSum hT y).summable.mul_left (G.mass y)
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (G.mass_nonneg x) (sq_nonneg _))
      ?_ (hs.mul_left (Real.exp T ^ 2))
    intro x
    have hn := poisson_nonneg G hT x y
    have hu : G.poisson T x y ≤ 1 :=
      ((h.poisson_hasSum hT x).summable.le_tsum y
        (fun z _ ↦ poisson_nonneg G hT x z)).trans_eq (h.poisson_hasSum hT x).tsum_eq
    rw [mul_pow, mul_left_comm, h.poisson_balance T y x]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by nlinarith : G.poisson T x y ^ 2 ≤ G.poisson T x y) (G.mass_nonneg x))
      (sq_nonneg _)
  · intro t ht x
    rw [abs_of_nonneg (poisson_nonneg G ht.1 x y)]
    unfold DelmotteGraph.poisson
    dsimp only
    rw [← tsum_mul_left]
    have hs (b : ℝ) (hb : 0 ≤ b) : Summable (fun n ↦ poissonWeight b n * G.power n x y) :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (poissonWeight_nonneg hb n) (power_nonneg G n x y))
        (fun n ↦ mul_le_of_le_one_right (poissonWeight_nonneg hb n) (h.power_le_one n x y))
        (poissonWeight_sum b).summable
    apply (hs t ht.1).tsum_le_tsum _ ((hs T hT).mul_left _)
    intro n
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (power_nonneg G _ _ _)
    unfold poissonWeight
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity))
      (div_nonneg (pow_nonneg ht.1 _) (by positivity)) zero_le_one

/-- Uniform square-integrable envelope for the finite initial data used in
the separated-set argument, including signed coefficients. -/
theorem finite_poisson_envelope {T : ℝ} (hT : 0 ≤ T) (A : Finset V) (g : V → ℝ) :
    ∃ f : V → ℝ, Summable (fun x ↦ G.mass x * f x ^ 2) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, |∑ y ∈ A, g y * G.poisson t x y| ≤ f x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | @insert y A hy ih =>
    obtain ⟨f, hf, hb⟩ := ih
    obtain ⟨p, hp, hq⟩ := h.poisson_envelope hT y
    refine ⟨fun x ↦ |g y| * p x + f x, ?_, ?_⟩
    · refine Summable.of_nonneg_of_le
        (fun x ↦ mul_nonneg (G.mass_nonneg x) (sq_nonneg _)) ?_
        (((hp.mul_left (g y ^ 2)).add hf).mul_left 2)
      intro x
      have he := mul_nonneg (G.mass_nonneg x) (sq_nonneg (|g y| * p x - f x))
      simp only [sub_sq, mul_pow, sq_abs] at he
      simp only [add_sq, mul_pow, sq_abs]
      linarith
    · intro t ht x
      rw [Finset.sum_insert hy]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq t ht x) (abs_nonneg _))
        (hb t ht x))

theorem poisson_separated_rate {T R q c : ℝ} (hT : 0 < T) (hr : 0 ≤ R)
    (hq : 0 ≤ q) (hc : DelmotteGraph.TiltRate q c)
    (A S : Finset V) (g : V → ℝ)
    (hd : ∀ x ∈ A, ∀ y ∈ S, R ≤ (G.distance x y : ℝ)) :
    (∑ x ∈ S, G.mass x * (∑ y ∈ A, g y * G.poisson T x y) ^ 2) ≤
      (∑ x ∈ A, G.mass x * g x ^ 2) * Real.exp (-(q*R - c*T)) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  let u (t : ℝ) (x : V) := ∑ y ∈ A, g y * G.poisson t x y
  obtain ⟨φ, hφ, hR, ha, hs⟩ := G.separating_potential A S hA R hr hd
  obtain ⟨f, hf, hb⟩ := h.finite_poisson_envelope hT.le A g
  have hi (x : V) : u 0 x = if x ∈ A then g x else 0 := by
    simp [u, poisson_zero, mul_ite]
  have hu (t : ℝ) (_ht : t ∈ Set.Icc 0 T) (x : V) :
      HasDerivAt (fun s ↦ u s x) (G.heatRate (u t) x) t := by
    have he : G.heatRate (u t) x =
        ∑ y ∈ A, g y * ((∑ z ∈ G.neighbors x, G.transition x z * G.poisson t z y) -
          G.poisson t x y) := by
      simp only [DelmotteGraph.heatRate, u, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm (g _) (G.transition x _)]
    rw [he]
    exact HasDerivAt.fun_sum fun y _ ↦ (h.poisson_deriv t x y).const_mul (g y)
  have he := G.separated_rate hT hq hc u φ f A S (fun x ↦ (h.loops x).1)
    hu hf hb hφ hR ha (fun x hx ↦ by simp [hi, hx]) hs
  rw [Finset.sum_congr (s₁ := A) (s₂ := A) (f := fun x ↦ G.mass x * u 0 x ^ 2)
    (g := fun x ↦ G.mass x * g x ^ 2) rfl (fun x hx ↦ by simp [hi, hx])] at he
  exact he

theorem poisson_separated {T R : ℝ} (hT : 0 < T) (hr : 0 ≤ R) (hrt : R ≤ 2*T)
    (A S : Finset V) (g : V → ℝ)
    (hd : ∀ x ∈ A, ∀ y ∈ S, R ≤ (G.distance x y : ℝ)) :
    (∑ x ∈ S, G.mass x * (∑ y ∈ A, g y * G.poisson T x y) ^ 2) ≤
      (∑ x ∈ A, G.mass x * g x ^ 2) * Real.exp (-(R^2 / (4*T))) := by
  let q := R / (2*T)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr hrt
  have hq2 : q^2 ≤ 1 := by nlinarith
  have he : q * R - q^2 * T = R^2 / (4*T) := by unfold q; field_simp; ring
  rw [← he]
  exact h.poisson_separated_rate hT hr hq (DelmotteGraph.quadratic_rate hq2) A S g hd

end BirkhoffMix.InfiniteGraphHyp
