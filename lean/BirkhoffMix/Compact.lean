module
public import BirkhoffMix.Transfer

@[expose] public section
noncomputable section
namespace BirkhoffMix
open Filter Real Finset
open scoped Classical Topology
variable {k n m : ℕ}

def walkDensity (m : ℕ) (x y : Table k n) :=
  (Fintype.card (Table k n) : ℝ) * (K k n ^ m) x y

def shellWeight (k : ℕ) (c : ℝ) (j : ℕ) :=
  ((j : ℝ)+2)^d k * exp (-c * (j : ℝ)^2)

def GaussianTail (k : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Summable (shellWeight k c) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m → ∀ z : Table k n, ∀ R : ℝ, 0 ≤ R →
      (∑ w : Table k n with R * sqrt m < ((graph k n).dist z w : ℝ), (K k n ^ m) z w) ≤
        C * ∑' j : ℕ, shellWeight k c (j + ⌊R⌋₊)

/-- Uniform tightness at the diffusive scale, including a single step. -/
theorem GaussianTail.small (h : GaussianTail k) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m → ∀ z : Table k n,
      (∑ w : Table k n with R * sqrt m < ((graph k n).dist z w : ℝ), (K k n ^ m) z w) < ε := by
  obtain ⟨c,C,_,_,_,H⟩ := h
  have ht := (tendsto_sum_nat_add (shellWeight k c)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨j,by positivity,fun n hn m hm z => ?_⟩
  have hb := H n hn m hm z j (by positivity)
  rw [Nat.floor_natCast] at hb
  exact hb.trans_lt hj'

namespace WalkCompact

lemma shell_summable (k : ℕ) {c : ℝ} (hc : 0 < c) : Summable (shellWeight k c) := by
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun j => by unfold shellWeight; positivity) ?_
    ((summable_nat_add_iff 1).mpr ((summable_pow_mul_exp_neg_nat_mul (d k) hc).mul_left (3^d k)))
  intro j
  have h : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by simp
  unfold shellWeight
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith) (by linarith)))
    (exp_pos _).le (by positivity)

lemma shell_bound (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m →
      ∀ (z : Table k n) (j : ℕ) (S : Finset (Table k n)),
      (∀ w ∈ S, ⌊((graph k n).dist z w : ℝ) / sqrt m⌋₊ = j) →
      ∑ w ∈ S, (K k n ^ m) z w ≤ C * shellWeight k c j := by
  obtain ⟨c,C,hc,hC,hg⟩ := h.gaussian_bounds
  obtain ⟨M,hM,hv⟩ := graphVolume_compare hk
  refine ⟨c,M*C,hc,mul_pos (by linarith) hC,?_⟩
  intro n hn m hm z j S hs
  let V := graphVolume z (sqrt m)
  have hp : 0 < V := lt_of_lt_of_le zero_lt_one (graphVolume_one_le z (sqrt_nonneg _))
  have hm' : 0 < (m : ℝ) := by positivity
  have hsq := sqrt_pos.mpr hm'
  have hcard : (S.card : ℝ) ≤ M * ((j : ℝ)+2)^d k * V := by
    refine le_trans ?_ (hv (j+2) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      n hn z z ((j+2)*sqrt m) (sqrt m) (by positivity) hsq.le le_rfl)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    rw [mem_graphBall]
    have hh := Nat.lt_floor_add_one (((graph k n).dist z w : ℝ) / sqrt m)
    rw [hs w hw] at hh
    exact (div_le_iff₀ hsq).mp (by linarith)
  have hb (w) (hw : w ∈ S) : (K k n ^ m) z w ≤ C / V * exp (-c * (j : ℝ)^2) := by
    obtain ⟨h₁,h₂⟩ := hg n hn m hm z w
    rcases le_or_gt ((graph k n).dist z w) m with hd|hd
    · have hj : (j : ℝ) ≤ ((graph k n).dist z w : ℝ) / sqrt m := by
        rw [← hs w hw]
        exact Nat.floor_le (by positivity)
      have hh := pow_le_pow_left₀ (by positivity) hj 2
      rw [div_pow,sq_sqrt hm'.le] at hh
      exact (h₁ hd).2.trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by linarith))) (by positivity))
    rw [h₂ hd]
    positivity
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  unfold shellWeight
  field_simp

theorem gaussian_tail (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k) : GaussianTail k := by
  obtain ⟨c,C,hc,hC,hb⟩ := shell_bound h hk
  have hs := shell_summable k hc
  refine ⟨c,C,hc,hC,hs,?_⟩
  intro n hn m hm z R _
  let S := univ.filter fun w => R * sqrt m < ((graph k n).dist z w : ℝ)
  let g := fun w => ⌊((graph k n).dist z w : ℝ) / sqrt m⌋₊
  let f := fun w => g w - ⌊R⌋₊
  have he := sum_fiberwise_of_maps_to (s := S) (t := S.image f)
    (g := f) (fun w hw => mem_image_of_mem f hw) (fun w => (K k n ^ m) z w)
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((hs.comp_injective (show Function.Injective (fun j : ℕ => j + ⌊R⌋₊) from
      fun _ _ he => Nat.add_right_cancel he)).sum_le_tsum (S.image f)
        (fun j _ => by simp only [shellWeight]; positivity)) hC.le)
  rw [mul_sum]
  refine sum_le_sum fun j _ => hb n hn m hm z (j + ⌊R⌋₊) _ ?_
  intro w hw
  obtain ⟨hw,hj⟩ := mem_filter.mp hw
  have hR : ⌊R⌋₊ ≤ g w := Nat.floor_mono
    ((lt_div_iff₀ (by positivity : 0 < sqrt m)).mpr (mem_filter.mp hw).2).le
  rw [← hj]
  exact (Nat.sub_add_cancel hR).symm


/-- Uniform two-sided bounds with no upper time cutoff needed. -/
theorem two_sided (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a * (n : ℝ)^2 ≤ m →
      ∀ x y : Table k n, l ≤ walkDensity m x y ∧ walkDensity m x y ≤ L := by
  obtain ⟨c,C,hc,hC,hg⟩ := h.gaussian_bounds
  obtain ⟨M,hM,hv⟩ := graphVolume_compare hk
  let A := max 1 ((k : ℝ) / sqrt a)
  have ha' : 0 < sqrt a := sqrt_pos.mpr ha
  have hA : 1 ≤ A := le_max_left _ _
  have hA' : 0 < A := by linarith
  have hM' : 0 < M := by linarith
  refine ⟨c * exp (-C*A^2), M * A^d k * C, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((k : ℝ)/a))] with n hn hna m hm x y
  have hn' : 0 < (n : ℝ) := by positivity
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hD : ((graph k n).diam : ℝ) ≤ (k : ℝ)*n := by exact_mod_cast graph_diam_le k n
  have hd : ((graph k n).dist x y : ℝ) ≤ (k : ℝ)*n :=
    (Nat.cast_le.mpr (SimpleGraph.dist_le_diam
      (SimpleGraph.connected_iff_ediam_ne_top.mp (graph_connected k n)))).trans hD
  have hkn : (k : ℝ)*n ≤ m := by
    have h₁ := (div_le_iff₀ ha).mp hna
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h₁ hn'.le]) hm
  have hs : sqrt a * n ≤ sqrt m := (le_sqrt (by positivity) hm'.le).mpr
    (by rw [mul_pow, sq_sqrt ha.le]; exact hm)
  have he : (k : ℝ)*n ≤ A * sqrt m := by
    have hl := (div_le_iff₀ ha').mp (show (k : ℝ)/sqrt a ≤ A from le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right hl hn'.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs hA'.le)
  have hq : ((graph k n).dist x y : ℝ)^2 / m ≤ A^2 := by
    rw [div_le_iff₀ hm']
    exact (pow_le_pow_left₀ (by positivity) (hd.trans he) 2).trans_eq
      (by rw [mul_pow,sq_sqrt hm'.le])
  have hb := (hg n hn m (by exact_mod_cast hm') x y).1 (by exact_mod_cast hd.trans hkn)
  let V := graphVolume x (sqrt m)
  let N := (Fintype.card (Table k n) : ℝ)
  have hp : 0 < V := lt_of_lt_of_le zero_lt_one (graphVolume_one_le x (sqrt_nonneg _))
  have hnv : V ≤ N := Nat.cast_le.mpr (card_le_univ _)
  have hvn := hv A hA n hn x x (k*n) (sqrt m) (by positivity) (by positivity) he
  rw [graphVolume_eq_card x hD] at hvn
  have hu : N * (C/V) ≤ M*A^d k*C := by
    refine (mul_le_mul_of_nonneg_right hvn (show 0 ≤ C/V by positivity)).trans_eq ?_
    change _ * V * (C/V) = _
    field_simp
  have hl : c ≤ N * (c/V) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hnv hc.le
  unfold walkDensity
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.1 (by positivity))
    rw [← mul_assoc]
    exact mul_le_mul hl (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hq (by linarith)))
      (exp_pos _).le (by positivity)
  · refine (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact le_trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))) hu


lemma density_symm (m : ℕ) (x y : Table k n) : walkDensity m x y = walkDensity m y x := by
  have he : (K k n).transpose = K k n := by ext i j; exact K_symm j i
  have e : (K k n ^ m).transpose = K k n ^ m := by rw [Matrix.transpose_pow,he]
  exact congrArg (fun M : Matrix (Table k n) (Table k n) ℝ =>
    (Fintype.card (Table k n) : ℝ) * M y x) e

def caloric (w : Table k n) (t : ℤ) (x : Table k n) := walkDensity t.toNat x w

lemma update (w x : Table k n) {t : ℤ} (ht : 0 ≤ t) :
    caloric w (t+1) x = ∑ y, K k n x y * caloric w t y := by
  unfold caloric walkDensity
  rw [show (t+1).toNat = t.toNat+1 by omega, pow_succ', Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun y _ => by ring

def Box (w x : Table k n) (t : ℤ) (R l b : ℝ) : Prop :=
  ∀ s : ℤ, (t : ℝ)-R^2 ≤ s → (s : ℝ) ≤ t → ∀ y : Table k n,
    ((graph k n).dist x y : ℝ) ≤ R → l ≤ caloric w s y ∧ caloric w s y ≤ b

private lemma compare {C R : ℝ} (hp : TablePHI k n CylinderRatios.lattice C)
    (hR : 2 ≤ R) {t : ℤ} {x : Table k n} {u : ℤ → Table k n → ℝ}
    (h : FiniteLocalSolution x (2*R) ((t : ℝ)-(2*R)^2) t u)
    {s : ℤ} (hs : (t : ℝ)-R^2 ≤ s) (hs' : (s : ℝ) ≤ t) {y : Table k n}
    (hy : ((graph k n).dist x y : ℝ) ≤ R) :
    u ⌊(t : ℝ)-2*R^2⌋ x ≤ C * u s y := by
  let i := ⌊(t : ℝ)-2*R^2⌋
  have hi : (i : ℝ) ≤ (t : ℝ)-2*R^2 := Int.floor_le _
  have hi' : (t : ℝ)-2*R^2 < (i : ℝ)+1 := Int.lt_floor_add_one _
  have hh : R ≤ R^2 := by nlinarith
  have gap : ((graph k n).dist x y : ℝ) ≤ (s : ℝ) - i := by linarith
  refine hp x (2*R) ((t : ℝ)-(2*R)^2) u (by linarith) ?_ i s x y ?_ ?_ ?_ ?_ ?_ ?_
    (by exact_mod_cast gap)
  · simpa [CylinderRatios.lattice] using h
  all_goals simp only [CylinderRatios.lattice, SimpleGraph.dist_self, Nat.cast_zero]; linarith

lemma contract {C R l b : ℝ} (hp : TablePHI k n CylinderRatios.lattice C) (hC : 0 < C)
    {w x : Table k n} {t : ℤ} (hR : 2 ≤ R) (ht : (4*R)^2 ≤ (t : ℝ))
    (h : Box w x t (4*R) l b) :
    ∃ l' b', Box w x t R l' b' ∧ b'-l' = (1 - 1/C)*(b-l) := by
  let S := (t : ℝ)-(2*R)^2
  have h0 (i : ℤ) (hi : S ≤ (i : ℝ)) : 0 ≤ i := by
    have : (0 : ℝ) ≤ i := by unfold S at hi; nlinarith [sq_nonneg R]
    exact_mod_cast this
  have localB (i : ℤ) (y : Table k n) (hi : S ≤ (i : ℝ)) (hi' : (i : ℝ) ≤ t)
      (hy : ((graph k n).dist x y : ℝ) ≤ 2*R+1) :
      l ≤ caloric w i y ∧ caloric w i y ≤ b :=
    h i (by unfold S at hi; nlinarith [sq_nonneg R]) hi' y (by linarith)
  have lo : FiniteLocalSolution x (2*R) S t (fun i y => caloric w i y - l) := by
    refine ⟨fun i y hi hi' hy => sub_nonneg.mpr (localB i y hi hi' hy).1,?_⟩
    intro i y hi _ _
    simp only [update w y (h0 i hi),mul_sub,sum_sub_distrib,← sum_mul,K_sum,one_mul]
  have up : FiniteLocalSolution x (2*R) S t (fun i y => b - caloric w i y) := by
    refine ⟨fun i y hi hi' hy => sub_nonneg.mpr (localB i y hi hi' hy).2,?_⟩
    intro i y hi _ _
    simp only [update w y (h0 i hi),mul_sub,sum_sub_distrib,← sum_mul,K_sum,one_mul]
  let p := caloric w ⌊(t : ℝ)-2*R^2⌋ x
  refine ⟨l+(p-l)/C,b-(b-p)/C,?_,by ring⟩
  intro s hs hs' y hy
  constructor
  · have H : p-l ≤ C * (caloric w s y-l) := compare hp hR lo hs hs' hy
    linarith [(div_le_iff₀ hC).mpr (H.trans_eq (mul_comm _ _))]
  · have H : b-p ≤ C * (b-caloric w s y) := compare hp hR up hs hs' hy
    linarith [(div_le_iff₀ hC).mpr (H.trans_eq (mul_comm _ _))]

lemma contract_iter {C R l b : ℝ} (hp : TablePHI k n CylinderRatios.lattice C)
    (hC : 0 < C) {w x : Table k n} {t : ℤ} (hR : 2 ≤ R) (j : ℕ)
    (ht : (4^j*R)^2 ≤ (t : ℝ)) (h : Box w x t (4^j*R) l b) :
    ∃ l' b', Box w x t R l' b' ∧ b'-l' = (1 - 1/C)^j*(b-l) := by
  induction j generalizing l b with
  | zero => exact ⟨l,b,by simpa using h,by simp⟩
  | succ j ih =>
    rw [pow_succ' (4:ℝ) j,mul_assoc] at ht h
    have hr : 2 ≤ 4^j*R := by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := j)]
    obtain ⟨l₁,b₁,h₁,e₁⟩ := contract hp hC hr ht h
    obtain ⟨l₂,b₂,h₂,e₂⟩ := ih (by nlinarith [sq_nonneg (4^j*R)]) h₁
    exact ⟨l₂,b₂,h₂,by rw [e₂,e₁,pow_succ,mul_assoc]⟩


def value (t : ℝ) (x w : Table k n) := walkDensity ⌊(n : ℝ)^2*t⌋₊ x w

lemma value_eq (t : ℝ) (x w : Table k n) :
    value t x w = caloric w ⌊(n : ℝ)^2*t⌋ x := by
  simp [value,caloric,Int.floor_toNat]

lemma phi_one {C : ℝ} (hp : TablePHI k 1 CylinderRatios.lattice C) : 1 ≤ C := by
  have h : FiniteLocalSolution (vertex k 1) (2*2) ((16 : ℤ) - (2*(2:ℝ))^2) 16
      (fun _ _ => 1) := by
    constructor
    · intros; norm_num
    · intro i y _ _ _; simp [K_sum]
  have hh := compare (t := 16) (s := 16) (y := vertex k 1) hp (le_refl 2) h
    (by norm_num) le_rfl (by simp)
  simpa using hh

lemma terminal_box {a L : ℝ} (ha : 0 < a) {t : ℝ} (ht : a ≤ t)
    (hn : 1 ≤ a/4 * (n : ℝ)^2)
    (hu : ∀ m : ℕ, a/4 * (n : ℝ)^2 ≤ m → ∀ x w : Table k n,
      0 ≤ walkDensity m x w ∧ walkDensity m x w ≤ L)
    (w x : Table k n) :
    (sqrt (a/4)*n)^2 ≤ (⌊(n : ℝ)^2*t⌋ : ℝ) ∧
    Box w x ⌊(n : ℝ)^2*t⌋ (sqrt (a/4)*n) 0 L := by
  have hsq : (sqrt (a/4)*n)^2 = a/4 * (n : ℝ)^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
  have hg : a/4 * (n : ℝ)^2 ≤ (⌊(n : ℝ)^2*t⌋ : ℝ) - (sqrt (a/4)*n)^2 := by
    rw [hsq]
    linarith [Int.lt_floor_add_one ((n : ℝ)^2*t), mul_le_mul_of_nonneg_left ht (sq_nonneg (n : ℝ))]
  refine ⟨by linarith,?_⟩
  intro i hi _ y _
  exact hu i.toNat ((hg.trans hi).trans (by exact_mod_cast Int.self_le_toNat i)) y w

lemma eventually_large {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ a * (n : ℝ)^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/a)),
    eventually_gt_atTop 0] with n hn hn'
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn'
  nlinarith [(div_le_iff₀ ha).mp hn, mul_nonneg ha.le (show 0 ≤ (n:ℝ)^2-n by nlinarith)]

/-- One PHI iteration handles space and time together. The one-unit rounding
loss in the two floor times fits into half the terminal time window. -/
theorem one_modulus (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k)
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, a ≤ s → s ≤ t → t-s ≤ δ →
      ∀ x y w : Table k n, dist (embed x) (embed y) ≤ δ →
        dist (value t x w) (value s y w) < ε := by
  obtain ⟨l,L,hl,hL,hb⟩ := two_sided h hk (show 0 < a/4 by positivity)
  obtain ⟨C,hC,hp⟩ := h.lattice_phi
  have hc := phi_one (hp 1 one_pos)
  have hr : 0 ≤ 1 - 1/C := sub_nonneg.mpr ((div_le_iff₀ hC).mpr (by linarith))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr
    (show 1 - 1/C < 1 from sub_lt_self _ (by positivity))).mul_const L
  rw [zero_mul] at hlim
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  let b := sqrt (a/4) / 4^j
  have hb' : 0 < b := by unfold b; positivity
  let δ := min (b^2/2) (b / ((k : ℝ)/2))
  have hk' : 0 < (k : ℝ)/2 := by positivity
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  filter_upwards [hb, eventually_large (show 0 < a/4 by positivity), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/b))]
    with n hn hna hn' hnb s t hs hst hδ x y w hxy
  let R := b * n
  have hR : 2 ≤ R := ((div_le_iff₀ hb').mp hnb).trans_eq (mul_comm _ _)
  have box := terminal_box (L := L) ha (hs.trans hst) hna (fun m hm z v =>
    ⟨hl.le.trans (hn m hm z v).1,(hn m hm z v).2⟩) w x
  have eq : sqrt (a/4)*n = 4^j * R := by
    unfold R b
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rw [eq] at box
  obtain ⟨l',b',H,E⟩ := contract_iter (hp n hn') hC hR j box.1 box.2
  have dt : (⌊(n : ℝ)^2*t⌋ : ℝ) - R^2 ≤ (⌊(n : ℝ)^2*s⌋ : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left (hδ.trans (min_le_left _ _)) (sq_nonneg (n : ℝ))
    have h₂ : (n : ℝ)^2 * (b^2/2) = R^2/2 := by unfold R; ring
    rw [h₂] at h₁
    nlinarith [Int.floor_le ((n:ℝ)^2*t), Int.lt_floor_add_one ((n:ℝ)^2*s)]
  have ds : (⌊(n : ℝ)^2*s⌋ : ℝ) ≤ (⌊(n : ℝ)^2*t⌋ : ℝ) :=
    Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left hst (sq_nonneg _)))
  have dx : ((graph k n).dist x y : ℝ) ≤ R := by
    have H := (pathMetric k n x y).2
    rw [GraphPI.raw_eq_smul hn', GraphPI.raw_eq_smul hn', dist_smul₀, Real.norm_natCast] at H
    have H' := (le_div_iff₀ hk').mp (hxy.trans (min_le_right _ _))
    unfold R
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_right H' (Nat.cast_nonneg (α := ℝ) n)])
  have X := H ⌊(n:ℝ)^2*t⌋ (sub_le_self _ (sq_nonneg _)) le_rfl x (by simp; linarith)
  have Y := H _ dt ds y dx
  rw [value_eq,value_eq,Real.dist_eq,abs_lt]
  constructor <;> linarith


lemma value_symm (t : ℝ) (x y : Table k n) : value t x y = value t y x :=
  density_symm _ _ _

theorem modulus (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k)
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, a ≤ s → a ≤ t → dist s t ≤ δ →
      ∀ x y w z : Table k n, dist (embed x) (embed y) ≤ δ → dist (embed w) (embed z) ≤ δ →
        dist (value s x w) (value t y z) < ε := by
  obtain ⟨δ,hd,H⟩ := one_modulus h hk ha (half_pos he)
  refine ⟨δ,hd,?_⟩
  filter_upwards [H] with n hn s t hs ht hst x y w z hxy hwz
  refine (dist_triangle _ (value t y w) _).trans_lt ?_
  rw [← add_halves ε]
  apply add_lt_add
  · rcases le_total s t with h₁|h₁
    · rw [dist_comm]
      exact hn s t hs h₁ ((le_abs_self _).trans (by rwa [← Real.dist_eq,dist_comm])) y x w
        ((dist_comm _ _).trans_le hxy)
    exact hn t s ht h₁ ((le_abs_self _).trans (by rwa [← Real.dist_eq])) x y w hxy
  rw [value_symm t y w, value_symm t y z]
  exact hn t t ht le_rfl (by linarith) w z y hwz

abbrev Space (k : ℕ) := ℝ × E k × E k

def region (k : ℕ) (a : ℝ) : Set (Space k) :=
  Set.Ici a ×ˢ (Body k 1 ×ˢ Body k 1)

def slab (k : ℕ) (a b : ℝ) : Set (Space k) :=
  Set.Icc a b ×ˢ (Body k 1 ×ˢ Body k 1)

lemma compact_slab (k : ℕ) (a b : ℝ) : IsCompact (slab k a b) :=
  isCompact_Icc.prod ((compact_body k 1).prod (compact_body k 1))

def nearest (n : ℕ) (x : E k) : Table k n :=
  (univ.exists_min_image (fun y : Table k n => dist (embed y) x)
    ⟨vertex k n,mem_univ _⟩).choose

lemma nearest_le (x : E k) (y : Table k n) :
    dist (embed (nearest n x)) x ≤ dist (embed y) x :=
  (univ.exists_min_image (fun y : Table k n => dist (embed y) x)
    ⟨vertex k n,mem_univ _⟩).choose_spec.2 y (mem_univ _)

lemma nearest_embed (hn : 1 ≤ n) (x : Table k n) : nearest n (embed x) = x :=
  embed_injective k hn (dist_eq_zero.mp (le_antisymm
    ((nearest_le (embed x) x).trans_eq (dist_self _)) dist_nonneg))

def approximant (n : ℕ) (p : Space k) :=
  value p.1 (nearest n p.2.1) (nearest n p.2.2)

lemma approx_modulus (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k)
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ region k a, ∀ y ∈ region k a,
      dist x y < δ → dist (approximant n x) (approximant n y) < ε := by
  obtain ⟨δ,hd,H⟩ := modulus h hk ha he
  obtain ⟨C,_,hc⟩ := coverRadius (show 1 ≤ k by omega)
  have hl : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨δ/3,by positivity,?_⟩
  filter_upwards [H, eventually_ge_atTop 1,
    hl.eventually (gt_mem_nhds (show 0 < δ/3 by positivity))] with n hn hn' hδ
  have near (x) (hx : x ∈ Body k 1) : dist (embed (nearest n x)) x < δ/3 := by
    obtain ⟨y,hy⟩ := hc n hn' x hx
    exact (nearest_le x y).trans_lt (hy.trans_lt hδ)
  have pair (x) (hx : x ∈ Body k 1) (y) (hy : y ∈ Body k 1) (he : dist x y < δ/3) :
      dist (embed (nearest n x)) (embed (nearest n y)) ≤ δ := by
    refine (dist_triangle4 _ x y _).trans ?_
    rw [dist_comm y]
    linarith [near x hx, near y hy]
  intro x hx y hy hxy
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hxy
  exact hn _ _ hx.1 hy.1 (by linarith [hxy.1]) _ _ _ _
    (pair _ hx.2.1 _ hy.2.1 hxy.2.1) (pair _ hx.2.2 _ hy.2.2 hxy.2.2)

lemma approx_bounds (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k)
    {a : ℝ} (ha : 0 < a) :
    ∃ l L : ℝ, 0 < l ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ region k a,
      approximant n x ∈ Set.Icc l L := by
  obtain ⟨l,L,hl,_,H⟩ := two_sided h hk (show 0 < a/2 by positivity)
  refine ⟨l,L,hl,?_⟩
  filter_upwards [H,eventually_large (show 0 < a/2 by positivity)] with n hn hn' x hx
  refine hn ⌊(n : ℝ)^2*x.1⌋₊ ?_ _ _
  have ht : a ≤ x.1 := hx.1
  linarith [Nat.lt_floor_add_one ((n:ℝ)^2*x.1),mul_le_mul_of_nonneg_left ht (sq_nonneg (n:ℝ))]


def domain (k : ℕ) : Set (Space k) := Set.Ioi 0 ×ˢ (Body k 1 ×ˢ Body k 1)

section Extraction

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

private lemma pointwise (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k)
    (hN : Tendsto N (U : Filter ℕ) atTop) :
    ∃ H : Space k → ℝ, ∀ x ∈ domain k, 0 < H x ∧
      Tendsto (fun i => approximant (N i) x) (U : Filter ℕ) (𝓝 (H x)) := by
  have aux (x : Space k) : ∃ v : ℝ, x ∈ domain k → 0 < v ∧
      Tendsto (fun i => approximant (N i) x) (U : Filter ℕ) (𝓝 v) := by
    by_cases hx : x ∈ domain k
    · obtain ⟨l,L,hl,hb⟩ := approx_bounds h hk (a := x.1) hx.1
      let f := fun i => approximant (N i) x
      have hf : Set.Icc l L ∈ U.map f := by
        change ∀ᶠ i in (U : Filter ℕ), f i ∈ Set.Icc l L
        filter_upwards [hN.eventually hb] with i hi
        exact hi x ⟨le_rfl,hx.2⟩
      obtain ⟨v,hv,hlim⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) hf
      exact ⟨v,fun _ => ⟨hl.trans_le hv.1,hlim⟩⟩
    exact ⟨0,fun hm => (hx hm).elim⟩
  choose H hH using aux
  exact ⟨H,hH⟩

variable {H : Space k → ℝ}

private lemma uniform_modulus (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k)
    (hN : Tendsto N (U : Filter ℕ) atTop)
    (hH : ∀ x ∈ domain k, 0 < H x ∧
      Tendsto (fun i => approximant (N i) x) (U : Filter ℕ) (𝓝 (H x)))
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ region k a, ∀ y ∈ region k a, dist x y < δ → dist (H x) (H y) < ε) ∧
      ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ region k a, ∀ y ∈ region k a, dist x y < δ →
        dist (approximant (N i) x) (approximant (N i) y) < ε := by
  obtain ⟨δ,hd,hδ⟩ := approx_modulus h hk ha (half_pos he)
  have he' := hN.eventually hδ
  have sub : region k a ⊆ domain k := fun _ hx => ⟨ha.trans_le hx.1,hx.2⟩
  refine ⟨δ,hd,?_,he'.mono fun i hi x hx y hy hxy => (hi x hx y hy hxy).trans (half_lt_self he)⟩
  intro x hx y hy hxy
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact le_of_tendsto ((hH x (sub hx)).2.dist (hH y (sub hy)).2)
    (he'.mono fun _ hi => (hi x hx y hy hxy).le)

private lemma slab_limit (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k)
    (hN : Tendsto N (U : Filter ℕ) atTop)
    (hH : ∀ x ∈ domain k, 0 < H x ∧
      Tendsto (fun i => approximant (N i) x) (U : Filter ℕ) (𝓝 (H x)))
    {a ε : ℝ} (ha : 0 < a) (b : ℝ) (he : 0 < ε) :
    ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ slab k a b, dist (approximant (N i) x) (H x) < ε := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,h₁,h₂⟩ := uniform_modulus h hk hN hH ha he'
  obtain ⟨S,hs,hf,hcover⟩ := (compact_slab k a b).finite_cover_balls hd
  have sub : slab k a b ⊆ region k a := fun _ hx => ⟨hx.1.1,hx.2⟩
  have hall : ∀ᶠ i in (U : Filter ℕ), ∀ y ∈ S, dist (approximant (N i) y) (H y) < ε/3 := by
    refine hf.eventually_all.mpr fun y hy => ?_
    have hy' := sub (hs hy)
    exact Metric.tendsto_nhds.mp (hH y ⟨ha.trans_le hy'.1,hy'.2⟩).2 _ he'
  filter_upwards [hall,h₂] with i hi hi' x hx
  obtain ⟨y,hys,hy⟩ := Set.mem_iUnion₂.mp (hcover hx)
  have hy' := sub (hs hys)
  have hxy := Metric.mem_ball.mp hy
  refine (dist_triangle4 _ (approximant (N i) y) (H y) _).trans_lt ?_
  rw [dist_comm (H y)]
  linarith [hi' x (sub hx) y hy' hxy,hi y hys,h₁ x (sub hx) y hy' hxy]

end Extraction


end WalkCompact

open WalkCompact

/-- A positive-time limit on the physical polytope with unit margins.
The sequence N specifies the actual margins, not indices in a subsequence. -/
structure KernelLimit (k : ℕ) (N : ℕ → ℕ) (H : ℝ → E k → E k → ℝ) : Prop where
  margins : Tendsto N atTop atTop
  continuous : ContinuousOn (fun p : WalkCompact.Space k => H p.1 p.2.1 p.2.2) (domain k)
  positive : ∀ t : ℝ, 0 < t → ∀ x ∈ Body k 1, ∀ y ∈ Body k 1, 0 < H t x y
  symmetric : ∀ t : ℝ, 0 < t → ∀ x ∈ Body k 1, ∀ y ∈ Body k 1, H t x y = H t y x
  uniform : ∀ a b : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ t ∈ Set.Icc a b, ∀ x y : Table k (N i),
      |walkDensity ⌊(N i : ℝ)^2*t⌋₊ x y - H t (embed x) (embed y)| < ε

def SubseqCompactOnPositiveSlabs (k : ℕ) : Prop :=
  ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ H, KernelLimit k (N ∘ φ) H

namespace WalkCompact

theorem subseq_compact (h : UniformFiniteGaussianAndPHI k) (hk : 2 ≤ k) :
    SubseqCompactOnPositiveSlabs k := by
  intro N hN
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn := hN.mono_left hU
  obtain ⟨H,hH⟩ := pointwise h hk hn
  let r := fun j : ℕ => (j : ℝ)+1
  let d := fun j => 1/r j
  have hr (j) : 0 < r j := by unfold r; positivity
  have hd (j) : 0 < d j := one_div_pos.mpr (hr j)
  have hf (j : ℕ) : ∃ᶠ i in atTop, ∀ x ∈ slab k (d j) (r j),
      dist (approximant (N i) x) (H x) < d j :=
    (slab_limit h hk hn hH (hd j) (r j) (hd j)).frequently.filter_mono hU
  obtain ⟨φ,hφ,hlim⟩ := extraction_forall_of_frequently hf
  have hm := hN.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,(fun t x y => H (t,x,y)),hm,?_,?_,?_,?_⟩
  · change ContinuousOn H (domain k)
    rw [Metric.continuousOn_iff]
    intro x hx ε he
    have ht : 0 < x.1 := hx.1
    obtain ⟨δ,hδ,hmod,_⟩ := uniform_modulus h hk hn hH (half_pos ht) he
    refine ⟨min δ (x.1/2),lt_min hδ (half_pos ht),?_⟩
    intro y hy hyx
    have ht' : x.1/2 ≤ y.1 := by
      have hdist := (lt_min_iff.mp hyx).2
      rw [Prod.dist_eq,max_lt_iff] at hdist
      have h₁ := hdist.1
      rw [Real.dist_eq,abs_lt] at h₁
      linarith
    exact hmod y ⟨ht',hy.2⟩ x ⟨(half_lt_self ht).le,hx.2⟩ (lt_min_iff.mp hyx).1
  · intro t ht x hx y hy
    exact (hH (t,x,y) ⟨ht,hx,hy⟩).1
  · intro t ht x hx y hy
    refine tendsto_nhds_unique (hH (t,x,y) ⟨ht,hx,hy⟩).2 ?_
    exact (hH (t,y,x) ⟨ht,hy,hx⟩).2.congr (fun i =>
      value_symm t (nearest (N i) y) (nearest (N i) x))
  intro a b ha ε he
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun j => show (j : ℝ) ≤ r j by unfold r; linarith) tendsto_natCast_atTop_atTop
  have hz : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  filter_upwards [hz.eventually (gt_mem_nhds ha),ht.eventually (eventually_ge_atTop b),
    hz.eventually (gt_mem_nhds he),hm.eventually (eventually_ge_atTop 1)]
    with i hi hb hi' hn' t ht' x y
  change 1 ≤ N (φ i) at hn'
  change Table k (N (φ i)) at x y
  have H' := hlim i (t,embed x,embed y)
    ⟨⟨hi.le.trans ht'.1,ht'.2.trans hb⟩,embed_mem x hn',embed_mem y hn'⟩
  simp only [approximant,nearest_embed hn',Real.dist_eq] at H'
  exact H'.trans hi'

end WalkCompact

/-- Chapter 22 compactness, using only the finite conclusions of transfer. -/
theorem compact_walk (hk : 2 ≤ k) (h : UniformFiniteGaussianAndPHI k) :
    GaussianTail k ∧ SubseqCompactOnPositiveSlabs k :=
  ⟨WalkCompact.gaussian_tail h hk, WalkCompact.subseq_compact h hk⟩

end BirkhoffMix

