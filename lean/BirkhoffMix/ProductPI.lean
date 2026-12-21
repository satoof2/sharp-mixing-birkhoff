module
public import BirkhoffMix.IntervalPI

/-! Counting-measure doubling and Poincaré estimates on the infinite lift.
The product energy sums ordered pairs without a factor of one half. -/
@[expose] public section
noncomputable section
namespace BirkhoffMix
open Finset GraphPI
open scoped Classical

variable {k n : ℕ} {r : ℝ}

lemma lift_ball_product (hk : 2 ≤ k) (x : LiftVertex k n) (r : ℝ) :
    (liftFamily hk n).ball x r = graphBall x.1 r ×ˢ heightBall x.2 r :=
  lift_ball hk x r

lemma lift_volume (hk : 2 ≤ k) (x : LiftVertex k n) (r : ℝ) :
    (liftFamily hk n).volume x r = graphVolume x.1 r * (heightBall x.2 r).card := by
  simp [DelmotteGraph.volume,lift_ball_product,graphVolume]

lemma lift_ball_small (hk : 2 ≤ k) (x : LiftVertex k n) (hr : 0 ≤ r) (h : r < 1) :
    (liftFamily hk n).ball x r = {x} := by
  rw [lift_ball_product,graphBall_singleton _ hr h,heightBall_singleton _ h]
  simp

lemma lift_ball_large (hk : 2 ≤ k) (x : LiftVertex k n) (h : ((graph k n).diam : ℝ) ≤ r) :
    (liftFamily hk n).ball x r = univ ×ˢ heightBall x.2 r := by
  rw [lift_ball_product,graphBall_eq_univ _ h]

theorem lift_doubling (hk : 2 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n → (liftFamily hk n).Doubling D := by
  obtain ⟨D,hD,hd⟩ := graphDoubling hk
  refine ⟨3*D,by linarith,?_⟩
  intro n hn x r hr
  rw [lift_volume,lift_volume]
  have hi : ((heightBall x.2 (2*r)).card : ℝ) ≤ 3 * (heightBall x.2 r).card := by
    exact_mod_cast (show _ ≤ 3 * (heightBall x.2 r).card from interval_doubling x.2 hr.le)
  apply (mul_le_mul (hd n hn x.1 r hr) hi (by positivity)
    (by unfold graphVolume; positivity)).trans_eq
  ring

namespace ProductPI
variable {X : Type*}

def means (B : Finset X) (f : X × ℤ → ℝ) (j : ℤ) := avg B (fun a => f (a,j))

lemma avg_product (B : Finset X) (I : Finset ℤ) (f : X × ℤ → ℝ) :
    avg (B ×ˢ I) f = avg I (means B f) := by
  unfold means avg
  rw [sum_product,sum_comm,card_product,Nat.cast_mul,← sum_div]
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

/-- The cardinality here is the full number of tables in the horizontal ball. -/
lemma variance_product (B : Finset X) (I : Finset ℤ) (f : X × ℤ → ℝ) :
    varSum (B ×ˢ I) f =
      (∑ j ∈ I, varSum B (fun a => f (a,j))) + B.card * varSum I (means B f) := by
  rw [varSum,avg_product,sum_product,sum_comm]
  simp_rw [sum_sq_sub B (fun a => f (a,_))]
  rw [sum_add_distrib,← mul_sum]
  rfl

lemma jensen_step (B : Finset X) (f : X × ℤ → ℝ) (j : ℤ) :
    B.card * (means B f (j+1) - means B f j)^2 ≤
      ∑ a ∈ B, (f (a,j+1) - f (a,j))^2 := by
  let g := fun a => f (a,j+1) - f (a,j)
  have e : means B f (j+1) - means B f j = avg B g := by
    simp only [means,avg,g,sum_sub_distrib,sub_div]
  rw [e]
  have h := sum_sq_sub B g 0
  simp only [sub_zero] at h
  exact (le_add_of_nonneg_left (varSum_nonneg B g)).trans_eq h.symm

lemma vertical_variance (B : Finset X) (f : X × ℤ → ℝ) (i : ℤ) (hr : 0 ≤ r) :
    B.card * varSum (heightBall i r) (means B f) ≤
      3 * r^2 * ∑ a ∈ B, intervalEnergy i r (fun j => f (a,j)) := by
  apply (mul_le_mul_of_nonneg_left (interval_pi i hr (means B f)) (Nat.cast_nonneg B.card)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold intervalEnergy
  rw [mul_sum,sum_comm (s := B)]
  exact sum_le_sum fun j _ => jensen_step B f j

variable (hk : 2 ≤ k) (U : Finset (LiftVertex k n)) (f : LiftVertex k n → ℝ)

def row (x : LiftVertex k n) :=
  ∑ y ∈ U, (liftFamily hk n).weight x y * (f y - f x)^2

lemma row_nonneg (x : LiftVertex k n) : 0 ≤ row hk U f x :=
  sum_nonneg fun _ _ => mul_nonneg ((liftFamily hk n).weight_nonneg _ _) (sq_nonneg _)

lemma rows_le {B : Finset (Table k n)} {I : Finset ℤ} (hs : B ×ˢ I ⊆ U) :
    (∑ a ∈ B, ∑ j ∈ I, row hk U f (a,j)) ≤ (liftFamily hk n).energy U f := by
  rw [← sum_product']
  exact sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => row_nonneg hk U f x)

/-- Horizontal edges preserve the height, contributing exactly half the K-weight. -/
lemma horizontal {B : Finset (Table k n)} {I : Finset ℤ} (hs : B ×ˢ I ⊆ U) :
    (∑ j ∈ I, ∑ a ∈ B, ∑ b ∈ B, K k n a b * (f (b,j) - f (a,j))^2) ≤
      2 * (liftFamily hk n).energy U f := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (rows_le hk U f hs) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hsub : B ×ˢ ({j} : Finset ℤ) ⊆ U :=
    fun z hz => hs (mem_product.mpr ⟨(mem_product.mp hz).1,
      (mem_singleton.mp (mem_product.mp hz).2).symm ▸ hj⟩)
  let g := fun y => (liftFamily hk n).weight (a,j) y * (f y - f (a,j))^2
  have h : ∑ z ∈ B ×ˢ ({j} : Finset ℤ), g z ≤ row hk U f (a,j) :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg ((liftFamily hk n).weight_nonneg _ _) (sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_product,mul_sum]
  apply sum_le_sum
  intro b _
  rw [sum_singleton]
  change _ ≤ 2 * (K k n a b * L j j * _)
  simp only [L,ite_true]
  exact le_of_eq (by ring)

/-- Only the forward orientation of each vertical edge is needed. Holding the
table has probability at least 1/2 and stepping up has probability 1/4. -/
lemma vertical {B : Finset (Table k n)} {i : ℤ} (hs : B ×ˢ heightBall i r ⊆ U) :
    (∑ a ∈ B, intervalEnergy i r (fun j => f (a,j))) ≤
      8 * (liftFamily hk n).energy U f := by
  let J := Ico (i - (⌊r⌋₊ : ℤ)) (i + (⌊r⌋₊ : ℤ))
  have hsub : B ×ˢ J ⊆ U := by
    intro z hz
    obtain ⟨ha,hj⟩ := mem_product.mp hz
    exact hs (mem_product.mpr ⟨ha,(interval_edge_iff.mp hj).1⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_left (rows_le hk U f hsub) (by norm_num : (0:ℝ) ≤ 8))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hy : (a,j+1) ∈ U := hs (mem_product.mpr ⟨ha,(interval_edge_iff.mp hj).2⟩)
  have hw : 1/8 ≤ (liftFamily hk n).weight (a,j) (a,j+1) := by
    change 1/8 ≤ K k n a a * L j (j+1)
    have hl : L j (j+1) = 1/4 := by
      unfold L
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    rw [hl]
    linarith [K_halfLazy hk n a]
  have h : (liftFamily hk n).weight (a,j) (a,j+1) * (f (a,j+1) - f (a,j))^2 ≤
      row hk U f (a,j) :=
    single_le_sum (f := fun y => (liftFamily hk n).weight (a,j) y * (f y - f (a,j))^2)
      (fun y _ => mul_nonneg ((liftFamily hk n).weight_nonneg _ _) (sq_nonneg _)) hy
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (f (a,j+1) - f (a,j)))]

lemma heights_mono (i : ℤ) (hr : 0 ≤ r) : heightBall i r ⊆ heightBall i (2*r) := by
  have h : ⌊r⌋₊ ≤ ⌊2*r⌋₊ := Nat.floor_mono (by linarith)
  intro j hj
  simp only [heightBall,mem_Icc] at *
  omega

end ProductPI

open ProductPI

/-- The two summands use the same doubled ball. The constants 2 and 24
account for the holding weights and the interval Poincaré constant 3. -/
theorem lift_poincare (hk : 2 ≤ k) :
    ∃ P : ℝ, 0 < P ∧ ∀ n : ℕ, 1 ≤ n → (liftFamily hk n).Poincare P := by
  obtain ⟨C,hC,hpi⟩ := localPI2_weighted hk
  refine ⟨2*C+24,by positivity,?_⟩
  intro n hn x r f hr
  let B := graphBall x.1 r
  let T := graphBall x.1 (2*r)
  let I := heightBall x.2 r
  let U := (liftFamily hk n).ball x (2*r)
  let E := (liftFamily hk n).energy U f
  have ht : T ×ˢ I ⊆ U := by
    unfold U
    rw [lift_ball_product]
    exact product_subset_product (Subset.refl T) (heights_mono x.2 hr.le)
  have hb : B ×ˢ I ⊆ U :=
    (product_subset_product (graphBall_mono x.1 (show r ≤ 2*r by linarith))
      (Subset.refl I)).trans ht
  have hh : (∑ j ∈ I, varSum B (fun a => f (a,j))) ≤ C*r^2*(2*E) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (horizontal hk U f ht) (by positivity : 0 ≤ C*r^2))
    rw [mul_sum]
    exact sum_le_sum fun j _ => hpi n hn x.1 r hr.le (fun a => f (a,j))
  have hv : B.card * varSum I (means B f) ≤ 3*r^2*(8*E) :=
    (vertical_variance B f x.2 hr.le).trans
      (mul_le_mul_of_nonneg_left (vertical hk U f hb) (by positivity))
  have ha : (liftFamily hk n).average x r f = avg (B ×ˢ I) f := by
    simp [DelmotteGraph.average,DelmotteGraph.volume,lift_ball_product,avg,B,I]
  simp only [ha,lift_mass,one_mul]
  rw [lift_ball_product]
  change varSum (B ×ˢ I) f ≤ (2*C+24)*r^2*E
  rw [variance_product]
  exact (add_le_add hh hv).trans_eq (by ring)

/-- Uniform data for X8. No parameter depends on the margin n. -/
def UniformInfiniteData (hk : 2 ≤ k) : Prop :=
  ∃ D P α : ℝ, 0 < D ∧ 0 < P ∧ 0 < α ∧
    ∀ n : ℕ, 1 ≤ n → InfiniteGraphHyp (liftFamily hk n) D P α

theorem productPI (hk : 2 ≤ k) : UniformInfiniteData hk := by
  obtain ⟨D,hD,hd⟩ := lift_doubling hk
  obtain ⟨P,hP,hp⟩ := lift_poincare hk
  have h := p_pos hk
  exact ⟨D,P,p k / 4,hD,hP,by positivity,fun n hn =>
    ⟨lift_infinite k n,hd n hn,hp n hn,lift_elliptic hk n,lift_loops hk n⟩⟩

end BirkhoffMix
