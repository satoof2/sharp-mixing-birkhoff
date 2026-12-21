module
public import BirkhoffMix.Overlap
public import BirkhoffMix.Global
import all BirkhoffMix.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace BirkhoffMix.Average
open Global Reflection Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal Topology

variable {k : ℕ} {b m c r η lam : ℝ} {F : Finset ℝ≥0} {ρ H u t : ℝ≥0}

def ValidB (b m lam η : ℝ) : Prop := 0 ≤ b ∧ b < m ∧ 0 < lam ∧ 0 < η

/-- Times are physical times in kI. Q is energyQ divided by k. -/
def globalRate (b m lam η : ℝ) (Y L : ℝ≥0 → E k) : Prop :=
  ∀ u t : ℝ≥0, t ≤ 3*k → lam*k ≤ (t : ℝ)-u →
    (∀ v ∈ Set.Icc u t, b ≤ energyQ (Y v) / k ∧ ∀ p, Y v p ≤ k*m) →
    (1/(1-b/m)-η)*((t : ℝ)-u) ≤ meanPush (L t) - meanPush (L u)

lemma capacity (hk : 0 < k) (hm : 0 < m) {y : E k} (hy : y ∈ Body k k)
    (hq : b ≤ energyQ y / k) (hM : ∀ p, y p ≤ k*m)
    {d : Cell k → ℝ} {R : ℝ} (hd : ∀ p, d p ≤ y p) (hr : ∀ p, d p ≤ R) :
    (∑ p, d p)/(k : ℝ)^2 ≤ 1-b/m + R/(k*m) := by
  have hs : ∑ p, y p = (k : ℝ)^2 := by
    rw [Fintype.sum_prod_type]
    simp [show ∀ i, ∑ j, y (i,j) = (k : ℝ) from hy.2.1, sq]
  have hh : ∑ p, y p ^ 2 ≤ ∑ p, (k*m*(y p-d p) + R*y p) := by
    apply Finset.sum_le_sum
    intro p _
    nlinarith [mul_nonneg (sub_nonneg.mpr (hM p)) (sub_nonneg.mpr (hd p)),
      mul_le_mul_of_nonneg_right (hr p) (hy.1 p)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hs, ← norm_sq] at hh
  unfold energyQ at hq
  field_simp at hq ⊢
  apply (mul_le_mul_iff_right₀ (show 0 < (k : ℝ) by positivity)).mp
  nlinarith

lemma denominator (hf : ∀ a ∈ F, ∃ q : ℚ, (a : ℝ) = q) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ F, ∃ n : ℕ, (a : ℝ)*N = n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a F ha ih =>
    obtain ⟨q,hq⟩ := hf a (by simp)
    obtain ⟨N,hN,hf'⟩ := ih (fun x hx => hf x (by simp [hx]))
    have hd := q.den_pos
    rw [Rat.cast_def, eq_div_iff (by positivity)] at hq
    have hn : 0 ≤ q.num := by exact_mod_cast (show (0:ℝ) ≤ q.num by rw [← hq]; positivity)
    refine ⟨N*q.den,by positivity,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨q.num.toNat*N,by push_cast; rw [← Int.cast_natCast (R := ℝ) q.num.toNat,Int.toNat_of_nonneg hn,← hq]; ring⟩
    obtain ⟨n,he⟩ := hf' x hx
    exact ⟨n*q.den,by push_cast; rw [← mul_assoc,he]⟩

lemma window (hr : 0 < ρ) (u t H : ℝ≥0) :
    ∃ W : Finset ℝ≥0, (t : ℝ)-u-(H+1+ρ : ℝ) ≤ ρ * (W.card : ℝ) ∧
      ∀ v ∈ W, u+H+1 ≤ v ∧ v ≤ t ∧ ∃ n : ℕ, v = n*ρ := by
  let A := ⌊(u+H+1)/ρ⌋₊
  let B := ⌊t/ρ⌋₊
  refine ⟨(Finset.Ioc A B).image (fun n : ℕ => n*ρ),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (by
      intro i j hij
      exact Nat.cast_injective (mul_right_cancel₀ hr.ne' hij)), Nat.card_Ioc]
    have hA : (A : ℝ≥0)*ρ ≤ u+H+1 := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
    have hB : t < ((B : ℝ≥0)+1)*ρ := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    have hC : (B : ℝ) ≤ ((B-A : ℕ) : ℝ)+A := by exact_mod_cast (show B ≤ B-A+A by omega)
    rw [← NNReal.coe_le_coe] at hA
    rw [← NNReal.coe_lt_coe] at hB
    push_cast at hA hB
    nlinarith [mul_le_mul_of_nonneg_right hC ρ.coe_nonneg]
  · intro v hv
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    exact ⟨((div_lt_iff₀ hr).mp (Nat.floor_lt (by positivity) |>.mp hl)).le,
      (le_div_iff₀ hr).mp ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))),n,rfl⟩

lemma aggregate {W : Finset ℝ≥0} {G : ℝ≥0 → ℝ} (hg : Monotone G)
    (hut : u ≤ t) (hw : ∀ v ∈ W, u+H+1 ≤ v ∧ v ≤ t ∧ ∃ n : ℕ, v = n*ρ)
    (ha : ∀ a ∈ F, a ≤ H) (hm : ∀ a ∈ F, ∃ n : ℕ, a = n*ρ)
    (hh : ∃ n : ℕ, H = n*ρ) (p : ℝ≥0 → ℝ) (hp : ∀ a ∈ F, 0 ≤ p a)
    {d s : ℝ} (hd : 0 ≤ d)
    (hv : ∀ v ∈ W, s ≤ (∑ a ∈ F, p a * Overlap.inc G v a) + d * Overlap.inc G v H) :
    (ρ : ℝ)*W.card*s ≤ ((∑ a ∈ F, (a : ℝ)*p a) + d*H)*(G t-G u) := by
  have aux (a : ℝ≥0) (hle : a ≤ H) (hm' : ∃ n : ℕ, a = n*ρ) :=
    Overlap.grid_overlap (W := W) hg hut hm' fun v h => ⟨le_trans
      ((add_le_add_right hle u).trans (le_add_of_nonneg_right zero_le_one)) (hw v h).1,
      (hw v h).2⟩
  have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv) ρ.coe_nonneg
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,Finset.sum_add_distrib,
    Finset.sum_comm, mul_add,← Finset.mul_sum W _ d] at h
  refine h.trans ?_
  rw [add_mul, Finset.sum_mul, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro a ha'
    rw [← Finset.mul_sum]
    convert mul_le_mul_of_nonneg_left (aux a (ha a ha') (hm a ha')) (hp a ha') using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left (aux H le_rfl hh) hd using 1 <;> ring

lemma eventual_bounds {l e : ℝ} (_hl : 0 < l) (he : 0 < e) (hm : 0 < m)
    (hlam : 0 < lam) (_hc : 0 < c) (H ρ : ℝ≥0) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, (H+C*log k : ℝ)/(k*m) ≤ e ∧
      ((H : ℝ)+1+ρ)*(c*l+e) ≤ lam*k*(e - c*(1/(k*m))*H) ∧
      0 ≤ e - c*(1/(k*m))*H := by
  have hi : Tendsto (fun k : ℕ => 1/((k : ℝ)*m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hm)
  have ht : Tendsto (fun k : ℕ => log k / (k : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := (hi.const_mul (H : ℝ)).add (ht.const_mul (C/m))
  have h₂ := (hi.const_mul c).mul_const (H : ℝ)
  simp only [mul_zero,zero_mul,add_zero] at h₁ h₂
  have h₃ := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (show 0 < lam*(e/2) by positivity)
  filter_upwards [h₁.eventually (gt_mem_nhds he),
    h₂.eventually (gt_mem_nhds (half_pos he)),
    h₃.eventually (eventually_ge_atTop (((H : ℝ)+1+ρ)*(c*l+e)))] with k h1 h2 h3

  refine ⟨?_,?_,by linarith⟩
  · convert h1.le using 1
    ring
  · nlinarith only [h3,mul_le_mul_of_nonneg_left h2.le (show 0 ≤ lam*k by positivity)]

lemma inc_mean (L : ℝ≥0 → E k) (v a : ℝ≥0) :
    meanPush (inc L v a) = Overlap.inc (fun t => meanPush (L t)) v a := by
  simp [inc,meanPush,Overlap.inc,Finset.sum_sub_distrib,sub_div]

lemma peak_bound {A L : ℝ≥0 → E k} (hl : ∀ p, Monotone fun t => L t p)
    (hg : Monotone fun t => meanPush (L t)) (hne : F.Nonempty) (ha : ∀ a ∈ F, a ≤ H)
    {v : ℝ≥0} {R : ℝ} (hb : ∀ p, ∀ a ∈ F, «Π» k (inc A v a) p ≤ R) (p : Cell k) :
    D F A L v p ≤ R + Overlap.inc (fun t => meanPush (L t)) v H := by
  apply peak_le hne
  intro a h
  have hn (q) : 0 ≤ inc L v a q := sub_nonneg.mpr (hl q tsub_le_self)
  have hr : 0 ≤ rowSum (inc L v a) p.1 / k :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by positivity)
  have hc : 0 ≤ colSum (inc L v a) p.2 / k :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by positivity)
  have hm : meanPush (inc L v a) ≤ Overlap.inc (fun t => meanPush (L t)) v H := by
    rw [inc_mean]
    exact sub_le_sub_left (hg (tsub_le_tsub_left (ha a h) v)) _
  unfold penalty
  linarith [hb p a h]

lemma recover {l e d h J T N G R : ℝ} (hl : 0 < l) (hc : 0 < c)
    (he : 0 < e) (hd : 0 ≤ d) (hh : 0 ≤ h) (ht : 0 ≤ T) (hr : R ≤ c)
    (hn : T-J ≤ N) (hb : J*(c*l+e) ≤ T*(e-c*d*h))
    (ha : N*(c*l+e) ≤ (l+d*h)*G) : R*T ≤ G := by
  apply (mul_le_mul_iff_right₀ (show 0 < l+d*h by positivity)).mp
  nlinarith only [ha,hb,mul_le_mul_of_nonneg_right hn (show 0 ≤ c*l+e by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr ht)
      (show 0 ≤ l+d*h by positivity)]

variable {S : ℕ → Type*} {P : (k : ℕ) → S k → HeatKernel k}
  {ν : (k : ℕ) → S k → Measure (Driver k)}
  {z : (k : ℕ) → S k → E k}
  {Z L : (k : ℕ) → S k → Driver k → ℝ → E k}

/-- Proposition B, simultaneously for all qualifying subintervals of [0,3k]. -/
theorem average_of_brownian (h : ∀ (k : ℕ) x, ReflectedRealization k (P k x) (ν k x)
    (z k x) (Z k x) (L k x)) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hv : ValidB b m lam η) :
    HighProb ν (fun k x => {w | globalRate b m lam η
      (fun t => Z k x w t) (fun t => L k x w t)}) := by
  obtain ⟨hb,hbm,hlam,hη⟩ := hv
  have hm := hb.trans_lt hbm
  have hq : 0 < 1-b/m := sub_pos.mpr ((div_lt_one hm).mpr hbm)
  obtain ⟨c,hlo,hhi⟩ := exists_between (show max 0 (1/(1-b/m)-η) < 1/(1-b/m)
    from max_lt (by positivity) (by linarith))
  obtain ⟨hc,hc'⟩ := max_lt_iff.mp hlo
  obtain ⟨F,hF⟩ := exists_gridGain hB hc
    (show 1-b/m < 1/c by rw [lt_div_iff₀ hc,mul_comm]; exact (lt_div_iff₀ hq).mp hhi)
  have hn : F.Nonempty := ⟨0,hF.zero_mem⟩
  let H := F.max' hn
  have ha : ∀ a ∈ F, a ≤ H := fun _ ha => Finset.le_max' _ _ ha
  obtain ⟨N,hN,hmesh⟩ := denominator hF.rational
  let ρ : ℝ≥0 := 1/N
  have hr : 0 < ρ := by unfold ρ; positivity
  have hgrid (a) (ha' : a ∈ F) : ∃ n : ℕ, a = n*ρ := by
    obtain ⟨n,he⟩ := hmesh a ha'
    refine ⟨n,?_⟩
    unfold ρ
    rw [← NNReal.coe_inj]
    push_cast
    rw [← he]
    field_simp
  let e := (gridGain μ B c F - (1-b/m))/3
  have he : 0 < e := div_pos (sub_pos.mpr hF.gain) (by norm_num)
  obtain ⟨C,_,hnoise⟩ := (projectedBounds (fun k x => (h k x).noise)
    (fun _ _ => gaussianMaximalInput _)).drawdown 1 one_pos
  have hp := highProb_inter (global_grid h hB hn hr ha c he) hnoise
  intro ε hε
  filter_upwards [hp ε hε,eventually_gt_atTop 0,
    eventual_bounds hF.length_pos he hm hlam hc H ρ C] with k hk hk0 hk' x
  refine (measure_mono_ae ?_).trans (hk x)
  filter_upwards [D_bounds (h k x) hF.zero_mem] with w hw
  intro hbad
  change ¬ (_ ∧ _)
  intro hgood
  apply hbad
  intro u t ht hlen hcond
  have hT : 0 ≤ (t : ℝ)-u := le_trans (by positivity) hlen
  have hut := NNReal.coe_le_coe.mp (sub_nonneg.mp hT)
  let U := fun t : ℝ≥0 => L k x w t
  let G := fun t => meanPush (U t)
  have hl (p) : Monotone fun t => U t p := fun s t hst =>
    ((h k x).pushes w).mono p s.coe_nonneg t.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  have hg : Monotone G := fun _ _ hst => div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun p _ => hl p hst) (sq_nonneg _)
  obtain ⟨W,hcount,hW⟩ := window hr u t H
  refine recover hF.length_pos hc he (d := 1/((k : ℝ)*m)) (by positivity)
    H.coe_nonneg hT hc'.le hcount
    (hk'.2.1.trans (mul_le_mul_of_nonneg_right hlen hk'.2.2)) ?_
  refine aggregate hg hut hW ha hgrid (hgrid H (Finset.max'_mem _ _))
    (fun a => μ.real (gridWin B c F a)) (fun _ _ => measureReal_nonneg) (by positivity) ?_
  intro v hv
  obtain ⟨hvl,hvt,hvm⟩ := hW v hv
  have hv3 := hvt.trans ht
  have hvE := (mem_endpoints (k := k) (H := H) hr).mpr
    ⟨by simpa [add_assoc] using ((le_add_of_nonneg_left (show (0:ℝ≥0) ≤ u by positivity)).trans (show u+(H+1) ≤ v by rwa [← add_assoc])),hv3,hvm⟩
  have low := hgood.1 v hvE
  have hcv := hcond v ⟨(le_add_of_nonneg_right (by positivity : (0:ℝ≥0) ≤ H+1)).trans
    (by rwa [← add_assoc]),hvt⟩
  have hbound (p) (a) (ha' : a ∈ F) :
      «Π» k (inc (fun t => w t) v a) p ≤ (H : ℝ)+C*log k := by
    have hx := hgood.2 p (v-a) v tsub_le_self (by exact_mod_cast hv3)
    simp only [inc,map_sub,PiLp.sub_apply,projectedNoise] at hx ⊢
    have hav : a ≤ v := (ha a ha').trans (((le_add_of_nonneg_left (show (0:ℝ≥0) ≤ u by positivity)).trans
      (le_add_of_nonneg_right zero_le_one)).trans hvl)
    rw [NNReal.coe_sub hav] at hx
    linarith [NNReal.coe_le_coe.mpr (ha a ha')]
  have up := capacity hk0 hm ((h k x).inside w v) hcv.1 hcv.2
    (fun p => (hw v p).2) (peak_bound hl hg hn ha hbound)
  unfold target at low
  simp only [inc_mean] at low
  rw [add_div] at up
  change _ ≤ _ + _ * Overlap.inc G v H
  have noise := hk'.1
  dsimp [U] at up
  dsimp [G,U]
  rw [one_div, mul_comm ((↑k * m : ℝ)⁻¹), ← div_eq_mul_inv]
  have gap : gridGain μ B c F = 1-b/m + 3*e := by unfold e; ring
  linarith only [gap,low,up,noise]

/-- A single coordinate of any nonempty positive-dimensional family supplies
the scalar Brownian law used to choose the grid, independently of the interval. -/
theorem average (h : ∀ (k : ℕ) x, ReflectedRealization k (P k x) (ν k x)
    (z k x) (Z k x) (L k x)) (hv : ValidB b m lam η) :
    HighProb ν (fun k x => {w | globalRate b m lam η
      (fun t => Z k x w t) (fun t => L k x w t)}) := by
  by_cases hn : ∃ k : ℕ, 0 < k ∧ Nonempty (S k)
  · obtain ⟨k,hk,⟨x⟩⟩ := hn
    exact average_of_brownian h ((h k x).noise.standard (⟨0,hk⟩,⟨0,hk⟩)) hv
  intro ε _
  filter_upwards [eventually_gt_atTop 0] with k hk x
  exact (hn ⟨k,hk,⟨x⟩⟩).elim

end BirkhoffMix.Average
