module
public import BirkhoffMix.Row
public import BirkhoffMix.Average
import all BirkhoffMix.Uniform

@[expose] public section
noncomputable section
namespace BirkhoffMix.Cost
open Filter MeasureTheory ProbabilityTheory Reflection Overlap
open scoped NNReal ENNReal Topology
variable {k : ℕ} {F : Finset ℝ≥0} {ρ H u t : ℝ≥0} {x c θ T f l η ζ : ℝ}

def ValidCost (x c θ : ℝ) : Prop := 0 ≤ x ∧ x < 1 ∧ 0 < c ∧ c < 1/(1-x) ∧ 0 < θ

def intervalCost (x c θ C : ℝ) (Y L : ℝ≥0 → E k) : Prop :=
  ∀ u t : ℝ≥0, u ≤ t → t ≤ 3*k → ∀ i j,
    (∀ v ∈ Set.Icc u t, k*x ≤ Y v (i,j)) →
    c*((t : ℝ)-u)-C-θ*(meanPush (L t)-meanPush (L u)) ≤
      min (Median.R (L t) i - Median.R (L u) i) (Median.C (L t) j - Median.C (L u) j)

lemma mesh (hf : ∀ a ∈ F, ∃ q : ℚ, (a : ℝ) = q) (hh : H ∈ F) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ (∀ a ∈ F, ∃ n : ℕ, a = n*ρ) ∧ ∃ n : ℕ, H+1 = n*ρ := by
  have h : ∀ a ∈ insert 1 F, ∃ q : ℚ, (a : ℝ) = q := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨1,by simp⟩
    exact hf a ha
  obtain ⟨N,hN,hm⟩ := Average.denominator h
  let ρ : ℝ≥0 := 1/N
  have aux (a) (ha : a ∈ F) : ∃ n : ℕ, a = n*ρ := by
    obtain ⟨n,he⟩ := hm a (Finset.mem_insert_of_mem ha)
    refine ⟨n,?_⟩
    unfold ρ
    rw [← NNReal.coe_inj]
    push_cast
    rw [← he]
    field_simp
  obtain ⟨n,he⟩ := aux H hh
  refine ⟨ρ,by unfold ρ; positivity,aux,n+N,?_⟩
  rw [he,Nat.cast_add,add_mul]
  unfold ρ
  field_simp

/-- Losing all points with large total push costs at most θ times its increment. -/
lemma charge {G R : ℝ≥0 → ℝ} (hg : Monotone G) (hr : Monotone R)
    (hut : u ≤ t) (hρ : 0 < ρ) (hH : H ∈ F) (ha : ∀ a ∈ F, a ≤ H)
    (hm : ∀ a ∈ F, ∃ n : ℕ, a = n*ρ) (hh : ∃ n : ℕ, H+1 = n*ρ)
    (p : ℝ≥0 → ℝ) (hp : ∀ a ∈ F, 0 ≤ p a)
    (hl : 0 < ∑ a ∈ F, (a : ℝ)*p a) (hc : 0 < c) (hT : 0 < T)
    (hθ : c*((H : ℝ)+1)/T ≤ θ)
    (hv : ∀ v : ℝ≥0, u+H+1 ≤ v → v ≤ t → (∃ n : ℕ, v = n*ρ) →
      inc G v (H+1) ≤ T → c*(∑ a ∈ F, (a : ℝ)*p a) ≤ ∑ a ∈ F, p a * inc R v a) :
    c*((t : ℝ)-u)-c*((H : ℝ)+1+ρ)-θ*(G t-G u) ≤ R t-R u := by
  obtain ⟨W,hcount,hw⟩ := Average.window hρ u t H
  let S := W.filter fun v => ¬ T < inc G v (H+1)
  have hs : S ⊆ W := Finset.filter_subset _ _
  have hb := bad_weight (W := W) hg (spaced_of_grid fun v h => (hw v h).2.2)
    hut hh (fun v h => by rw [← add_assoc]; exact (hw v h).1) (fun v h => (hw v h).2.1) hT
  push_cast at hb
  have hcard : (S.card : ℝ) + (W.filter fun v => T < inc G v (H+1)).card = W.card := by
    unfold S
    rw [add_comm]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := W) (fun v => T < inc G v (H+1))
  have hsum := Average.aggregate (W := S) hr hut (fun v h => hw v (hs h)) ha hm
    (hm H hH) p hp (d := 0) le_rfl (s := c*(∑ a ∈ F, (a : ℝ)*p a)) (by
        intro v h
        rw [zero_mul,add_zero]
        obtain ⟨h1,h2,h3⟩ := hw v (hs h)
        exact hv v h1 h2 h3 (le_of_not_gt (Finset.mem_filter.mp h).2))
  rw [zero_mul,add_zero,← mul_assoc,mul_comm _ (R t-R u)] at hsum
  have hR := (mul_le_mul_iff_left₀ hl).mp hsum
  have hG := mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr (hg hut))
  rw [div_mul_eq_mul_div] at hG
  have hb' := mul_le_mul_of_nonneg_left hb hc.le
  rw [← mul_div_assoc,← mul_assoc,← mul_assoc c ((H : ℝ)+1)] at hb'
  linarith only [hR,hG,hb',congrArg (fun z : ℝ => c*ρ*z) hcard,
    mul_le_mul_of_nonneg_left hcount hc.le]

variable {δ : ℝ}

def observed (δ : ℝ) (F : Finset ℝ≥0) (p : ℝ≥0 → ℝ) (f c l η : ℝ) (v : ℝ≥0)
    (y : ℝ) (R : ℝ≥0 → ℝ) (k : ℕ) : Prop :=
  ∃ d : ℝ≥0 → ℝ, (∀ a ∈ F, |d a - p a| ≤ δ) ∧
    f+c*l-(∑ a ∈ F, d a * inc R v a)-η ≤ 1-y/k

lemma relative {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0)) (p : ℝ≥0 → ℝ) (hp : ∀ a ∈ F, 0 < p a) (hz : 0 < ζ) :
    ∀ᶠ k in atTop, ∀ a ∈ F, err k ≤ ζ*p a := by
  rw [Finset.eventually_all]
  intro a ha
  exact herr.eventually (ge_mem_nhds (mul_pos hz (hp a ha)))

lemma retained {p : ℝ≥0 → ℝ} {v : ℝ≥0} {y : ℝ} {R : ℝ≥0 → ℝ}
    (hk : 0 < k) (hr : Monotone R) (hy : k*x ≤ y)
    (hz : 0 < ζ) (hgap : (1+ζ)*c*l ≤ f+c*l-η-(1-x))
    (hf : ∀ a ∈ F, δ ≤ ζ*p a) (ho : observed δ F p f c l η v y R k) :
    c*l ≤ ∑ a ∈ F, p a * inc R v a := by
  obtain ⟨d,hd,hl⟩ := ho
  have h : (∑ a ∈ F, d a * inc R v a) ≤ (1+ζ)*∑ a ∈ F, p a * inc R v a := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hd a ha)).2,hf a ha])
      (sub_nonneg.mpr (hr tsub_le_self))
  apply (mul_le_mul_iff_right₀ (show 0 < 1+ζ by positivity)).mp
  have hx : x ≤ y/k := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  linarith

def oneRowLower (δ : ℝ) (F : Finset ℝ≥0) (p : ℝ≥0 → ℝ) (f c l η T : ℝ) (ρ H : ℝ≥0)
    (Y L : ℝ≥0 → E k) : Prop :=
  ∀ v ∈ Global.endpoints ρ H k, inc (fun t => meanPush (L t)) v (H+1) ≤ T →
    ∀ i j, observed δ F p f c l η v (Y v (i,j)) (fun t => Median.R (L t) i) k ∧
      observed δ F p f c l η v (Y v (i,j)) (fun t => Median.C (L t) j) k

theorem interval_of_row {Y L : ℝ≥0 → E k} {p : ℝ≥0 → ℝ}
    (hk : 0 < k) (hL : ∀ q, Monotone fun t => L t q)
    (hρ : 0 < ρ) (hH : H ∈ F) (ha : ∀ a ∈ F, a ≤ H)
    (hm : ∀ a ∈ F, ∃ n : ℕ, a = n*ρ) (hh : ∃ n : ℕ, H+1 = n*ρ)
    (hp : ∀ a ∈ F, 0 ≤ p a) (hl : 0 < ∑ a ∈ F, (a : ℝ)*p a)
    (hc : 0 < c) (hT : 0 < T) (hθ : c*((H : ℝ)+1)/T ≤ θ)
    (hz : 0 < ζ) (hgap : (1+ζ)*c*(∑ a ∈ F, (a : ℝ)*p a) ≤
      f+c*(∑ a ∈ F, (a : ℝ)*p a)-η-(1-x))
    (hf : ∀ a ∈ F, δ ≤ ζ*p a)
    (ho : oneRowLower δ F p f c (∑ a ∈ F, (a : ℝ)*p a) η T ρ H Y L) :
    intervalCost x c θ (c*((H : ℝ)+1+ρ)) Y L := by
  intro u t hut ht i j hy
  have hg : Monotone fun t => meanPush (L t) := fun _ _ h =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => hL q h) (sq_nonneg _)
  have hr : Monotone fun t => Median.R (L t) i := fun _ _ h =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => hL (i,q) h) (by positivity)
  have hcol : Monotone fun t => Median.C (L t) j := fun _ _ h =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => hL (q,j) h) (by positivity)
  have aux (v : ℝ≥0) (hv : u+H+1 ≤ v) (hvt : v ≤ t) (hmul : ∃ n : ℕ, v = n*ρ) :
      v ∈ Global.endpoints ρ H k ∧ k*x ≤ Y v (i,j) := by
    rw [add_assoc] at hv
    exact ⟨(Global.mem_endpoints hρ).mpr ⟨le_trans (le_add_of_nonneg_left (by positivity)) hv,
      hvt.trans ht,hmul⟩,hy v ⟨le_trans (le_add_of_nonneg_right (by positivity)) hv,hvt⟩⟩
  apply le_min
  · apply charge hg hr hut hρ hH ha hm hh p hp hl hc hT hθ
    intro v hv hvt hn hb
    obtain ⟨he,hy'⟩ := aux v hv hvt hn
    exact retained hk hr hy' hz hgap hf (ho v he hb i j).1
  · apply charge hg hcol hut hρ hH ha hm hh p hp hl hc hT hθ
    intro v hv hvt hn hb
    obtain ⟨he,hy'⟩ := aux v hv hvt hn
    exact retained hk hcol hy' hz hgap hf (ho v he hb i j).2

variable {S Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : (k : ℕ) → S k → Measure (Ω k)}
  {Y L : (k : ℕ) → S k → Ω k → ℝ≥0 → E k}
  {A : Type*} [MeasurableSpace A] {μ : Measure A} {B : ℝ≥0 → A → ℝ}

/-- Ticket 21 input at the chosen mesh, including both empirical frequency bounds. -/
def RowInput (P : (k : ℕ) → S k → Measure (Ω k))
    (Y L : (k : ℕ) → S k → Ω k → ℝ≥0 → E k)
    (μ : Measure A) (B : ℝ≥0 → A → ℝ) (x c : ℝ) : Prop :=
  ∀ F, GridGain μ B c (1-x) F → ∀ H : ℝ≥0, H ∈ F → (∀ a ∈ F, a ≤ H) →
    ∀ ρ : ℝ≥0, 0 < ρ → (∀ a ∈ F, ∃ n : ℕ, a = n*ρ) →
    ∀ η T : ℝ, 0 < η → 0 < T →
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    HighProb P (fun k z => {w | oneRowLower (err k) F (fun a => μ.real (gridWin B c F a))
      (gridGain μ B c F) c (gridLength μ B c F) η T ρ H (Y k z w) (L k z w)})

/-- All parameters and the endpoint loss are fixed before taking k to infinity. -/
theorem cost (hB : IsBrownianReal B μ) (hrow : RowInput P Y L μ B x c)
    (hL : ∀ k z w q, Monotone fun t => L k z w t q) (hv : ValidCost x c θ) :
    ∃ C : ℝ, 0 < C ∧ HighProb P (fun k z => {w |
      intervalCost x c θ C (Y k z w) (L k z w)}) := by
  obtain ⟨_,hx,hc,hcx,hθ⟩ := hv
  obtain ⟨F,hF⟩ := exists_gridGain hB hc (show 1-x < 1/c by
    rw [lt_div_iff₀ hc,mul_comm]; exact (lt_div_iff₀ (sub_pos.mpr hx)).mp hcx)
  have hn : F.Nonempty := ⟨0,hF.zero_mem⟩
  let H := F.max' hn
  have hH : H ∈ F := Finset.max'_mem _ _
  have ha : ∀ a ∈ F, a ≤ H := fun _ h => Finset.le_max' _ _ h
  obtain ⟨ρ,hr,hm,hh⟩ := mesh hF.rational hH
  let η := (gridGain μ B c F - (1-x))/2
  have he : 0 < η := half_pos (sub_pos.mpr hF.gain)
  let l := gridLength μ B c F
  have hl : 0 < l := hF.length_pos
  let ζ := η/(c*l)
  have hz : 0 < ζ := by unfold ζ; positivity
  have gap : (1+ζ)*c*l ≤ gridGain μ B c F+c*l-η-(1-x) := by
    have heq : ζ*(c*l) = η := div_mul_cancel₀ _ (by positivity)
    unfold η at *
    linarith
  let T := c*((H : ℝ)+1)/θ
  have hT : 0 < T := by unfold T; positivity
  have ht : c*((H : ℝ)+1)/T ≤ θ := by
    rw [div_le_iff₀ hT]
    unfold T
    exact (mul_div_cancel₀ _ hθ.ne').symm.le
  obtain ⟨err,herr,hp⟩ := hrow F hF H hH ha ρ hr hm η T he hT
  refine ⟨c*((H : ℝ)+1+ρ),by positivity,?_⟩
  intro ε hε
  filter_upwards [hp ε hε,eventually_gt_atTop 0,
    relative herr _ hF.prob_pos hz] with k hk hk0 hf z
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans (hk z)
  intro w hw
  exact interval_of_row hk0 (hL k z w) hr hH ha hm hh
    (fun a h => (hF.prob_pos a h).le) hF.length_pos hc hT ht hz gap hf hw

/-- Specialization for the same reflected families as Ito and Average. -/
theorem cost_reflected {K : (k : ℕ) → S k → HeatKernel k}
    {ν : (k : ℕ) → S k → Measure (Driver k)}
    {z : (k : ℕ) → S k → E k}
    {Z D : (k : ℕ) → S k → Driver k → ℝ → E k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (z k s) (Z k s) (D k s))
    (hB : IsBrownianReal B μ)
    (hrow : RowInput ν (fun k s w t => Z k s w t) (fun k s w t => D k s w t) μ B x c)
    (hv : ValidCost x c θ) :
    ∃ C : ℝ, 0 < C ∧ HighProb ν (fun k s => {w |
      intervalCost x c θ C (fun t => Z k s w t) (fun t => D k s w t)}) :=
  cost hB hrow (fun k s w q a b hab =>
    ((h k s).pushes w).mono q a.coe_nonneg b.coe_nonneg (NNReal.coe_le_coe.mpr hab)) hv

section Normal
variable {ν : (k : ℕ) → S k → Measure (Driver k)} [∀ k s, IsProbabilityMeasure (ν k s)]
    (noise : ∀ k s, RawBM (ν k s) (fun t w => w t))
    (N : (k : ℕ) → S k → NormalMap k k) (y : (k : ℕ) → S k → V k)
    (init : ∀ k s, y k s ∈ relativeBody k k)

include noise init in
theorem rowInput_normal [IsProbabilityMeasure μ] (hb : Matching.Standard μ B) :
    RowInput ν (fun k s w t => translate k ((N k s).X (y k s,w) t))
      (fun k s w t => (N k s).L (y k s,w) t) μ B x c := by
  intro F hF H _ ha ρ hr _ η T he ht
  obtain ⟨a,ha',ha0⟩ := hF.positive_time
  refine ⟨Row.zeta,Row.zeta_limit,?_⟩
  exact Row.endpointLower ν noise hb N y hr ha c ⟨0,hF.zero_mem⟩ ht
    (ha0.trans_le (ha a ha')) he (Eventually.of_forall init)

include noise init in
theorem cost_normal (hv : ValidCost x c θ) :
    ∃ C : ℝ, 0 < C ∧ HighProb ν (fun k s => {w | intervalCost x c θ C
      (fun t => translate k ((N k s).X (y k s,w) t))
      (fun t => (N k s).L (y k s,w) t)}) := by
  by_cases hn : ∃ k : ℕ, 0 < k ∧ Nonempty (S k)
  · obtain ⟨k,hk,⟨s⟩⟩ := hn
    let p : Cell k := (⟨0,hk⟩,⟨0,hk⟩)
    have hb := Matching.standard_coordinate (noise k s)
      (fun q w => (PiLp.continuous_apply _ _ q).comp w.continuous)
      (fun _ _ => by apply Continuous.measurable; fun_prop) p
    exact cost ((noise k s).standard p) (rowInput_normal noise N y init hb)
      (fun n z w => ((N n z).regulates (init n z) w).mono) hv
  refine ⟨1,one_pos,?_⟩
  intro ε _
  filter_upwards [eventually_gt_atTop 0] with k hk s
  exact (hn ⟨k,hk,⟨s⟩⟩).elim

end Normal

/-- Interval cost for the realizations returned by reflected_at. -/
theorem cost_at {K : (k : ℕ) → S k → HeatKernel k}
    {ν : (k : ℕ) → S k → Measure (Driver k)}
    {N : (k : ℕ) → S k → NormalMap k k} {y : (k : ℕ) → S k → V k}
    (h : ∀ (k : ℕ) s, ReflectedRealization k (K k s) (ν k s) (translate k (y k s))
      (fun w => (N k s).Z (y k s,w)) (fun w => (N k s).L (y k s,w)))
    (hv : ValidCost x c θ) :
    ∃ C : ℝ, 0 < C ∧ HighProb ν (fun k s => {w | intervalCost x c θ C
      (fun t => (N k s).Z (y k s,w) t) (fun t => (N k s).L (y k s,w) t)}) := by
  let prob (k : ℕ) (s : S k) : IsProbabilityMeasure (ν k s) :=
    ((h k s).noise.standardDriver_filtered_natural (driverVector_measurable k)).isProbabilityMeasure
  have hi (k : ℕ) (s : S k) : y k s ∈ relativeBody k k := by
    have hy := (h k s).inside 0 0
    rw [(h k s).initial] at hy
    exact hy
  simpa only [NormalMap.Z,physical,Real.toNNReal_coe] using
    cost_normal (fun k s => (h k s).noise) N y hi hv

end BirkhoffMix.Cost
