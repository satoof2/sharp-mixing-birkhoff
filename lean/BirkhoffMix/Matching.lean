module
public import BirkhoffMix.Noise
public import BirkhoffMix.Grid
public import BirkhoffMix.Concentration
public import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import all BirkhoffMix.Uniform

@[expose] public section
noncomputable section
namespace BirkhoffMix.Matching
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical

variable {k m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def ends (e : Cell k) : Finset (Fin k) := {e.1,e.2}

/-- Work with ordered pairs so the bound also controls a double sum. -/
theorem large_matching (hk : 0 < k) (B : Finset (Cell k)) (h : 4*m*k ≤ B.card) :
    ∃ f : Fin m → Cell k, (∀ i, f i ∈ B) ∧
      Pairwise (fun i j => Disjoint (ends (f i)) (ends (f j))) := by
  induction m generalizing B with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    have hn : 0 < B.card := lt_of_lt_of_le (by positivity) h
    obtain ⟨e,he⟩ := Finset.card_pos.mp hn
    let U := Finset.univ (α := Fin k)
    let C := (ends e ×ˢ U) ∪ (U ×ˢ ends e)
    have hc : C.card ≤ 4*k := by
      have hu : U.card = k := by simp [U]
      have hs : (ends e).card ≤ 2 := by
        exact (Finset.card_insert_le _ _).trans (by simp)
      apply (Finset.card_union_le _ _).trans
      rw [Finset.card_product,Finset.card_product,hu]
      nlinarith
    have hb : 4*m*k ≤ (B \ C).card := by
      have hl := Finset.card_le_card (show B ⊆ (B \ C) ∪ C by
        intro b hb
        by_cases hbc : b ∈ C <;> simp [hb,hbc])
      have := hl.trans (Finset.card_union_le _ _)
      nlinarith
    obtain ⟨f,hf,hd⟩ := ih _ hb
    have he' (i) : Disjoint (ends e) (ends (f i)) := by
      have hn := (Finset.mem_sdiff.mp (hf i)).2
      simp only [C,U,Finset.mem_union,Finset.mem_product,Finset.mem_univ,and_true,true_and,
        not_or] at hn
      rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hp'
      rcases hp' with rfl|rfl
      · exact hn.1 hp
      · exact hn.2 hp
    refine ⟨Fin.cons e f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using he
      | succ j => simpa using (Finset.mem_sdiff.mp (hf j)).1
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all only
        [Fin.cons_zero,Fin.cons_succ,ne_eq,Fin.succ_inj,not_true_eq_false]
      · exact (he' _).symm
      · exact hd hij

variable {ι α : Type*}
@[instance_reducible] def generated (A : ι → Set Ω) (s : Set ι) :=
  MeasurableSpace.generateFrom {t | ∃ j ∈ s, A j = t}

omit [MeasurableSpace Ω] in
lemma generator (A : ι → Set Ω) {s : Set ι} {j : ι} (hj : j ∈ s) :
    MeasurableSet[generated A s] (A j) :=
  MeasurableSpace.measurableSet_generateFrom ⟨j,hj,rfl⟩

lemma generated_le {A : ι → Set Ω} {s : Set ι} (h : ∀ j ∈ s, MeasurableSet (A j)) :
    generated A s ≤ ‹MeasurableSpace Ω› := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨j,hj,rfl⟩
  exact h j hj

/-- Only disjoint blocks of coordinates can be grouped in this way. -/
lemma independent_blocks {A : ι → Set Ω} (hm : ∀ i, MeasurableSet (A i))
    (hi : iIndepSet A μ) (s : α → Set ι)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    {B : α → Set Ω} (hb : ∀ i, MeasurableSet[generated A (s i)] (B i)) :
    iIndepSet B μ := by
  have mb (i) : MeasurableSet (B i) := (generated_le (fun j _ => hm j)) _ (hb i)
  apply (iIndepSet_iff_meas_biInter mb).mpr
  intro u
  induction u using Finset.induction_on with
  | empty =>
    let := hi.isProbabilityMeasure
    simp
  | @insert i u hu ih =>
    let T := ⋃ j ∈ u, s j
    have hdis : Disjoint (s i) T := by
      simp only [T,disjoint_iUnion_right]
      exact fun j hj => hd (by rintro rfl; contradiction)
    have hmeas : MeasurableSet[generated A T] (⋂ j ∈ u, B j) := by
      apply MeasurableSet.biInter u.countable_toSet
      intro j hj
      have hle : generated A (s j) ≤ generated A T :=
        MeasurableSpace.generateFrom_mono (by
          rintro _ ⟨r,hr,rfl⟩
          exact ⟨r,mem_iUnion₂.mpr ⟨j,hj,hr⟩,rfl⟩)
      exact hle _ (hb j)
    rw [Finset.set_biInter_insert,Finset.prod_insert hu,
      ((hi.indep_generateFrom_of_disjoint hm _ _ hdis).indepSet_of_measurableSet (hb i) hmeas).measure_inter_eq_mul,ih]

def hit (A : Cell k → Set Ω) (e : Cell k) (r : Fin k) := A (r,e.1) ∩ A (r,e.2)

def witnesses (A : Cell k → Set Ω) (i : Fin k) (e : Cell k) (ω : Ω) :=
  (Finset.univ.erase i).filter fun r => ω ∈ hit A e r

lemma row_indep {A : Cell k → Set Ω} (hm : ∀ i, MeasurableSet (A i))
    (hi : iIndepSet A μ) (e : Cell k) : iIndepSet (hit A e) μ := by
  apply independent_blocks hm hi (fun r => {c | c.1 = r})
  · exact fun i j hij => Set.disjoint_left.mpr fun _ h g => hij (h.symm.trans g)
  · intro r
    exact (generator A (j := (r,e.1)) rfl).inter (generator A (j := (r,e.2)) rfl)

/-- Centered count on an arbitrary deterministic row set. -/
def deviation (A : Cell k → Set Ω) (p : ℝ) (s : Finset (Fin k)) (e : Cell k) : Set Ω :=
  {ω | p*k/20 < |∑ r ∈ s, ((hit A e r).indicator (fun _ => (1 : ℝ)) ω - p)|}

lemma deviation_meas {A : Cell k → Set Ω} {e : Cell k}
    (hm : ∀ r, MeasurableSet (hit A e r)) (p : ℝ) (s : Finset (Fin k)) :
    MeasurableSet (deviation A p s e) := by
  apply measurableSet_lt measurable_const
  apply continuous_abs.measurable.comp
  apply Finset.measurable_fun_sum
  intro r _
  exact (measurable_const.indicator (hm r)).sub measurable_const

lemma matching_indep {A : Cell k → Set Ω} (hm : ∀ i, MeasurableSet (A i))
    (hi : iIndepSet A μ) (p : ℝ) (s : Finset (Fin k)) {f : Fin m → Cell k}
    (hd : Pairwise (fun i j => Disjoint (ends (f i)) (ends (f j)))) :
    iIndepSet (fun j => deviation A p s (f j)) μ := by
  apply independent_blocks hm hi (fun j => {c | c.2 ∈ ends (f j)})
  · exact fun _ _ h => Set.disjoint_left.mpr fun _ hu hv => Finset.disjoint_left.mp (hd h) hu hv
  · intro i
    let : MeasurableSpace Ω := generated A {c | c.2 ∈ ends (f i)}
    apply deviation_meas
    intro r
    exact (generator A (j := (r,(f i).1)) (by simp [ends])).inter
      (generator A (j := (r,(f i).2)) (by simp [ends]))

variable [IsProbabilityMeasure μ] {A : Cell k → Set Ω} {p : ℝ}

structure Trials (μ : Measure Ω) (A : Cell k → Set Ω) (p : ℝ) : Prop where
  measurable : ∀ c, MeasurableSet (A c)
  indep : iIndepSet A μ
  prob : ∀ (e : Cell k), e.1 ≠ e.2 → ∀ r, μ.real (hit A e r) = p

def tail (p : ℝ) (k : ℕ) := 2 * Real.exp (-(p^2 / 200) * k)

lemma Trials.deviation_le (h : Trials μ A p) (hk : 0 < k) (hp : 0 < p)
    (s : Finset (Fin k)) {e : Cell k} (he : e.1 ≠ e.2) :
    μ.real (deviation A p s e) ≤ tail p k := by
  have hs : ∑ _r ∈ s, (1 : ℝ)^2 ≤ k := by
    simpa using (show (s.card : ℝ) ≤ k by exact_mod_cast
      (show s.card ≤ k by simpa using Finset.card_le_univ s))
  have b := weightedBernoulliTail (row_indep h.measurable h.indep e)
    (fun r => (h.measurable _).inter (h.measurable _)) (fun _ => 1)
    hs (by positivity) (show 0 ≤ p*k/20 by positivity)
  have eq : -2 * (p*(k:ℝ)/20)^2 / k = -(p^2/200)*k := by
    field_simp
    ring
  simpa only [h.prob e he,one_mul,eq,tail,deviation] using b

omit [IsProbabilityMeasure μ] in
lemma union_bound [Fintype α] (B : α → Set Ω) {b : ℝ} (hb : ∀ i, μ.real (B i) ≤ b) :
    μ.real (⋃ i, B i) ≤ Fintype.card α * b := by
  apply (measureReal_iUnion_fintype_le _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

def failure (A : Cell k → Set Ω) (p : ℝ) (s : Finset (Fin k)) (e : Cell k) :=
  {ω | e.1 ≠ e.2 ∧ ω ∈ deviation A p s e}

def simultaneous (A : Cell k → Set Ω) (p : ℝ) (s : Finset (Fin k)) (f : Fin m → Cell k) :=
  {ω | Pairwise (fun i j => Disjoint (ends (f i)) (ends (f j))) ∧
    ∀ j, ω ∈ failure A p s (f j)}

lemma Trials.simultaneous_le (h : Trials μ A p) (hk : 0 < k) (hp : 0 < p)
    (s : Finset (Fin k)) (f : Fin m → Cell k) :
    μ.real (simultaneous A p s f) ≤ tail p k ^ m := by
  rcases (simultaneous A p s f).eq_empty_or_nonempty with he|⟨ω,hd,hω⟩
  · rw [he,measureReal_empty]
    unfold tail
    positivity
  let B := fun j => deviation A p s (f j)
  have he : simultaneous A p s f = ⋂ j ∈ Finset.univ, B j := by
    ext x
    simp only [simultaneous,mem_ofPred_eq,mem_iInter,Finset.mem_univ,forall_true_left]
    exact ⟨fun h j => (h.2 j).2,fun g => ⟨hd,fun j => ⟨(hω j).1,g j⟩⟩⟩
  rw [he,measureReal_def,(matching_indep h.measurable h.indep p s hd).meas_biInter,
    ENNReal.toReal_prod]
  simpa [B,measureReal_def] using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => measureReal_nonneg (μ := μ) (s := B i))
    (fun i _ => h.deviation_le hk hp s (hω i).1)

def exceptional (A : Cell k → Set Ω) (i : Fin k) (E : Finset (Fin k)) (ω : Ω) :=
  Finset.univ.filter fun e : Cell k => e.1 ≠ e.2 ∧
    (witnesses A i e ω).card ≤ 3 * (witnesses A i e ω ∩ E).card

def good (A : Cell k → Set Ω) (p : ℝ) (i : Fin k) (m : ℕ) : Set Ω :=
  {ω | (∀ e : Cell k, e.1 ≠ e.2 → p*k/2 ≤ (witnesses A i e ω).card) ∧
    ∀ E : Finset (Fin k), 10*E.card ≤ k → (exceptional A i E ω).card < 4*m*k}

omit [MeasurableSpace Ω] in
lemma centered (A : Cell k → Set Ω) (e : Cell k) (s : Finset (Fin k)) (ω : Ω) (p : ℝ) :
    (∑ r ∈ s, ((hit A e r).indicator (fun _ => (1 : ℝ)) ω - p)) =
      ((s.filter fun r => ω ∈ hit A e r).card : ℝ) - s.card * p := by
  rw [Finset.sum_sub_distrib]
  simp [Set.indicator]

omit [MeasurableSpace Ω] in
lemma failure_cover (hk : 4 ≤ k) (hp : 0 < p) (i : Fin k) :
    (good A p i m)ᶜ ⊆ (⋃ e, failure A p (Finset.univ.erase i) e) ∪
      ⋃ E : Finset (Fin k), ⋃ f : Fin m → Cell k, simultaneous A p (E.erase i) f := by
  intro ω hω
  by_cases h : ω ∈ ⋃ e, failure A p (Finset.univ.erase i) e
  · exact Or.inl h
  have many (e : Cell k) (he : e.1 ≠ e.2) : p*k/2 ≤ (witnesses A i e ω).card := by
    have hl : ω ∉ deviation A p (Finset.univ.erase i) e :=
      fun g => h (mem_iUnion.mpr ⟨e,he,g⟩)
    simp only [deviation,mem_ofPred_eq,not_lt,centered,abs_le] at hl
    have hcard : ((Finset.univ.erase i).card : ℝ) = (k : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
        Nat.cast_sub (by omega),Nat.cast_one]
    rw [hcard] at hl
    unfold witnesses
    have hpk : 4*p ≤ (k : ℝ)*p := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hp.le
    linarith [hl.1]
  have bad : ∃ E : Finset (Fin k), 10*E.card ≤ k ∧ 4*m*k ≤ (exceptional A i E ω).card := by
    by_contra! hn
    exact hω ⟨many,hn⟩
  obtain ⟨E,hE,hB⟩ := bad
  obtain ⟨f,hf,hd⟩ := large_matching (by omega) _ hB
  refine Or.inr (mem_iUnion₂.mpr ⟨E,f,hd,?_⟩)
  intro j
  obtain ⟨he,hle⟩ := (Finset.mem_filter.mp (hf j)).2
  refine ⟨he,?_⟩
  rw [deviation,mem_ofPred_eq,centered]
  have eq : ((E.erase i).filter fun r => ω ∈ hit A (f j) r) = witnesses A i (f j) ω ∩ E := by
    ext r
    simp [witnesses,and_assoc,and_comm,and_left_comm]
  rw [eq]
  apply lt_of_lt_of_le _ (le_abs_self _)
  have h1 : ((witnesses A i (f j) ω).card : ℝ) ≤ 3 * (witnesses A i (f j) ω ∩ E).card := by
    exact_mod_cast hle
  have h2 : 10*((E.erase i).card : ℝ) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul_left 10 (show (E.erase i).card ≤ E.card from Finset.card_erase_le)).trans hE
  have h3 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  nlinarith [many (f j) he,mul_le_mul_of_nonneg_right h2 hp.le]

lemma Trials.good_bound (h : Trials μ A p) (hk : 4 ≤ k) (hp : 0 < p) (i : Fin k) (m : ℕ) :
    μ.real (good A p i m)ᶜ ≤ (k:ℝ)^2 * tail p k +
      2^k * ((k:ℝ)^2 * tail p k)^m := by
  apply (measureReal_mono (failure_cover hk hp i)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · rw [show (k:ℝ)^2 = (Fintype.card (Cell k) : ℝ) by simp [Cell,sq]]
    apply union_bound
    intro e
    by_cases he : e.1 = e.2
    · simp [failure,he,tail]
      positivity
    · have hsub : failure A p (Finset.univ.erase i) e ⊆ deviation A p (Finset.univ.erase i) e :=
        fun _ hx => hx.2
      exact (measureReal_mono hsub).trans (h.deviation_le (by omega) hp _ he)
  · rw [mul_pow,show (2:ℝ)^k = Fintype.card (Finset (Fin k)) by simp,
      show ((k:ℝ)^2)^m = Fintype.card (Fin m → Cell k) by simp [Cell,sq]]
    apply union_bound
    intro E
    exact union_bound _ (h.simultaneous_le (by omega) hp _)

def size (k : ℕ) := ⌈Real.sqrt k⌉₊

def cost (p : ℝ) (k : ℕ) :=
  (k:ℝ)^2 * tail p k + 2^k * ((k:ℝ)^2 * tail p k)^size k

lemma poly_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => (k:ℝ)^2 * Real.exp (-c*k)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x^(2:ℝ) * Real.exp (-c*x)) atTop (𝓝 0) := by
    simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc
  simpa only [Real.rpow_two,Function.comp_def] using h.comp tendsto_natCast_atTop_atTop

lemma cost_limit (hp : 0 < p) :
    Tendsto (fun k : ℕ => (k:ℝ)^2 * cost p k) atTop (𝓝 0) := by
  let c := p^2/400
  have hc : 0 < c := by unfold c; positivity
  have hsmall : ∀ᶠ k : ℕ in atTop, (k:ℝ)^2 * tail p k ≤ Real.exp (-c*k) := by
    filter_upwards [(poly_exp hc).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
      with k hk
    have e : Real.exp (-(p^2/200)*k) = Real.exp (-c*k) * Real.exp (-c*k) := by
      rw [← Real.exp_add]
      congr 1
      unfold c
      ring
    unfold tail
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hk.le (Real.exp_pos (-c*k)).le]
  obtain ⟨N,hN⟩ := exists_nat_gt ((Real.log 2 + c)/c)
  have hn := (div_lt_iff₀ hc).mp hN
  apply squeeze_zero' (g := fun k : ℕ => (k:ℝ)^2 * Real.exp (-c*k) +
    (k:ℝ)^2 * Real.exp (-c*k))
  · filter_upwards with k
    unfold cost tail
    positivity
  · filter_upwards [hsmall,eventually_ge_atTop (N^2)] with k hk hNk
    have hm : (N:ℝ) ≤ size k :=
      (Real.le_sqrt_of_sq_le (by exact_mod_cast hNk)).trans (Nat.le_ceil _)
    have e : (2:ℝ)^k * ((k:ℝ)^2 * tail p k)^size k ≤ Real.exp (-c*k) := by
      calc
        _ ≤ (2:ℝ)^k * (Real.exp (-c*k))^size k := by
          have ht : 0 ≤ tail p k := by unfold tail; positivity
          gcongr
        _ = Real.exp ((k:ℝ)*Real.log 2 + (size k:ℝ)*(-c*k)) := by
          rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have hl := hn.le.trans (mul_le_mul_of_nonneg_right hm hc.le)
          linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k)]
    rw [cost,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hk (by positivity))
      (mul_le_mul_of_nonneg_left e (by positivity))
  · simpa using (poly_exp hc).add (poly_exp hc)

/-- Simultaneous over all observation windows and all omitted rows.
The windows need not be independent, even for different omitted rows. -/
theorem matching {Start Sample J : ℕ → Type*} [∀ n, MeasurableSpace (Sample n)]
    [∀ n, Fintype (J n)] (P : (n : ℕ) → Start n → Measure (Sample n))
    [∀ n x, IsProbabilityMeasure (P n x)]
    (tests : (n : ℕ) → Start n → J n → Cell n → Set (Sample n))
    (omitRow : (n : ℕ) → J n → Fin n)
    (hp : 0 < p) (ht : ∀ n x j, Trials (P n x) (tests n x j) p)
    {C : ℝ} (hc : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ C * (n:ℝ)^2) :
    HighProb P (fun n x => ⋂ j, good (tests n x j) p (omitRow n j) (size n)) := by
  intro ε hε
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (C*((n:ℝ)^2 * cost p n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((cost_limit hp).const_mul C)
  filter_upwards [hc,eventually_ge_atTop 4,hl.eventually (gt_mem_nhds hε)] with n hC hn he x
  rw [compl_iInter]
  apply le_trans _ he.le
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have hcost : 0 ≤ cost p n := by unfold cost tail; positivity
  apply (union_bound _ (fun j => (ht n x j).good_bound hn hp (omitRow n j) (size n))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC hcost

/-- No column-quality test enters the definition of a witness. -/
def riseHold (D : ℝ≥0 → Ω → E k) (u v : ℝ≥0) (K : ℝ) (c : Cell k) : Set Ω :=
  {ω | 10*K < D u ω c - D (u-1) ω c ∧
    ∀ t ∈ Icc u v, |D t ω c - D u ω c| ≤ K}

variable {D : ℝ≥0 → Ω → E k} {u v : ℝ≥0} {K : ℝ}

lemma riseHold_measurable (c : Cell k)
    (hc : ∀ ω, Continuous (fun t => D t ω c))
    (hr : Measurable fun ω => D u ω c - D (u-1) ω c)
    (hh : ∀ t ∈ Icc u v, Measurable fun ω => D t ω c - D u ω c) :
    MeasurableSet (riseHold D u v K c) := by
  obtain ⟨S,hS,hd⟩ := TopologicalSpace.exists_countable_dense (α := Icc u v)
  have eq : riseHold D u v K c = {ω | 10*K < D u ω c - D (u-1) ω c} ∩
      ⋂ t ∈ S, {ω | |D t.val ω c - D u ω c| ≤ K} := by
    ext ω
    simp only [riseHold,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    refine and_congr_right fun _ => ⟨fun h t _ => h _ t.property,?_⟩
    intro h t ht
    have cl : IsClosed {r : Icc u v | |D r.val ω c - D u ω c| ≤ K} :=
      isClosed_le (((hc ω).comp continuous_subtype_val).sub continuous_const).abs continuous_const
    exact closure_minimal (show S ⊆ _ from fun r hr => h r hr) cl (hd ⟨t,ht⟩)
  rw [eq]
  exact (measurableSet_lt measurable_const hr).inter (MeasurableSet.biInter hS
    (fun t _ => measurableSet_le (continuous_abs.measurable.comp (hh _ t.property)) measurable_const))

/-- In the copy σ-algebra only increments outside the omitted row are
needed. This statement holds before any choice of good columns. -/
lemma witness_measurable (i : Fin k)
    (hc : ∀ c : Cell k, c.1 ≠ i → ∀ ω, Continuous (fun t => D t ω c))
    (hr : ∀ c : Cell k, c.1 ≠ i → Measurable fun ω => D u ω c - D (u-1) ω c)
    (hh : ∀ c : Cell k, c.1 ≠ i → ∀ t ∈ Icc u v, Measurable fun ω => D t ω c - D u ω c)
    (e : Cell k) (r : Fin k) :
    MeasurableSet {ω | r ∈ witnesses (riseHold D u v K) i e ω} := by
  by_cases h : r = i
  · simp [witnesses,h]
  · simp only [witnesses,Finset.mem_filter,Finset.mem_erase,h,ne_eq,not_false_eq_true,
      Finset.mem_univ,and_self,true_and]
    exact (riseHold_measurable (r,e.1) (hc _ h) (hr _ h) (hh _ h)).inter
      (riseHold_measurable (r,e.2) (hc _ h) (hr _ h) (hh _ h))

omit [IsProbabilityMeasure μ] in
/-- The only marginal needed from Brownian motion is the common
one-coordinate window probability. Distinct columns square it. -/
theorem trials_of_raw (hD : RawBM μ D)
    (hc : ∀ c ω, Continuous (fun t => D t ω c))
    (hm : ∀ c t, Measurable fun ω => D t ω c)
    {q : ℝ} (hq : ∀ c, μ.real (riseHold D u v K c) = q) :
    Trials μ (riseHold D u v K) (q^2) := by
  have h (c) : MeasurableSet (riseHold D u v K c) :=
    riseHold_measurable c (hc c) ((hm c _).sub (hm c _))
      (fun _ _ => (hm c _).sub (hm c _))
  have hi : iIndepSet (riseHold D u v K) μ := by
    apply (iIndepSet_iff_meas_biInter h).mpr
    intro s
    apply hD.indep.meas_biInter
    intro c _
    let F := fun ω t => D t ω c
    let : MeasurableSpace Ω := MeasurableSpace.comap F inferInstance
    have me (t) : Measurable (fun ω => D t ω c) :=
      (measurable_pi_apply t).comp (show Measurable F from Measurable.of_comap_le le_rfl)
    exact riseHold_measurable c (hc c) ((me _).sub (me _))
      (fun _ _ => (me _).sub (me _))
  refine ⟨h,hi,?_⟩
  intro e he r
  have hj : (r,e.1) ≠ (r,e.2) := fun hh => he (congrArg Prod.snd hh)
  have hpair : μ (hit (riseHold D u v K) e r) =
      μ (riseHold D u v K (r,e.1)) * μ (riseHold D u v K (r,e.2)) := by
    simpa [hit,Finset.set_biInter_insert,hj] using hi.meas_biInter {(r,e.1),(r,e.2)}
  rw [measureReal_def,hpair,ENNReal.toReal_mul,
    ← measureReal_def,← measureReal_def,hq,hq,sq]


lemma size_bound (hk : 0 < k) :
    ((4 * size k * k : ℕ) : ℝ) ≤ 8 * Real.sqrt k * k := by
  have h : (1 : ℝ) ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by
    rw [one_pow]
    exact_mod_cast hk)
  have h' : (size k : ℝ) < Real.sqrt k + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Specialization to raw Brownian windows. The marginal q is fixed across
all dimensions and all windows. There is no independence hypothesis on windows. -/
theorem matching_raw {Start Sample J : ℕ → Type*} [∀ n, MeasurableSpace (Sample n)]
    [∀ n, Fintype (J n)] (P : (n : ℕ) → Start n → Measure (Sample n))
    [∀ n x, IsProbabilityMeasure (P n x)]
    (B : (n : ℕ) → Start n → ℝ≥0 → Sample n → E n)
    (row : (n : ℕ) → J n → Fin n) (l r : (n : ℕ) → J n → ℝ≥0)
    (hB : ∀ n x, RawBM (P n x) (B n x))
    (hc : ∀ n x c ω, Continuous (fun t => B n x t ω c))
    (hm : ∀ n x c t, Measurable fun ω => B n x t ω c)
    {q : ℝ} (hq : 0 < q)
    (hw : ∀ n x j c, (P n x).real (riseHold (B n x) (l n j) (r n j) K c) = q)
    {C : ℝ} (hj : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ C * (n:ℝ)^2) :
    HighProb P (fun n x => ⋂ j, good (riseHold (B n x) (l n j) (r n j) K)
      (q^2) (row n j) (size n)) :=
  matching P (fun n x j => riseHold (B n x) (l n j) (r n j) K) row
    (pow_pos hq 2) (fun n x j => trials_of_raw (hB n x) (hc n x) (hm n x) (hw n x j)) hj

end BirkhoffMix.Matching

namespace BirkhoffMix.Matching
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}

/-- Standard time, with a continuous representative on every sample.
This is the path regularity used in the copy σ-algebra as well. -/
structure Standard (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  law : IsPreBrownianReal X μ
  meas : ∀ t, Measurable (X t)
  cont : ∀ ω, Continuous (fun t => X t ω)

def future (X : ℝ≥0 → Ω → ℝ) (u t : ℝ≥0) (ω : Ω) := X (u+t) ω - X u ω

namespace Standard

lemma shift (h : Standard μ X) (u : ℝ≥0) : Standard μ (future X u) :=
  ⟨h.law.shift u, fun _ => (h.meas _).sub (h.meas _),
    fun ω => ((h.cont ω).comp (continuous_const.add continuous_id)).sub continuous_const⟩

lemma neg (h : Standard μ X) : Standard μ (-X) :=
  ⟨h.law.neg, fun t => (h.meas t).neg, fun ω => (h.cont ω).neg⟩

lemma path_law (h : Standard μ X) (g : Standard ν Y) :
    μ.map (fun ω t => X t ω) = ν.map (fun ω t => Y t ω) := by
  apply IsProjectiveLimit.unique (P := BrownianReal.projectiveFamily)
  · intro I
    rw [Measure.map_map I.measurable_restrict (Measurable.of_eval h.meas)]
    exact (h.law.hasLaw I).map_eq
  · intro I
    rw [Measure.map_map I.measurable_restrict (Measurable.of_eval g.meas)]
    exact (g.law.hasLaw I).map_eq

end Standard

def band (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (a : ℝ) (s : Set ℝ) : Set Ω :=
  {ω | X t ω ∈ s ∧ ∀ r ≤ t, |X r ω| ≤ a}

omit [MeasurableSpace Ω] in
lemma band_test (hc : ∀ ω, Continuous (fun t => X t ω)) {t : ℝ≥0}
    (D : Set (Iic t)) (hd : Dense D) (a : ℝ) (s : Set ℝ) :
    band X t a s = X t ⁻¹' s ∩ ⋂ r ∈ D, {ω | |X r.val ω| ≤ a} := by
  ext ω
  simp only [band,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iInter]
  refine and_congr_right fun _ => ⟨fun h r _ => h _ r.property,?_⟩
  intro h r hr
  have cl : IsClosed {u : Iic t | |X u.val ω| ≤ a} :=
    isClosed_le ((hc ω).comp continuous_subtype_val).abs continuous_const
  exact closure_minimal (show D ⊆ _ from fun u hu => h u hu) cl (hd ⟨r,hr⟩)

lemma band_meas {t : ℝ≥0} {a : ℝ} {s : Set ℝ}
    (hc : ∀ ω, Continuous (fun t => X t ω))
    (hm : ∀ r ≤ t, Measurable (X r)) (hs : MeasurableSet s) :
    MeasurableSet (band X t a s) := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (α := Iic t)
  rw [band_test hc D hd]
  exact (hm _ le_rfl hs).inter (MeasurableSet.biInter hD fun r _ =>
    measurableSet_le (continuous_abs.measurable.comp (hm _ r.property)) measurable_const)

lemma Standard.band_eq (h : Standard μ X) (g : Standard ν Y) (t : ℝ≥0) (a : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) : μ (band X t a s) = ν (band Y t a s) := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (α := Iic t)
  let U := {f : ℝ≥0 → ℝ | f t ∈ s} ∩ ⋂ r ∈ D, {f : ℝ≥0 → ℝ | |f r.val| ≤ a}
  have hu : MeasurableSet U := (measurable_pi_apply t hs).inter
    (MeasurableSet.biInter hD fun r _ => measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply r.val)) measurable_const)
  have ex : band X t a s = (fun ω r => X r ω) ⁻¹' U := by
    rw [band_test h.cont D hd]
    ext ω; simp [U]
  have ey : band Y t a s = (fun ω r => Y r ω) ⁻¹' U := by
    rw [band_test g.cont D hd]
    ext ω; simp [U]
  rw [ex,ey,← Measure.map_apply (Measurable.of_eval h.meas) hu,
    ← Measure.map_apply (Measurable.of_eval g.meas) hu,h.path_law g]

namespace Standard

lemma independent (h : Standard μ X) (u : ℝ≥0) {S T : Set Ω}
    (hf : ∀ m : MeasurableSpace Ω, (∀ r, Measurable[m] (future X u r)) → MeasurableSet[m] S)
    (hp : ∀ m : MeasurableSpace Ω, (∀ r ≤ u, Measurable[m] (X r)) → MeasurableSet[m] T) :
    μ (S ∩ T) = μ S * μ T := by
  apply (h.law.indepFun_shift u).meas_inter
  · apply hf
    intro r
    exact (measurable_pi_apply r).comp
      (show Measurable[MeasurableSpace.comap (fun ω t => future X u t ω) inferInstance]
        (fun ω t => future X u t ω) from Measurable.of_comap_le le_rfl)
  · apply hp
    intro r hr
    exact (measurable_pi_apply (⟨r,hr⟩ : Iic u)).comp
      (show Measurable[MeasurableSpace.comap (fun ω (t : Iic u) => X t ω) inferInstance]
        (fun ω (t : Iic u) => X t ω) from Measurable.of_comap_le le_rfl)

lemma positive_half (h : Standard μ X) {t : ℝ≥0} {a b : ℝ}
    (hp : 0 < μ (band X t a (Icc (-b) b))) : 0 < μ (band X t a (Icc 0 b)) := by
  by_contra! hz
  have e := h.neg.band_eq h t a (measurableSet_Icc (a := 0) (b := b))
  have hs : band X t a (Icc (-b) b) ⊆ band X t a (Icc 0 b) ∪ band (-X) t a (Icc 0 b) := by
    rintro ω ⟨⟨hl,hu⟩,hw⟩
    rcases le_total 0 (X t ω) with hx|hx
    · exact Or.inl ⟨⟨hx,hu⟩,hw⟩
    · exact Or.inr ⟨⟨neg_nonneg.mpr hx,neg_le.mp hl⟩,fun r hr => by simpa using hw r hr⟩
  exact hp.not_ge ((measure_mono hs).trans (by
    apply (measure_union_le _ _).trans
    rw [e,nonpos_iff_eq_zero.mp hz,zero_add]))

lemma extend_band (h : Standard μ X) {s t : ℝ≥0} {b : ℝ} (hb : 0 < b)
    (hp : 0 < μ (band X s (2*b) (Icc (-b) b)))
    (hq : 0 < μ (band X t b (Icc (-b) b))) :
    0 < μ (band X (s+t) (2*b) (Icc (-b) b)) := by
  have hf := (h.shift s).neg
  have hq' : 0 < μ (band (-(future X s)) t b (Icc 0 b)) := by
    rw [hf.band_eq h _ _ measurableSet_Icc]
    exact h.positive_half hq
  have cf := hf.cont
  have cp := h.cont
  have he := h.independent s (S := band (-(future X s)) t b (Icc 0 b))
    (T := band X s (2*b) (Icc 0 b))
    (fun m hm => @band_meas Ω m _ _ _ _ cf (fun r _ => (hm r).neg) measurableSet_Icc)
    (fun m hm => @band_meas Ω m _ _ _ _ cp hm measurableSet_Icc)
  have hpos := pos_iff_ne_zero.mpr (mul_ne_zero hq'.ne' (h.positive_half hp).ne')
  rw [← he] at hpos
  apply lt_of_lt_of_le hpos
  apply measure_mono
  rintro ω ⟨⟨ht,hw⟩,⟨hs,hv⟩⟩
  change -(X (s+t) ω - X s ω) ∈ Icc 0 b at ht
  refine ⟨⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩,?_⟩
  intro r hr
  rcases le_total r s with hl|hl
  · exact hv r hl
  have hd := hw (r-s) (tsub_le_iff_right.mpr (by rwa [add_comm]))
  change |-(X (s+(r-s)) ω - X s ω)| ≤ b at hd
  rw [add_tsub_cancel_of_le hl,abs_neg,abs_le] at hd
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2]

lemma short_band [IsProbabilityMeasure μ] (h : Standard μ X) {b : ℝ} (hb : 0 < b) :
    ∃ t : ℝ≥0, 0 < t ∧ 0 < μ (band X t b (Icc (-b) b)) := by
  by_contra! hn
  let d (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)
  have hz : ∀ᵐ ω ∂μ, ∀ n, ω ∉ band X (d n) b (Icc (-b) b) := by
    apply ae_all_iff.mpr
    intro n
    rw [ae_iff]
    simp only [not_not,ofPred_mem_eq]
    exact nonpos_iff_eq_zero.mp (hn _ (by unfold d; positivity))
  obtain ⟨ω,hω,he⟩ := (hz.and h.law.eval_zero_ae_eq_zero).exists
  obtain ⟨δ,hδ,hb'⟩ := Metric.continuousAt_iff.mp ((h.cont ω).continuousAt (x := 0)) b hb
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/δ)
  have hd : (d n : ℝ) < δ := by
    simp only [d,NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hδ).mp hn']
  have hall (r : ℝ≥0) (hr : r ≤ d n) : |X r ω| ≤ b := by
    have hh : dist r 0 < δ := by
      simpa [NNReal.dist_eq] using (NNReal.coe_le_coe.mpr hr).trans_lt hd
    simpa [he,Real.dist_eq] using (hb' hh).le
  exact hω n ⟨abs_le.mp (hall _ le_rfl),hall⟩

/-- A short tube has positive mass by continuity. At each concatenation
choose opposite signs at the two endpoints to prevent accumulated drift. -/
theorem small_ball [IsProbabilityMeasure μ] (h : Standard μ X) (T : ℝ≥0)
    {K : ℝ} (hK : 0 < K) : 0 < μ (band X T K univ) := by
  let b := K/2
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨d,hd,hm⟩ := h.short_band hb
  have hall (n : ℕ) : 0 < μ (band X ((n+1:ℕ)*d) (2*b) (Icc (-b) b)) := by
    induction n with
    | zero =>
      simp only [Nat.zero_add,Nat.cast_one,one_mul]
      exact hm.trans_le (measure_mono fun ω hω => ⟨hω.1,fun r hr =>
        (hω.2 r hr).trans (by linarith)⟩)
    | succ n hn =>
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact h.extend_band hb hn hm
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  have ht : T ≤ ((n+1:ℕ):ℝ≥0)*d :=
    (div_lt_iff₀ hd).mp (hn.trans (by simp)) |>.le
  apply (hall n).trans_le
  apply measure_mono
  intro ω hw
  exact ⟨mem_univ _,fun r hr => (hw.2 r (hr.trans ht)).trans (by unfold b; linarith)⟩

end Standard

variable {k : ℕ} {D : ℝ≥0 → Ω → BirkhoffMix.E k} {K : ℝ}

def coordinate (D : ℝ≥0 → Ω → BirkhoffMix.E k) (c : Cell k) (t : ℝ≥0) (ω : Ω) :=
  D (t/2) ω c

lemma standard_coordinate (hD : RawBM μ D)
    (hc : ∀ c ω, Continuous (fun t => D t ω c))
    (hm : ∀ c t, Measurable fun ω => D t ω c) (c : Cell k) :
    Standard μ (coordinate D c) :=
  ⟨(hD.standard c).toIsPreBrownianReal,fun _ => hm c _,
    fun ω => (hc c ω).comp (continuous_id.div_const _)⟩

omit [MeasurableSpace Ω] in
lemma window_eq (D : ℝ≥0 → Ω → BirkhoffMix.E k) (c : Cell k) (u h : ℝ≥0) (K : ℝ) :
    riseHold D u (u+h) K c = band (future (coordinate D c) (u*2)) (h*2) K univ ∩
      {ω | 10*K < coordinate D c (u*2) ω - coordinate D c ((u-1)*2) ω} := by
  have e (t : ℝ≥0) (ω : Ω) : coordinate D c (t*2) ω = D t ω c := by
    simp [coordinate,mul_div_cancel_right₀]
  ext ω
  simp only [riseHold,band,mem_inter_iff,mem_ofPred_eq,mem_univ,true_and,e]
  rw [and_comm]
  apply and_congr_left
  intro _
  constructor
  · intro hw t ht
    have ht' : t/2 ≤ h := (div_le_iff₀ (by norm_num : (0:ℝ≥0) < 2)).mpr ht
    have he : u*2+t = (u+t/2)*2 := by
      rw [add_mul,div_mul_cancel₀ _ (by norm_num : (2:ℝ≥0) ≠ 0)]
    rw [future,he,e,e]
    exact hw _ ⟨le_add_of_nonneg_right bot_le,add_le_add le_rfl ht'⟩
  · intro hw t ht
    have ht' : t-u ≤ h := tsub_le_iff_right.mpr (by simpa [add_comm] using ht.2)
    have he := hw ((t-u)*2) (mul_le_mul_of_nonneg_right ht' bot_le)
    rwa [future,← add_mul,add_tsub_cancel_of_le ht.1,e,e] at he

/-- The rise uses exactly two units of standard Brownian time.
The hold uses the independent shifted path over the next 2h units. -/
theorem window_mass (c : Cell k) (hb : Standard μ (coordinate D c))
    {u : ℝ≥0} (hu : 1 ≤ u) (h : ℝ≥0) (K : ℝ) :
    μ (riseHold D u (u+h) K c) =
      μ (band (coordinate D c) (h*2) K univ) * gaussianReal 0 2 (Ioi (10*K)) := by
  let B := coordinate D c
  have hle : (u-1)*2 ≤ u*2 := mul_le_mul_of_nonneg_right tsub_le_self bot_le
  have hd : nndist ((u*2:ℝ≥0):ℝ) (((u-1)*2:ℝ≥0):ℝ) = 2 := by
    apply NNReal.eq
    rw [coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
    simp only [NNReal.coe_mul,NNReal.coe_sub hu,NNReal.coe_one,NNReal.coe_ofNat]
    ring
  have he : μ {ω | 10*K < B (u*2) ω - B ((u-1)*2) ω} = gaussianReal 0 2 (Ioi (10*K)) := by
    have hl := hb.law.hasLaw_sub (u*2) ((u-1)*2)
    exact (hl.measure_eq (p := fun x => 10*K < x) measurableSet_Ioi).trans
      (congrArg (fun t => gaussianReal 0 t (Ioi (10*K))) hd)
  have cf := (hb.shift (u*2)).cont
  rw [window_eq,hb.independent (u*2) _ _,
    (hb.shift _).band_eq hb _ _ MeasurableSet.univ,he]
  · intro m hm
    exact @band_meas Ω m _ _ _ _ cf (fun r _ => hm r) MeasurableSet.univ
  · intro m hm
    let := m
    exact measurableSet_lt measurable_const ((hm _ le_rfl).sub (hm _ hle))

def windowProb (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (K : ℝ) :=
  (μ (band X (h*2) K univ) * gaussianReal 0 2 (Ioi (10*K))).toReal

theorem Standard.windowProb_pos [IsProbabilityMeasure μ] (hb : Standard μ X)
    (h : ℝ≥0) (hK : 0 < K) : 0 < windowProb μ X h K := by
  have htail : gaussianReal 0 2 (Ioi (10*K)) ≠ 0 := by
    intro he
    have he' := gaussianReal_absolutelyContinuous' 0 (by norm_num : (2:ℝ≥0) ≠ 0) he
    simp [Real.volume_Ioi] at he'
  exact ENNReal.toReal_pos (mul_ne_zero (hb.small_ball (h*2) hK).ne' htail) (by finiteness)

theorem common_window_prob (c : Cell k) (hb : Standard μ (coordinate D c))
    (g : Standard ν Y) {u : ℝ≥0} (hu : 1 ≤ u) (h : ℝ≥0) (K : ℝ) :
    μ.real (riseHold D u (u+h) K c) = windowProb ν Y h K := by
  rw [measureReal_def,window_mass c hb hu,hb.band_eq g _ _ MeasurableSet.univ,windowProb]

/-- Lemma 14.1 for windows of a fixed length h. The one-row probability
is chosen before taking the dimension limit. Observations may overlap. -/
theorem matching_brownian {Start Sample J : ℕ → Type*} [∀ n, MeasurableSpace (Sample n)]
    [∀ n, Fintype (J n)] (P : (n : ℕ) → Start n → Measure (Sample n))
    [∀ n x, IsProbabilityMeasure (P n x)]
    (B : (n : ℕ) → Start n → ℝ≥0 → Sample n → E n)
    (row : (n : ℕ) → J n → Fin n) (u : (n : ℕ) → J n → ℝ≥0)
    (hB : ∀ n x, RawBM (P n x) (B n x))
    (hc : ∀ n x c ω, Continuous (fun t => B n x t ω c))
    (hm : ∀ n x c t, Measurable fun ω => B n x t ω c)
    (hu : ∀ n j, 1 ≤ u n j) (h : ℝ≥0) (hK : 0 < K)
    {C : ℝ} (hj : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ C * (n:ℝ)^2) :
    ∃ p : ℝ, 0 < p ∧ HighProb P (fun n x => ⋂ j,
      good (riseHold (B n x) (u n j) (u n j+h) K) p (row n j) (size n)) := by
  have hs n x c := standard_coordinate (hB n x) (hc n x) (hm n x) c
  have hq : ∃ q : ℝ, 0 < q ∧ ∀ n x j c,
      (P n x).real (riseHold (B n x) (u n j) (u n j+h) K c) = q := by
    by_cases hex : ∃ n, Nonempty (Start n) ∧ Nonempty (Cell n)
    · obtain ⟨n,⟨x⟩,⟨c⟩⟩ := hex
      exact ⟨_,(hs n x c).windowProb_pos h hK,fun m y j d =>
        common_window_prob d (hs m y d) (hs n x c) (hu m j) h K⟩
    · exact ⟨1,one_pos,fun n x _ c => (hex ⟨n,⟨x⟩,⟨c⟩⟩).elim⟩
  obtain ⟨q,hq,hw⟩ := hq
  exact ⟨q^2,pow_pos hq 2,matching_raw P B row u (fun n j => u n j+h) hB hc hm hq hw hj⟩

end BirkhoffMix.Matching
