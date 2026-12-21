module
public import BirkhoffMix.Unique

@[expose] public section

noncomputable section
namespace BirkhoffMix.Profile
open Filter Finset MeasureTheory WalkWeak WalkCompact
open scoped Classical Topology
variable {k n : ℕ} {H : ℝ → E k → E k → ℝ}

/-- H uses walk time t, corresponding to heat time t / d k. -/
def value (H : ℝ → E k → E k → ℝ) (t : ℝ) (x : E k) : ℝ :=
  if t = 0 then 1 else (∫ y, |H t x y - 1| ∂bodyUniform k 1) / 2

def profileError (H : ℝ → E k → E k → ℝ) (n : ℕ) (x : Table k n) (t : ℝ) :=
  |discTV x ⌊(n : ℝ)^2*t⌋₊ - value H t (embed x)|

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

private theorem moving (hk : 2 ≤ k) (G : BoundedContinuousFunction (Space k) ℝ)
    {α : Type} {l : Filter α} {u : α → ℝ × E k} {p : ℝ × E k}
      {v : α → ProbabilityMeasure (E k)} (hu : Tendsto u l (𝓝 p))
      (hv : Tendsto v l (𝓝 (law hk))) :
      Tendsto (fun z => (∫ y, G ((u z).1,(u z).2,y) ∂(v z : Measure (E k)))) l (𝓝 ((∫ y, G (p.1,p.2,y) ∂(law hk : Measure (E k))))) := by
  let μ : ℝ × E k → ProbabilityMeasure (ℝ × E k) := fun p => ⟨Measure.dirac p, inferInstance⟩
  let F := G.compContinuous (⟨fun p : (ℝ × E k) × E k => (p.1.1,p.1.2,p.2), by fun_prop⟩)
  let I := fun (ν : ProbabilityMeasure (E k)) (p : ℝ × E k) =>
    ∫ y, G (p.1,p.2,y) ∂(ν : Measure (E k))
  have eq (p : ℝ × E k) (ν : ProbabilityMeasure (E k)) :
      (∫ z, F z ∂((μ p).prod ν : Measure ((ℝ × E k) × E k))) = I ν p := by
    rw [ProbabilityMeasure.toMeasure_prod, integral_prod _ (F.integrable _)]
    change (∫ w, _ ∂Measure.dirac p) = _
    rw [integral_dirac]
    rfl
  have hm : Tendsto (fun z => μ (u z)) l (𝓝 (μ p)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa [μ,Function.comp_def] using f.continuous.continuousAt.tendsto.comp hu
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hm.prodMk_nhds hv)) F
  change Tendsto (fun z => ∫ w, F w ∂((μ (u z)).prod (v z) : Measure ((ℝ × E k) × E k))) l
    (𝓝 (∫ w, F w ∂((μ p).prod (law hk) : Measure ((ℝ × E k) × E k)))) at hlim
  simp only [eq] at hlim
  exact hlim

private theorem compact_bound {X : Type} [TopologicalSpace X] {S : Set X}
    (hc : IsCompact S) (f : ℕ → X → ℝ) {ε : ℝ} (he : 0 < ε)
    (h : ∀ x ∈ S, Tendsto (fun z : ℕ × X => f z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x ∈ S, f n x < ε := by
  let s := {z : ℕ × X | f z.1 z.2 < ε}
  have hs : s ∈ atTop ×ˢ 𝓝ˢ S :=
    hc.mem_prod_nhdsSet_of_forall fun x hx => (h x hx).eventually (gt_mem_nhds he)
  obtain ⟨u,hu,v,hv,hsub⟩ := Filter.mem_prod_iff.mp hs
  filter_upwards [hu] with n hn
  intro x hx
  exact hsub (show (n,x) ∈ u ×ˢ v from ⟨hn,subset_of_mem_nhdsSet hv hx⟩)

private theorem quadrature (hk : 2 ≤ k) (a b : ℝ)
    (G : BoundedContinuousFunction (Space k) ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ Set.Icc a b ×ˢ Body k 1,
    |(∫ y, G (p.1,p.2,y) ∂(grid k n : Measure (E k))) -
      (∫ y, G (p.1,p.2,y) ∂bodyUniform k 1)| < ε := by
  let I := fun (ν : ProbabilityMeasure (E k)) (p : ℝ × E k) =>
    ∫ y, G (p.1,p.2,y) ∂(ν : Measure (E k))
  refine compact_bound (isCompact_Icc.prod (compact_body k 1))
    (fun n p => |I (grid k n) p - I (law hk) p|) he ?_
  intro p _
  have hp : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd
  have h := ((moving hk G hp ((grid_limit hk).comp tendsto_fst)).sub
    (moving hk G hp tendsto_const_nhds)).abs
  rw [sub_self,abs_zero] at h
  exact h

private lemma density_tv (x : Table k n) (m : ℕ) :
    discTV x m = ((∑ y, |walkDensity m x y - 1|) / Fintype.card (Table k n)) / 2 := by
  have hc : (0:ℝ) < Fintype.card (Table k n) := by exact_mod_cast Fintype.card_pos
  unfold discTV
  congr 1
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro y _
  rw [← abs_of_pos hc, ← abs_div]
  simp only [walkDensity, sub_div, mul_div_cancel_left₀ _ hc.ne',
    one_div, uniformMass]

theorem positive_slab (hk : 2 ≤ k) (h : KernelLimit k id H) {a b ε : ℝ}
    (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Table k n, ∀ t ∈ Set.Icc a b, profileError H n x t ≤ ε := by
  let g : Space k → ℝ := fun p => |H p.1 p.2.1 p.2.2 - 1|
  have hg : ContinuousOn g (slab k a b) :=
    ((h.continuous.mono (fun _ (hp : _ ∈ slab k a b) =>
      ⟨ha.trans_le hp.1.1,hp.2⟩)).sub continuousOn_const).abs
  obtain ⟨G,hG⟩ := extension g hg
  filter_upwards [quadrature hk a b G he,h.uniform a b ha ε he,eventually_ge_atTop 1]
    with n hq hu hn
  intro x t ht
  have hx := embed_mem x hn
  have h₁ := hq (t,embed x) ⟨ht,hx⟩
  have hv : (∫ y, G (t,embed x,y) ∂bodyUniform k 1) =
      ∫ y, |H t (embed x) y - 1| ∂bodyUniform k 1 :=
    integral_congr_ae ((body_ae hk).mono fun y hy => hG _ ⟨ht,hx,hy⟩)
  dsimp only at h₁
  rw [grid_integral,hv] at h₁
  let m := ⌊(n:ℝ)^2*t⌋₊
  have h₂ : |(∑ y, |walkDensity m x y - 1|) / Fintype.card (Table k n) -
      (∑ y : Table k n, G (t,embed x,embed y)) / Fintype.card (Table k n)| ≤ ε := by
    have hc : (0:ℝ) < Fintype.card (Table k n) := by exact_mod_cast Fintype.card_pos
    rw [← sub_div,abs_div,abs_of_pos hc,div_le_iff₀ hc,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_comm]
    calc
      _ ≤ ∑ _y : Table k n, ε := by
        apply sum_le_sum
        intro y _
        rw [hG _ ⟨ht,hx,embed_mem y hn⟩]
        apply (abs_abs_sub_abs_le _ _).trans
        rw [sub_sub_sub_cancel_right]
        exact (hu t ht x y).le
      _ = _ := by simp
  rw [profileError,value,ite_eq_right (ha.trans_le ht.1).ne',density_tv,← sub_div,abs_div]
  norm_num
  unfold m at h₂
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  rw [abs_le] at h₂ ⊢
  rw [abs_lt] at h₁
  constructor <;> linarith

theorem antitone (hk : 2 ≤ k) (x : Table k n) : Antitone (discTV x) := by
  apply antitone_nat_of_succ_le
  intro m
  unfold discTV
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [pow_succ]
  calc
    _ ≤ ∑ y, ∑ z, |(K k n ^ m) x z - uniformMass z| * K k n z y := by
      apply sum_le_sum
      intro y _
      rw [Matrix.mul_apply, ← K_stationary y, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro z _
      rw [← sub_mul, abs_mul, abs_of_nonneg (K_nonneg hk z y)]
    _ = _ := by rw [sum_comm]; simp_rw [← mul_sum, K_sum, mul_one]

theorem tv_bounds (hk : 2 ≤ k) (x : Table k n) (m : ℕ) :
    discTV x m ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by unfold discTV; positivity, (antitone hk x (Nat.zero_le m)).trans ?_⟩
  have hc : (0:ℝ) < Fintype.card (Table k n) := by exact_mod_cast Fintype.card_pos
  rw [discTV, pow_zero,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ y : Table k n, ((1 : Matrix (Table k n) (Table k n) ℝ) x y + uniformMass y) := by
      apply sum_le_sum
      intro y _
      rw [Matrix.one_apply, uniformMass]
      split <;> rw [abs_le] <;> constructor <;> linarith [inv_pos.mpr hc]
    _ = _ := by simp [sum_add_distrib, Matrix.one_apply, uniformMass]; norm_num

/-- Uniform endpoint estimates for the limiting density in walk time. -/
def Endpoints (H : ℝ → E k → E k → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    (∀ x ∈ Body k 1, ∀ t ∈ Set.Icc (0:ℝ) a, |value H t x - 1| ≤ δ) ∧
    (∀ x ∈ Body k 1, ∀ t ≥ b, |value H t x| ≤ δ)

theorem uniform_of_endpoints (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Table k n, ∀ t : ℝ, 0 ≤ t → profileError H n x t ≤ ε := by
  obtain ⟨a,b,ha,hab,hs,hl⟩ := hend (ε/3) (by positivity)
  filter_upwards [positive_slab (b := b) hk h ha (show 0 < ε/3 by positivity),
    eventually_ge_atTop 1] with n hn hn'
  intro x t ht
  have hx := embed_mem x hn'
  have hb := tv_bounds hk x ⌊(n:ℝ)^2*t⌋₊
  have mono : Antitone (fun r : ℝ => discTV x ⌊(n:ℝ)^2*r⌋₊) :=
    fun _ _ hle => antitone hk x (Nat.floor_mono (mul_le_mul_of_nonneg_left hle (sq_nonneg _)))
  by_cases hta : t ≤ a
  · have h₁ := hn x a ⟨le_rfl,hab⟩
    have h₂ := hs _ hx a ⟨ha.le,le_rfl⟩
    have h₃ := hs _ hx t ⟨ht,hta⟩
    have h₄ := mono hta
    rw [profileError,abs_le] at h₁ ⊢
    rw [abs_le] at h₂ h₃
    constructor <;> linarith [hb.2]
  by_cases hbt : b ≤ t
  · have h₁ := hn x b ⟨hab,le_rfl⟩
    have h₂ := hl _ hx b le_rfl
    have h₃ := hl _ hx t hbt
    have h₄ := mono hbt
    rw [profileError,abs_le] at h₁ ⊢
    rw [abs_le] at h₂ h₃
    constructor <;> linarith [hb.1]
  exact (hn x t ⟨le_of_not_ge hta,le_of_not_ge hbt⟩).trans (by linarith)

/-- The identification with a heat profile F is explicit, including time zero. -/
theorem scaled (hk : 2 ≤ k) (h : KernelLimit k id H) (hend : Endpoints H)
    {F : E k → ℝ → ℝ} (hid : ∀ x ∈ Body k 1, ∀ t : ℝ, 0 ≤ t → value H t x = F x (t / d k))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Table k n, ∀ s : ℝ, 0 ≤ s →
      |discTV x ⌊(n:ℝ)^2 * d k * s / k⌋₊ - F (embed x) (s / k)| ≤ ε := by
  have hd : (0:ℝ) < d k := by
    exact_mod_cast (show 0 < d k from pow_pos (by omega : 0 < k - 1) 2)
  filter_upwards [uniform_of_endpoints hk h hend he,eventually_ge_atTop 1] with n hn hn'
  intro x s hs
  have ht : 0 ≤ (d k : ℝ) * s / k := by positivity
  have hv := hn x _ ht
  rw [profileError,hid _ (embed_mem x hn') _ ht, div_right_comm,
    mul_div_cancel_left₀ _ hd.ne', ← mul_div_assoc, ← mul_assoc] at hv
  exact hv

theorem nearest_tv (hk : 2 ≤ k) (h : KernelLimit k id H)
    {x : E k} (hx : x ∈ Body k 1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => discTV (nearest n x) ⌊(n:ℝ)^2*t⌋₊) atTop (𝓝 (value H t x)) := by
  let g : Space k → ℝ := fun p => |H p.1 p.2.1 p.2.2 - 1|
  have hg : ContinuousOn g (slab k t t) :=
    ((h.continuous.mono (fun _ (hp : _ ∈ slab k t t) =>
      ⟨ht.trans_le hp.1.1,hp.2⟩)).sub continuousOn_const).abs
  obtain ⟨G,hG⟩ := extension g hg
  have eq (z : E k) (hz : z ∈ Body k 1) :
      (∫ y, G (t,z,y) ∂(law hk : Measure (E k))) / 2 = value H t z := by
    rw [value, ite_eq_right ht.ne']
    congr 1
    exact integral_congr_ae ((body_ae hk).mono fun y hy => hG _ ⟨⟨le_rfl,le_rfl⟩,hz,hy⟩)
  have hl := (moving hk G ((tendsto_const_nhds (x := t)).prodMk_nhds (nearest_limit hk hx))
    tendsto_const_nhds).div_const 2
  dsimp only at hl
  rw [eq x hx] at hl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hl.eventually (Metric.ball_mem_nhds _ (half_pos he)),
    positive_slab (b := t) hk h ht (half_pos he), eventually_ge_atTop 1] with n hn hu hn'
  rw [eq _ (embed_mem _ hn')] at hn
  apply lt_of_le_of_lt (dist_triangle _ (value H t (embed (nearest n x))) _)
  rw [Real.dist_eq]
  exact (add_lt_add_of_le_of_lt (hu (nearest n x) t ⟨le_rfl,le_rfl⟩) hn).trans_eq (add_halves ε)

private lemma row (x : Table k n) (m : ℕ) : ∑ y, (K k n ^ m) x y = 1 := by
  induction m with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum,K_sum,mul_one,ih]

private lemma mass (k n : ℕ) : ∑ y : Table k n, uniformMass y = 1 := by
  simp [uniformMass]

private lemma contract_tv {l : ℝ} {r : ℕ}
    (hl : ∀ z y : Table k n, l ≤ walkDensity r z y) (x : Table k n) (m : ℕ) :
    discTV x (m+r) ≤ (1-l) * discTV x m := by
  have hc : (0:ℝ) < Fintype.card (Table k n) := by exact_mod_cast Fintype.card_pos
  let f := fun z => (K k n ^ m) x z - uniformMass z
  have hf : ∑ z, f z = 0 := by simp [f,sum_sub_distrib,row,mass]
  have stat (y : Table k n) : ∑ z, uniformMass z * (K k n ^ r) z y = uniformMass y := by
    have hs (z : Table k n) : (K k n ^ r) z y = (K k n ^ r) y z :=
      mul_left_cancel₀ hc.ne' (density_symm r z y)
    simp_rw [hs,uniformMass,← mul_sum,row,mul_one]
  let Q := fun z y : Table k n => (K k n ^ r) z y - l * uniformMass y
  have hQ (z y) : 0 ≤ Q z y := by
    unfold Q; rw [sub_nonneg,uniformMass,← div_eq_mul_inv,div_le_iff₀ hc,mul_comm]
    exact hl z y
  have hrow (z) : ∑ y, Q z y = 1-l := by
    simp only [Q,sum_sub_distrib,row,← mul_sum,mass,mul_one]
  have eq (y) : (K k n ^ (m+r)) x y - uniformMass y = ∑ z, f z * Q z y := by
    simp only [Q,mul_sub,sum_sub_distrib,← sum_mul,hf,zero_mul,sub_zero]
    simp only [f,sub_mul,sum_sub_distrib,stat,pow_add,Matrix.mul_apply]
  rw [discTV,discTV,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [eq]
  apply (sum_le_sum (fun y _ => abs_sum_le_sum_abs (fun z => f z * Q z y) univ)).trans
  rw [sum_comm]
  simp_rw [abs_mul,abs_of_nonneg (hQ _ _),← mul_sum,hrow,← sum_mul]
  exact le_of_eq (mul_comm _ _)

theorem late (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k) (h : KernelLimit k id H)
    {δ : ℝ} (he : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ Body k 1, ∀ t ≥ b, |value H t x| ≤ δ := by
  obtain ⟨c,_,hc',_,hu⟩ := two_sided hc hk zero_lt_one
  let l := min c 1
  have hl : 0 < l := lt_min hc' one_pos
  have hq : 0 ≤ 1-l := sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq (by linarith : 1-l < 1)).eventually
      (gt_mem_nhds he))).exists
  refine ⟨j,by positivity,?_⟩
  intro x hx t ht
  apply le_of_tendsto (nearest_tv hk h hx (lt_of_lt_of_le (by positivity) ht)).abs
  filter_upwards [hu] with n hn
  have lower (z y : Table k n) : l ≤ walkDensity (n^2) z y :=
    (min_le_left _ _).trans (hn (n^2) (by simp) z y).1
  let z := nearest n x
  have step (i : ℕ) : discTV z (n^2*i) ≤ (1-l)^i := by
    induction i with
    | zero => rw [pow_zero]; exact (tv_bounds hk _ _).2
    | succ i ih =>
      rw [Nat.mul_succ,pow_succ' (1-l) i]
      exact (contract_tv lower z (n^2*i)).trans (mul_le_mul_of_nonneg_left ih hq)
  rw [abs_of_nonneg (tv_bounds hk _ _).1]
  apply le_trans _ ((step j).trans hj'.le)
  apply antitone hk
  apply Nat.le_floor
  push_cast
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

private theorem small_mass (hk : 2 ≤ k) {δ : ℝ} (he : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ x : Table k n,
      ∑ y ∈ graphBall x (ρ*n), uniformMass y ≤ δ := by
  obtain ⟨c,C,hc,hC,hv⟩ := ballGrowth hk
  have hd : 0 < d k := pow_pos (by omega : 0 < k - 1) 2
  let ρ := min 1 (δ*c/C)
  have hr : 0 < ρ := lt_min one_pos (by positivity)
  have hp : C * ρ ^ d k ≤ δ*c := by
    rw [mul_comm,← le_div_iff₀ hC]
    exact (pow_le_of_le_one hr.le (min_le_left _ _) hd.ne').trans (min_le_right _ _)
  refine ⟨ρ,hr,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ρ))] with n hn hn' x
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : 1 ≤ ρ*n := by rw [mul_comm]; exact (div_le_iff₀ hr).mp hn'
  have lo := (hv n hn x n hn₁).1
  rw [min_self] at lo
  have hi := (hv n hn x _ hn₂).2
  rw [min_eq_left (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left _ _)),mul_pow] at hi
  simp only [uniformMass,sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (Table k n))]
  apply hi.trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (n:ℝ)^d k)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he.le
  exact lo.trans (by unfold graphVolume; exact_mod_cast card_le_univ _)

private lemma overlap (x : Table k n) (m : ℕ) (r : ℝ) :
    1 - discTV x m ≤ (∑ y ∈ graphBall x r, uniformMass y) +
      ∑ y : Table k n with r < ((graph k n).dist x y : ℝ), (K k n ^ m) x y := by
  let P := fun y => (K k n ^ m) x y
  let A := fun y => |P y - uniformMass y|
  have h : (∑ y, (P y + uniformMass y - A y)) ≤
      ∑ y, if ((graph k n).dist x y : ℝ) ≤ r then 2*uniformMass y else 2*P y := by
    apply sum_le_sum
    intro y _
    unfold A
    split
    · linarith [le_abs_self (P y - uniformMass y)]
    · linarith [neg_le_abs (P y - uniformMass y)]
  rw [sum_sub_distrib,sum_add_distrib,mass, sum_ite] at h
  simp only [P,A,not_le,← mul_sum,row] at h
  unfold discTV graphBall
  linarith

theorem early (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k) (h : KernelLimit k id H)
    {δ : ℝ} (he : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Body k 1, ∀ t ∈ Set.Icc (0:ℝ) a, |value H t x - 1| ≤ δ := by
  obtain ⟨ρ,hr,hρ⟩ := small_mass hk (half_pos he)
  obtain ⟨R,hR,htail⟩ := (gaussian_tail hc hk).small (half_pos he)
  refine ⟨(ρ/R)^2,by positivity,?_⟩
  intro x hx t ht
  rcases ht.1.eq_or_lt with h0|ht'
  · simp [← h0,value,he.le]
  apply le_of_tendsto ((nearest_tv hk h hx ht').sub_const 1).abs
  filter_upwards [hρ,eventually_ge_atTop 1] with n hmass hn
  let z := nearest n x
  let m := ⌊(n:ℝ)^2*t⌋₊
  change |discTV z m - 1| ≤ δ
  rw [abs_of_nonpos (sub_nonpos.mpr (tv_bounds hk z m).2),neg_sub]
  have hb : R * Real.sqrt m ≤ ρ*n := by
    rw [mul_comm,← le_div_iff₀ hR,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    apply (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^2*t)).trans
    rw [mul_comm ρ, mul_div_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)
  have ha : ∑ y ∈ graphBall z (R * Real.sqrt m), uniformMass y ≤ δ/2 :=
    (sum_le_sum_of_subset_of_nonneg (graphBall_mono z hb)
      (by intros; unfold uniformMass; positivity)).trans (hmass z)
  apply (overlap z m (R * Real.sqrt m)).trans
  rw [← add_halves δ]
  apply add_le_add ha
  by_cases hm : m = 0
  · rw [hm,pow_zero]
    rw [sum_eq_zero]
    · positivity
    intro y hy
    have hy' := (mem_filter.mp hy).2
    rw [Matrix.one_apply,ite_eq_right]
    intro heq
    subst y
    simp at hy'
  exact (htail n hn m (Nat.pos_of_ne_zero hm) z).le

theorem endpoints (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (h : KernelLimit k id H) : Endpoints H := by
  intro δ he
  obtain ⟨a,ha,hs⟩ := early hk hc h he
  obtain ⟨b,_,hl⟩ := late hk hc h he
  exact ⟨a,max a b,ha,le_max_left _ _,hs,fun x hx t ht =>
    hl x hx t ((le_max_right _ _).trans ht)⟩

theorem profile (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hd : Unique.Integrated.SobolevDensity k) :
    ∃ H, KernelLimit k id H ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ x : Table k n, ∀ t : ℝ, 0 ≤ t → profileError H n x t ≤ ε := by
  obtain ⟨H,h⟩ := Unique.Integrated.kernel_limit hk hc hd
  exact ⟨H,h,fun _ he => uniform_of_endpoints hk h (endpoints hk hc h) he⟩

open BirkhoffMix.Unique
private theorem initial (hk : 2 ≤ k) {P : HeatKernel k} (hP : NeumannSpec k 1 P)
    {x : V k} (hx : x ∈ relativeBody k 1) : heatTV P 1 0 x = 1 := by
  have := relativeUniform_prob (show 0 < k by omega) one_pos
  rw [heatTV,hP.zero x hx,tv_comm]
  refine tv_singular ⟨{x},measurableSet_singleton x,?_,by simp⟩
  have : Nontrivial (V k) := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ (V k) by
      rw [finrank_V]
      unfold d
      exact Nat.pow_pos (by omega))
  rw [relativeUniform, smul_apply, smul_eq_mul]
  exact mul_eq_zero_of_right _ (nonpos_iff_eq_zero.mp
    ((Measure.restrict_le_self {x}).trans_eq (measure_singleton x)))

theorem walkHeat_tv (hk : 2 ≤ k) {P : HeatKernel k} (hP : NeumannSpec k 1 P)
    {x : E k} (hx : x ∈ Body k 1) {t : ℝ} (ht : 0 ≤ t) :
    value (walkHeat hk) t x = heatTV P 1 (t / d k : ℝ).toNNReal (centered x) := by
  have hx' := centered_mem hx
  rcases ht.eq_or_lt with h0|ht'
  · simp [← h0,value,initial hk hP hx']
  have hk' : 0 < k := by omega
  have hs := heat_time_pos hk ht'
  have := hP.markov (t / d k : ℝ).toNNReal
  have := relativeUniform_prob hk' one_pos
  have he := hP.eq_withDensity hk' one_pos hs hx'
  have hac : P (t / d k : ℝ).toNNReal (centered x) ≪ relativeUniform k 1 := by
    rw [he]; exact withDensity_absolutelyContinuous _ _
  have hm := neumannDensity_measurable hk' one_pos hs (centered x)
  have hg : Measurable (fun y => |walkHeat hk t x y - 1|) :=
    continuous_abs.measurable.comp ((hm.comp continuous_centered.measurable).sub (measurable_const (a := (1:ℝ))))
  rw [value,ite_eq_right ht'.ne',bodyUniform,integral_map continuous_translate.measurable.aemeasurable
    hg.aestronglyMeasurable,heatTV,tv_density hac,he]
  congr 1
  apply integral_congr_ae
  have ae_relativeBody : ∀ᵐ y ∂relativeUniform k 1, y ∈ relativeBody k 1 :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k 1).measurableSet) _
  filter_upwards [Measure.rnDeriv_withDensity (relativeUniform k 1) hm.ennreal_ofReal,
    ae_relativeBody] with y hy hy'
  simp only [walkHeat,heatDensity,centered_translate,hy,
    ENNReal.toReal_ofReal (neumannDensity_pos hk' one_pos hs hx' hy').le,abs_sub_comm]

/-- The slab conclusion of Unique suffices, independently of how the
Neumann kernel was identified. -/
theorem heat_limit (hk : 2 ≤ k)
    (hu : ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b) :
    KernelLimit k id (walkHeat hk) := by
  refine ⟨tendsto_id,walkHeat_regular hk,?_,?_,hu⟩
  · intro t ht x hx y hy
    exact neumannDensity_pos (by omega) one_pos (heat_time_pos hk ht)
      (centered_mem hx) (centered_mem hy)
  · intro t _ x _ y _
    exact neumannDensity_symmetric (by omega) one_pos _ _ _

/-- Uniform approximation of distances to the respective stationary laws. -/
theorem heat_profile (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hu : ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b)
    {P : HeatKernel k} (hP : NeumannSpec k 1 P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Table k n, ∀ t : ℝ, 0 ≤ t →
      |discTV x ⌊(n:ℝ)^2*t⌋₊ -
        heatTV P 1 (t / d k : ℝ).toNNReal (centered (embed x))| ≤ ε := by
  have h := heat_limit hk hu
  filter_upwards [uniform_of_endpoints hk h (endpoints hk hc h) hε,
    eventually_ge_atTop 1] with n hn hn' x t ht
  rw [← walkHeat_tv hk hP (embed_mem x hn') ht]
  exact hn x t ht

theorem heat_profile_scaled (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hu : ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b)
    {P : HeatKernel k} (hP : NeumannSpec k 1 P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Table k n, ∀ s : ℝ, 0 ≤ s →
      |discTV x ⌊(n:ℝ)^2 * d k * s / k⌋₊ -
        heatTV P 1 (s / k : ℝ).toNNReal (centered (embed x))| ≤ ε := by
  have h := heat_limit hk hu
  exact scaled hk h (endpoints hk hc h) (F := fun x s => heatTV P 1 s.toNNReal (centered x))
    (fun _ hx _ ht => walkHeat_tv hk hP hx ht) hε

end BirkhoffMix.Profile
