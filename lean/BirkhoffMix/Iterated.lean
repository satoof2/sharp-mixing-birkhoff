module
public import BirkhoffMix.Main
public import BirkhoffMix.Crossing
import BirkhoffMix.Concavity.KLS
import BirkhoffMix.Delmotte.Handoff

@[expose] public section
noncomputable section

namespace BirkhoffMix.Iterated
open Filter Finset Set BirkhoffMix.Unique WalkWeak WalkCompact
open scoped Classical Topology

variable {k n : ℕ} {P : (k : ℕ) → HeatKernel k}

def statistic (σ : MixStart) (f : Table k n → ℝ) : ℝ :=
  match σ with
  | .vertex => f (vertex k n)
  | .worst => univ.sup' univ_nonempty f

def continuousStat (σ : MixStart) (g : V k → ℝ) : ℝ :=
  match σ with
  | .vertex => g (identityStart k)
  | .worst => ⨆ x : relativeBody k 1, g x.val

theorem embed_vertex (hn : 1 ≤ n) : embed (vertex k n) = identityVertex k := by
  ext ⟨i,j⟩
  rw [identityVertex_apply]
  change ((if i = j then n else 0 : ℤ) : ℝ) / n = _
  split <;> simp [show (n:ℝ) ≠ 0 by positivity]

/-- Pass a uniform grid approximation to either statistic. The mesh limit
is taken with the dimension and the positive normalization fixed. -/
theorem grid_stat (hk : 2 ≤ k) (σ : MixStart)
    (f : (n : ℕ) → Table k n → ℝ) (g : V k → ℝ) {r : ℝ} (hr : 0 < r)
    (hg : Continuous (fun x : Body k 1 => g (centered x.val)))
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Table k n,
      |f n x - r * g (centered (embed x))| ≤ ε) :
    Tendsto (fun n => statistic σ (f n)) atTop (𝓝 (r * continuousStat σ g)) := by
  cases σ with
  | vertex =>
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hf _ (half_pos he), eventually_ge_atTop 1] with n hn hn'
    have hv := hn (vertex k n)
    rw [embed_vertex hn', ← translate_identityStart, centered_translate] at hv
    rw [Real.dist_eq]
    exact hv.trans_lt (half_lt_self he)
  | worst =>
    let : CompactSpace (Body k 1) := isCompact_iff_compactSpace.mp (compact_body k 1)
    let G := fun x : Body k 1 => g (centered x.val)
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn
      (show (Set.univ : Set (Body k 1)).Nonempty from
        ⟨⟨_,identityVertex_mem k⟩,mem_univ _⟩) (show Continuous G from hg).continuousOn
    have hmax (x : Body k 1) : G x ≤ G z := hz (Set.mem_univ _)
    have heq : continuousStat .worst g = G z := by
      have hu (x : relativeBody k 1) : g x.val ≤ G z := by
        have hh := hmax ⟨translate 1 x.val,x.property⟩
        simpa only [G,centered_translate] using hh
      let y : relativeBody k 1 := ⟨centered z.val,centered_mem z.property⟩
      have : Nonempty (relativeBody k 1) := ⟨y⟩
      exact le_antisymm (ciSup_le hu)
        (le_ciSup (f := fun x : relativeBody k 1 => g x.val)
          ⟨G z,forall_mem_range.mpr hu⟩ y)
    rw [heq]
    have hcont : ContinuousOn (fun x : E k => g (centered x)) (Body k 1) :=
      continuousOn_iff_continuous_domRestrict.mpr hg
    have ht : Tendsto (fun n => r * g (centered (embed (nearest n z.val)))) atTop
        (𝓝 (r * G z)) := by
      refine tendsto_const_nhds.mul ((hcont z.val z.property).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨nearest_limit hk z.property,?_⟩))
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact embed_mem _ hn
    apply tendsto_order.mpr
    constructor
    · intro b hb
      let ε := (r * G z - b) / 2
      have he : 0 < ε := half_pos (sub_pos.mpr hb)
      filter_upwards [hf ε he,ht.eventually (lt_mem_nhds
        (show b + ε < r * G z by unfold ε; linarith))] with n hn hn'
      apply lt_of_lt_of_le _ (le_sup' (f n) (Finset.mem_univ (nearest n z.val)))
      change b + ε < r * g (centered (embed (nearest n z.val))) at hn'
      linarith [(abs_le.mp (hn (nearest n z.val))).1]
    · intro b hb
      filter_upwards [hf _ (half_pos (sub_pos.mpr hb)),eventually_ge_atTop 1] with n hn hn'
      change univ.sup' univ_nonempty (f n) < b
      rw [sup'_lt_iff]
      intro x _
      have hu : r * g (centered (embed x)) ≤ r * G z :=
        mul_le_mul_of_nonneg_left (hmax ⟨_,embed_mem x hn'⟩) hr.le
      linarith [(abs_le.mp (hn x)).2]

def firstStep (α : ℝ) (x : Table k n) : ℕ := sInf {m : ℕ | discTV x m ≤ α}

def steps (σ : MixStart) (k n : ℕ) (α : ℝ) : ℕ :=
  match σ with
  | .vertex => firstStep α (vertex k n)
  | .worst => univ.sup' univ_nonempty (firstStep (k := k) (n := n) α)

def distance (σ : MixStart) (k n m : ℕ) : ℝ :=
  statistic σ (fun x : Table k n => discTV x m)

/-- The maximum of first passage times is itself the first passage time
of the maximum distance, once each starting point reaches the level. -/
theorem steps_le_iff (hk : 2 ≤ k) {α : ℝ}
    (hf : ∀ x : Table k n, ∃ m, discTV x m ≤ α) (σ : MixStart) (m : ℕ) :
    steps σ k n α ≤ m ↔ distance σ k n m ≤ α := by
  have point (x : Table k n) : firstStep α x ≤ m ↔ discTV x m ≤ α := by
    rw [firstStep, Nat.sInf_def (show {j : ℕ | discTV x j ≤ α}.Nonempty from hf x)]
    exact ⟨fun h => (Profile.antitone hk x h).trans (hitStep_spec _ _ (hf x)),
      hitStep_min _ _ (hf x)⟩
  cases σ with
  | vertex => exact point _
  | worst =>
    simp only [steps,distance,statistic,sup'_le_iff,point]

theorem eventual_first_passage (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hu : ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b)
    {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, ∀ σ : MixStart,
      IsLeast {m : ℕ | distance σ k n m ≤ α} (steps σ k n α) := by
  have h := Profile.heat_limit hk hu
  have hu' := Crossing.uniform_crossing hk h (Profile.endpoints hk hc h) ha
  filter_upwards [hu' 1 one_pos,eventually_ge_atTop 1] with n hn hn' σ
  have hf (x : Table k n) : ∃ m, discTV x m ≤ α := (hn hn' x).choose
  exact ⟨(steps_le_iff hk hf σ _).mp le_rfl,fun m hm => (steps_le_iff hk hf σ m).mpr hm⟩

theorem steps_normalized (σ : MixStart) (α : ℝ) :
    statistic σ (fun x : Table k n => (firstStep α x : ℝ) / (n:ℝ)^2) =
      (steps σ k n α : ℝ) / (n:ℝ)^2 := by
  cases σ with
  | vertex => rfl
  | worst =>
    let f : Table k n → ℕ := firstStep α
    obtain ⟨z,hz,he⟩ := exists_mem_eq_sup' Finset.univ_nonempty f
    change univ.sup' univ_nonempty (fun x => (f x : ℝ) / (n:ℝ)^2) =
      (↑(univ.sup' univ_nonempty f) : ℝ) / (n:ℝ)^2
    apply le_antisymm
    · apply sup'_le
      intro x hx
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_sup' f hx) (sq_nonneg _)
    · rw [he]
      exact le_sup' (fun x => (f x : ℝ) / (n:ℝ)^2) hz

theorem fixed_time (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hu : ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b)
    (hP : NeumannSpec k 1 (P k)) (σ : MixStart) {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ => (steps σ k n α : ℝ) / ((k:ℝ) * (n:ℝ)^2)) atTop
      (𝓝 ((d k : ℝ) * hit (Fσ P σ k) α / k)) := by
  let g := fun v : V k => hit (fun t => heatTV (P k) 1 t.toNNReal v) α
  have hd : (0:ℝ) < d k := by
    exact_mod_cast (show 0 < d k from pow_pos (by omega : 0 < k-1) 2)
  obtain ⟨ht,_,he⟩ := Crossing.heat_crossing hk hc hu hP ha
  have hg : Continuous (fun x : Body k 1 => g (centered x.val)) := by
    rw [show (fun x : Body k 1 => g (centered x.val)) = Crossing.τ (walkHeat hk) α
      from (funext he).symm]
    exact ht
  have eq : continuousStat σ g = hit (Fσ P σ k) α := by
    cases σ with
    | vertex => rfl
    | worst => exact (hit_worstTV_eq_iSup (by omega) hP ha.1).symm
  have hl := grid_stat hk σ (fun n x => (firstStep α x : ℝ) / (n:ℝ)^2) g hd hg
  have hlim := hl (by
    intro ε hε
    filter_upwards [(Crossing.max_hit_error hk hc hu hP ha).eventually (gt_mem_nhds hε)] with n hn
    intro x
    exact (le_sup' _ (Finset.mem_univ x)).trans (le_of_lt hn))
  simp_rw [steps_normalized,eq] at hlim
  simpa only [div_div, mul_comm _ (k:ℝ)] using hlim.div_const (k:ℝ)

theorem fixed_profile (hk : 2 ≤ k) (hc : UniformFiniteGaussianAndPHI k)
    (hu : ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b)
    (hP : NeumannSpec k 1 (P k)) (σ : MixStart) {c : ℝ} (hc' : 0 < c) :
    Tendsto (fun n : ℕ => distance σ k n ⌊c*k*(n:ℝ)^2⌋₊) atTop
      (𝓝 (Fσ P σ k (c*k / d k))) := by
  let g := fun v : V k => heatTV (P k) 1 (c*k / d k : ℝ).toNNReal v
  have hp : 0 < c * (k:ℝ) := by positivity
  have hg : Continuous (fun x : Body k 1 => g (centered x.val)) := by
    have hv : Continuous (fun x : Body k 1 => Profile.value (walkHeat hk) (c*k) x.val) :=
      (Crossing.value_continuous hk (Profile.heat_limit hk hu)).comp_continuous
        (continuous_const.prodMk continuous_subtype_val) (fun x => ⟨hp,x.property⟩)
    exact hv.congr fun x => Profile.walkHeat_tv hk hP x.property hp.le
  have eq : continuousStat σ g = Fσ P σ k (c*k / d k) := by
    cases σ with
    | vertex => rfl
    | worst => exact (worstTV_eq_iSup _ _).symm
  rw [← eq, ← one_mul (continuousStat σ g)]
  refine grid_stat hk σ (fun n x => discTV x ⌊c*k*(n:ℝ)^2⌋₊) g one_pos hg ?_
  intro ε hε
  filter_upwards [Profile.heat_profile hk hc hu hP hε] with n hn
  intro x
  rw [one_mul, mul_comm (c * (k:ℝ))]
  exact hn x _ hp.le

/-- Finite-dimensional correction before rounding the critical walk step. -/
theorem critical_clock (hk : 2 ≤ k) (n : ℕ) :
    (n:ℝ)^2 * d k / (2*k) = (k * (n:ℝ)^2 / 2) * (1 - 1 / (k:ℝ))^2 := by
  have hp : (k:ℝ) ≠ 0 := by positivity
  simp only [d,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  field_simp

theorem critical_clock_two (n : ℕ) :
    (n:ℝ)^2 * d 2 / (2*2) = (n:ℝ)^2 / 4 := by norm_num [d]

theorem dimension_ratio :
    Tendsto (fun k : ℕ => (d k : ℝ) / (k:ℝ)^2) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => 1 / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun k : ℕ => (1 - 1 / (k:ℝ))^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).pow 2
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [d,Nat.cast_pow,Nat.cast_sub hk,Nat.cast_one]
  have hp : (k:ℝ) ≠ 0 := by positivity
  field_simp

theorem outer_time (hP : ∀ k ≥ 2, NeumannSpec k 1 (P k)) (hK : IsotropicCheegerBound)
    (σ : MixStart) {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun k : ℕ => (d k : ℝ) * hit (Fσ P σ k) α / k) atTop (𝓝 (1/2)) := by
  have hh := (main hP hK σ).2 α ha
  unfold HalfLimit at hh
  have ht := dimension_ratio.mul hh
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hp : (k:ℝ) ≠ 0 := by positivity
  field_simp

theorem clock_limit (c : ℝ) :
    Tendsto (fun k : ℕ => c * (k:ℝ)^2 / d k) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds (x := c)).div dimension_ratio one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun k => by simp only [Pi.div_apply, div_div_eq_mul_div])

theorem outer_profile (hP : ∀ k ≥ 2, NeumannSpec k 1 (P k)) (hK : IsotropicCheegerBound)
    (σ : MixStart) {c : ℝ} (hc : 0 < c) (hne : c ≠ 1/2) :
    Tendsto (fun k : ℕ => Fσ P σ k (c*k / d k)) atTop
      (𝓝 (if c < 1/2 then 1 else 0)) := by
  obtain ⟨a,b,ha,hac,hcb,he⟩ : ∃ a b : ℝ, 0 < a ∧ a < c ∧ c < b ∧
      (b < 1/2 ∨ 1/2 < a) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨c/2,(c+1/2)/2,by linarith,by linarith,by linarith,Or.inl (by linarith)⟩
    · exact ⟨(c+1/2)/2,c+1,by linarith,by linarith,by linarith,Or.inr (by linarith)⟩
  have hl (r : ℝ) (hr : a ≤ r) (hr' : r ≤ b) :
      Tendsto (fun k : ℕ => Fσ P σ k (r/k)) atTop
        (𝓝 (if c < 1/2 then 1 else 0)) := by
    have ht := Fσ_tendsto hP hK σ r (ha.trans_le hr) (by rcases he with hh|hh <;> linarith)
    rcases he with hh | hh
    · simpa only [ite_eq_left (show r < 1/2 by linarith),ite_eq_left (show c < 1/2 by linarith)] using ht
    · simpa only [ite_eq_right (show ¬ r < 1/2 by linarith),ite_eq_right (show ¬ c < 1/2 by linarith)] using ht
  have hab := (hac.trans hcb).le
  have hb : ∀ᶠ k : ℕ in atTop, Fσ P σ k (b/k) ≤ Fσ P σ k (c*k / d k) ∧
      Fσ P σ k (c*k / d k) ≤ Fσ P σ k (a/k) := by
    filter_upwards [eventually_ge_atTop 2,(clock_limit c).eventually
      (Ioo_mem_nhds hac hcb)] with k hk h
    have hp : 0 < (k:ℝ) := by positivity
    have hd : 0 < (d k : ℝ) := by
      exact_mod_cast (show 0 < d k from pow_pos (by omega : 0 < k-1) 2)
    have ht : c * k / d k = (c * (k:ℝ)^2 / d k) / k := by field_simp
    rw [ht]
    have hm := Fσ_antitone hP σ k hk
    have hb' := hc.trans hcb
    exact ⟨hm (by positivity : 0 ≤ c * (k:ℝ)^2 / d k / k) (by positivity : 0 ≤ b / k)
      (div_le_div_of_nonneg_right h.2.le hp.le),
      hm (by positivity : 0 ≤ a / k) (by positivity : 0 ≤ c * (k:ℝ)^2 / d k / k)
        (div_le_div_of_nonneg_right h.1.le hp.le)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl b hab le_rfl) (hl a le_rfl hab)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

/-- The inner limit exists separately in every fixed dimension. -/
def IteratedTime (σ : MixStart) : Prop :=
  ∀ α ∈ Ioo (0:ℝ) 1, ∃ b : ℕ → ℝ,
    (∀ k : ℕ, 2 ≤ k → Tendsto
      (fun n : ℕ => (steps σ k n α : ℝ) / ((k:ℝ) * (n:ℝ)^2)) atTop (𝓝 (b k))) ∧
    Tendsto b atTop (𝓝 (1/2))

def IteratedProfile (σ : MixStart) : Prop :=
  ∀ c : ℝ, 0 < c → c ≠ 1/2 → ∃ b : ℕ → ℝ,
    (∀ k : ℕ, 2 ≤ k → Tendsto
      (fun n : ℕ => distance σ k n ⌊c*k*(n:ℝ)^2⌋₊) atTop (𝓝 (b k))) ∧
    Tendsto b atTop (𝓝 (if c < 1/2 then 1 else 0))

/-- applications.tex, th:discrete. First take the margin limit, then the dimension limit. -/
theorem discrete (hc : ∀ k ≥ 2, UniformFiniteGaussianAndPHI k)
    (hu : ∀ k (hk : 2 ≤ k), ∀ a b : ℝ, 0 < a → UniformKernelLimit k (heatDensity hk) a b)
    (hK : IsotropicCheegerBound) :
    ∀ σ, IteratedTime σ ∧ IteratedProfile σ := by
  intro σ
  constructor
  · intro α ha
    exact ⟨_,fun k hk => fixed_time hk (hc k hk) (hu k hk) (unitHeatKernel_spec k hk) σ ha,
      outer_time unitHeatKernel_spec hK σ ha⟩
  · intro c hpos hne
    exact ⟨_,fun k hk => fixed_profile hk (hc k hk) (hu k hk) (unitHeatKernel_spec k hk) σ hpos,
      outer_profile unitHeatKernel_spec hK σ hpos hne⟩

/-- Variant with explicit inputs for the finite transfer, the Sobolev graph
identification and the Cheeger estimate. -/
theorem discrete_of_sameGraph (hD : InfiniteDelmotte.{0})
    (hs : ∀ k ≥ 2, Resolution.sameGraph k) (hK : IsotropicCheegerBound) :
    ∀ σ, IteratedTime σ ∧ IteratedProfile σ :=
  discrete (transfer hD) (fun k hk _ _ ha =>
    Resolution.uniform_of_sameGraph hk (transfer hD k hk) (hs k hk) ha) hK

/-- The discrete cutoff theorem for both starts. For each fixed dimension
the margin tends to infinity first. The outer limit uses the exact clock
correction, with no uniformity in the dimension required. -/
theorem discrete_unconditional : ∀ σ, IteratedTime σ ∧ IteratedProfile σ :=
  discrete uniformFiniteGaussianAndPHI (fun _ hk => Unique.uniformKernelLimit hk)
    isotropicCheegerBound

end BirkhoffMix.Iterated
