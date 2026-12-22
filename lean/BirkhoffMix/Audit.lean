module
public import BirkhoffMix.Window
public import BirkhoffMix.Canonical
public import BirkhoffMix.SegmentFinite
public import BirkhoffMix.SegmentHeat
public import BirkhoffMix.Passage
import all BirkhoffMix.Threshold
import BirkhoffMix.Concavity.KLS
import BirkhoffMix.Delmotte.Handoff
import Lean

/-!
60: standard aggregate; optional ticket 38 is intentionally a separate build.
45f transfers InfiniteDelmotte on the infinite product, not on a finite graph.
The conditional discrete interface has three inputs; the theorem below discharges
all three. Its iterated limits take n first, then k; the critical c = 1/2 is excluded.
The concrete Cheeger witness uses BKL.Localization.exists_isotropicBound
inside KLS. WindowBKL is checked separately. For the root and all-module
inventories, run python3 scripts/verify.py from the package root.
-/
public section
namespace BirkhoffMix.Audit
open Filter Asymptotics
open scoped Topology NNReal

/-- th:main, canonical kernel; the Cheeger input is discharged via KLS/BKL. -/
theorem continuous : ∀ σ, StepLimit (Fσ unitHeatKernel σ) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, HalfLimit unitHeatKernel σ α :=
  (mixing_cutoff isotropicCheegerBound).1

/-- Expose the step limit without requiring clients to unfold the private definition. -/
theorem continuous_step (σ : MixStart) (c : ℝ) (hc : 0 < c) (hne : c ≠ 1/2) :
    Tendsto (fun k => Fσ unitHeatKernel σ k (c / (k : ℝ))) atTop
      (𝓝 (if c < 1/2 then 1 else 0)) :=
  (continuous σ).1 c hc hne

/-- co:ratio for any two starts and any two fixed levels in (0, 1). -/
theorem continuous_ratio (σ τ : MixStart) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k => hit (Fσ unitHeatKernel σ k) α / hit (Fσ unitHeatKernel τ k) β)
      atTop (𝓝 1) :=
  ratio unitHeatKernel_spec isotropicCheegerBound σ τ hα hβ

/-- Lemma 10.3 on the two bodies, with the isoperimetric input supplied. -/
theorem gap :
    ∃ B : ℕ → ℝ, (∀ k ≥ 2, GapPI (relativeUniform k k) (B k) ∧
      GapPI (relativeUniform k 1) (B k / (k : ℝ)^2)) ∧
      B =O[atTop] (fun k : ℕ => Real.log k) ∧
      (fun k : ℕ => B k / (k : ℝ)^2) =O[atTop]
        (fun k : ℕ => Real.log k / (k : ℝ)^2) :=
  gap_bounds isotropicCheegerBound

/-- co:window, both starts; fixed level before the asymptotic constant. -/
theorem standard_window : ∀ a ∈ Set.Ioo (0 : ℝ) (1/2),
    maxWindow unitHeatKernel a =O[atTop] windowScale :=
  window unitHeatKernel_spec isotropicCheegerBound

/-- The standard window bound for either starting profile. -/
theorem standard_window_start (σ : MixStart) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) (1/2)) :
    mixWindow unitHeatKernel σ a =O[atTop] windowScale := by
  obtain ⟨C, hC⟩ := (standard_window a ha).bound
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2, hC] with k hk hc
  apply le_trans _ hc
  rw [Real.norm_eq_abs, abs_of_nonneg (mixWindow_nonneg hk (unitHeatKernel_spec k hk) ha σ),
    Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  cases σ with
  | vertex => exact le_max_right _ _
  | worst => exact le_max_left _ _

/-- prop:segment, cosine density of the canonical kernel at positive times. -/
theorem segment_density {t : ℝ≥0} (ht : 0 < t) {x : V 2} (hx : x ∈ relativeBody 2 1) :
    unitHeatKernel 2 t x = (relativeUniform 2 1).withDensity
      (fun y => ENNReal.ofReal (SegmentHeat.density t (SegmentHeat.coord x) (SegmentHeat.coord y))) :=
  SegmentHeat.cosineDensity (unitHeatKernel_spec 2 (by decide))
    (neumannUnique (by decide) (by norm_num)) ht hx

/-- prop:segment, canonical kernel, with uniqueness discharged. -/
theorem segment_endpoint {t : ℝ≥0} (ht : 0 < t) {x : V 2}
    (hx : x ∈ relativeBody 2 1) :
    heatTV (unitHeatKernel 2) 1 t x ≤
      heatTV (unitHeatKernel 2) 1 t (SegmentHeat.point 0) ∧
    heatTV (unitHeatKernel 2) 1 t (SegmentHeat.point 0) =
      heatTV (unitHeatKernel 2) 1 t (SegmentHeat.point 1) :=
  SegmentHeat.heatTV_endpointMax (unitHeatKernel_spec 2 (by decide))
    (neumannUnique (by decide) (by norm_num)) ht hx

/-- Uniform profile comparison at fixed k, for every start and t ≥ 0. -/
theorem profile (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ x : Table k n, ∀ t : ℝ, 0 ≤ t →
      |discTV x ⌊(n:ℝ)^2*t⌋₊ - heatTV (unitHeatKernel k) 1
        (t / d k : ℝ).toNNReal (Unique.centered (embed x))| ≤ ε :=
  Profile.heat_profile hk (uniformFiniteGaussianAndPHI k hk)
    (Unique.uniformKernelLimit hk) (unitHeatKernel_spec k hk) hε

/-- The joint supremum over all starts and all nonnegative times tends to zero. -/
theorem profile_sup (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => ⨆ x : Table k n, ⨆ t : Set.Ici (0 : ℝ),
      |discTV x ⌊(n : ℝ)^2 * t.val⌋₊ - heatTV (unitHeatKernel k) 1
        (t.val / d k : ℝ).toNNReal (Unique.centered (embed x))|) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [profile k hk (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ =>
    Real.iSup_nonneg fun _ => abs_nonneg _)]
  exact lt_of_le_of_lt (ciSup_le fun x => ciSup_le fun t => hn x t.val t.property)
    (half_lt_self hε)

/-- Uniform hitting-time error for fixed dimension and fixed level. -/
theorem crossing (k : ℕ) (hk : 2 ≤ k) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Finset.univ.sup' Finset.univ_nonempty fun x : Table k n =>
      |((sInf {m : ℕ | discTV x m ≤ α} : ℕ) : ℝ) / (n:ℝ)^2 -
        (d k : ℝ) * hit (fun t => heatTV (unitHeatKernel k) 1 t.toNNReal
          (Unique.centered (embed x))) α|) atTop (𝓝 0) :=
  Crossing.max_hit_error hk (uniformFiniteGaussianAndPHI k hk)
    (Unique.uniformKernelLimit hk) (unitHeatKernel_spec k hk) ha

/-- th:discrete with all three analytic inputs supplied. -/
theorem discrete : ∀ σ, Iterated.IteratedTime σ ∧ Iterated.IteratedProfile σ :=
  Iterated.discrete_of_sameGraph infiniteDelmotte
    (fun _ hk => Unique.Resolution.Graph.same_graph hk) isotropicCheegerBound

end BirkhoffMix.Audit

#print BirkhoffMix.Iterated.discrete_of_sameGraph
#print BirkhoffMix.Audit.discrete
#print axioms BirkhoffMix.Audit.discrete
#print axioms BirkhoffMix.transfer
#print axioms BirkhoffMix.infiniteDelmotte
#print axioms BirkhoffMix.Unique.Resolution.Graph.same_graph
#print axioms BirkhoffMix.isotropicCheegerBound

#check BirkhoffMix.main
#print axioms BirkhoffMix.main

#check BirkhoffMix.window
#print axioms BirkhoffMix.window

#check BirkhoffMix.obstruction
#print axioms BirkhoffMix.obstruction

#check BirkhoffMix.Iterated.discrete_unconditional
#print axioms BirkhoffMix.Iterated.discrete_unconditional

/-!
## 論文との対応・外部入力台帳（60 再監査）

* 26 / intro prop:vanish: `Canonical.realization` で反射過程の入力を構成し、
  `vanish` で臨界時刻の最大成分を評価する。外部入力 0。
  `early_time` は頂点での混合時刻の下界、`gap` は補題 10.3 の二つの評価。
* 36 / intro th:main, co:ratio: `main` は核仕様と Cheeger 入力を残す。
  `mixing_cutoff` は標準核を構成済みで Cheeger 入力だけを残す。
  `continuous`、`continuous_step`、`continuous_ratio` は外部入力 0。
  固定 c > 0, c ≠ 1/2、固定 0 < α < 1。臨界時刻の TV は主張しない。
* 37 / intro co:window: `window` は核仕様と Cheeger 入力を残す。
  `standard_window` と `standard_window_start` は外部入力 0。a を先に固定。
  窓幅の評価を中心からの各閾値の誤差と取り違えない。
* 41 / applications prop:obstruction: `obstruction` は外部入力 0。
  n=k、床((1-δ)k³ log k)、0<δ<1。`Iterated.first_passage` は各 k≥2, n>0 で成立。
  `Iterated.diagonal_diverges` は両始点で実際の初到達時刻 / k³ の発散を示す。
* 42 / applications prop:segment: `spectrum_K`、`inverse_gap_limit` は
  外部入力 0。固有値添字は Fin (n+1)、逆ギャップ/n² の極限は 4/π²。
* 43 / 同 prop:segment: `cosineDensity` と `heatTV_endpointMax` は
  核仕様・NeumannUnique を残す。標準核と `neumannUnique` で両方消去可能。
  `segment_density` と `segment_endpoint` で消去。正時刻のみ。指数は -j²π²t/4。
* 45f / lattice lem:transfer: `transfer` の外部入力は InfiniteDelmotte 1件。
  `uniformFiniteGaussianAndPHI` では 0。product_estimates の X8 適用先は
  LiftVertex = Table × ℤ。数え上げ測度、同時積、最大距離を使う。
  Gaussian 定数は k 固定で n,m,z,w に一様、PHI は円柱比を先に固定。
  r>m で零も gaussian_bounds の結論に含む。有限版 Delmotte の仮定なし。
* 50,51 / applications th:profile: heat_profile / max_hit_error は
  有限評価・核同定・核仕様を残す。Handoff、Unique、unitHeatKernel_spec で
  `profile` と `crossing` が消去。全始点・t≥0、床(n²t) と熱時刻 t/d、固定 0<α<1。
  `profile_sup` は全始点・全非負時刻について同時に上限を取る。
* 52 / applications th:discrete: discrete_of_sameGraph は3入力。
  `discrete` は指定された3証明で全消去。内側 n→∞、外側 k→∞。
  正規化 kn²、床(ckn²)。対角極限・k に一様な近似を主張しない。

## 38 の独立台帳（標準 import に追加しない）

windowBKL: DimensionFreeIsotropicPI 1件。
windowBKL_family / windowBKL_start: 核仕様と同入力。
dimensionFreeIsotropicPI: BKL.Localization.exists_isotropicBound から証明済み。
windowBKL_unconditional / windowBKL_start_unconditional: 外部入力 0。
別プロセスで WindowBKL を import して公開型と公理を検査する。

36・37 の条件付きモジュールは38も KLS/BKL も import しない。
52 および本集約の無条件版は Concavity.KLS 内の BKL 証明に依存する。
したがって「38 非依存」は成立するが「無条件版の BKL 非依存」は不成立。
これは未証明公理ではなく、計画に記載された依存方針との差異である。

## 監査の入口

このモジュール末尾で検査するのは、この時点で可視な宣言である。
ルートの BirkhoffMix.lean は本集約・Delmotte.WideExample・
Concavity.ImprovedPosterior を公開する。Audit.lean でルート経由の検査、
scripts/verify.py でさらに 38 を含む全モジュールの検査を行う。
KlsLean の固定版と移植パッチの検査は KlsLean/lakefile.lean が担う。
-/

/-! Machine-check every visible declaration owned by an imported BirkhoffMix
module, including generated declarations. `collectAxioms` includes transitive
private proof dependencies via Lean's exported axiom table. This is not a
semantic proof that every proposition agrees with the paper.

For the full type/axiom inventory, use:
  lake env lean -DbirkhoffAudit.printTypes=true -Dpp.universes=true Audit.lean
-/
meta section

register_option birkhoffAudit.printTypes : Bool := {
  defValue := false
  descr := "Print every audited declaration's type and transitive axioms"
}

open Lean Elab Command in
elab "#audit_birkhoff_public" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  let verbose := (← getOptions).getBool `birkhoffAudit.printTypes false
  if verbose then
    for mod in env.header.moduleNames do
      if (`BirkhoffMix).isPrefixOf mod then
        logInfo s!"AUDIT_IMPORT {mod}"
  for (name, info) in env.constants.toList do
    let owner := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.header.mainModule
    if !(`BirkhoffMix).isPrefixOf owner then continue
    count := count + 1
    modules := modules.insert owner
    let axioms ← collectAxioms name
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    if verbose then
      -- Keep a fingerprint of the elaborated type alongside its human-readable rendering.
      logInfo s!"AUDIT_DECL {name} {owner} {hash info.type}"
      logInfo m!"AUDIT_TYPE {name} : {info.type}"
      logInfo m!"AUDIT_AXIOMS {name} : {axioms}"
  logInfo m!"AUDIT_OK: {count} declarations; {modules.toList.length} owning modules; only propext/Classical.choice/Quot.sound"

#print axioms BirkhoffMix.Canonical.realization
#print axioms BirkhoffMix.Audit.vanish
#print axioms BirkhoffMix.Audit.early_time
#print axioms BirkhoffMix.Audit.gap
#print axioms BirkhoffMix.Audit.continuous
#print axioms BirkhoffMix.Audit.continuous_step
#print axioms BirkhoffMix.Audit.continuous_ratio
#print axioms BirkhoffMix.Audit.standard_window
#print axioms BirkhoffMix.Audit.standard_window_start
#print axioms BirkhoffMix.Audit.segment_density
#print axioms BirkhoffMix.Iterated.first_passage
#print axioms BirkhoffMix.Iterated.diagonal_diverges
#print axioms BirkhoffMix.Audit.profile
#print axioms BirkhoffMix.Audit.profile_sup
#print axioms BirkhoffMix.Audit.crossing
#print axioms BirkhoffMix.Audit.segment_endpoint
#check BirkhoffMix.mixing_cutoff BirkhoffMix.isotropicCheegerBound
#check BirkhoffMix.SegmentFinite.spectrum_K
#check BirkhoffMix.SegmentFinite.inverse_gap_limit
#check BirkhoffMix.SegmentHeat.cosineDensity
#check BirkhoffMix.SegmentHeat.cosineDensity
  (BirkhoffMix.unitHeatKernel_spec 2 (by decide))
  (BirkhoffMix.neumannUnique (by decide) (by norm_num))
#check BirkhoffMix.Profile.heat_profile
#check BirkhoffMix.Crossing.max_hit_error
#check BirkhoffMix.UniformFiniteGaussianAndPHI.gaussian_bounds
#check BirkhoffMix.UniformFiniteGaussianAndPHI.lattice_phi

#audit_birkhoff_public

end
