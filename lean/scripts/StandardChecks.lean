module
import BirkhoffMix

/-!
Compile as a downstream client. Unfold the normalizations at the use site so
that changing a scale, the limiting constant, or the order of limits breaks
this test even when the abbreviated proposition retains the same name.
-/
open BirkhoffMix Filter Asymptotics
open scoped Classical Topology NNReal ENNReal

-- Continuous cutoff at c/k and comparison of arbitrary fixed levels.
example (σ : MixStart) (c : ℝ) (hc : 0 < c) (hne : c ≠ 1/2) :
    Tendsto (fun k => Fσ unitHeatKernel σ k (c / (k : ℝ))) atTop
      (𝓝 (if c < 1/2 then 1 else 0)) :=
  Audit.continuous_step σ c hc hne

example (σ : MixStart) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (k : ℝ) * hit (Fσ unitHeatKernel σ k) α) atTop (𝓝 (1/2)) :=
  (Audit.continuous σ).2 α ha

example (σ τ : MixStart) {α β : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hb : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k => hit (Fσ unitHeatKernel σ k) α / hit (Fσ unitHeatKernel τ k) β)
      atTop (𝓝 1) :=
  Audit.continuous_ratio σ τ ha hb

-- At c = 1/2 the entry estimate is about a coordinate event.
example {η : ℝ} (he : 0 < η) :
    Tendsto (fun k : ℕ => ⨆ x ∈ relativeBody k 1,
      affineHeatLaw (unitHeatKernel k) 1 (1/(2*k)) x {z | ∃ p, η < z p}) atTop (𝓝 0) :=
  Audit.vanish he

example {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      1 / (2 * k) - C / (k : ℝ)^2 ≤ hit (identityTV (unitHeatKernel k)) α :=
  Audit.early_time ha

example {δ : ℝ} (hd : 0 < δ) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Vanish.Start k, Canonical.noise k
      {w | Contact.belowBoth δ (Canonical.position k s w)}ᶜ ≤ ε :=
  Canonical.failure_bound (Canonical.comparison hd) he

example : ∃ B : ℕ → ℝ, (∀ k ≥ 2, GapPI (relativeUniform k k) (B k) ∧
      GapPI (relativeUniform k 1) (B k / (k : ℝ)^2)) ∧
      B =O[atTop] (fun k : ℕ => Real.log k) ∧
      (fun k : ℕ => B k / (k : ℝ)^2) =O[atTop]
        (fun k : ℕ => Real.log k / (k : ℝ)^2) :=
  Audit.gap

#check Canonical.realization
#check Canonical.row_rate
#check Canonical.average_rate
#check Canonical.small_cells

-- Window width, with the level fixed before the implicit constant.
example (σ : MixStart) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1/2)) :
    (fun k => hit (Fσ unitHeatKernel σ k) a - hit (Fσ unitHeatKernel σ k) (1-a))
      =O[atTop] (fun k : ℕ => Real.sqrt (Real.log k) / ((k : ℝ) * Real.sqrt k)) :=
  Audit.standard_window_start σ a ha

example (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) (1/2)) :
    maxWindow unitHeatKernel a =O[atTop] windowScale :=
  Audit.standard_window a ha

-- The diagonal obstruction and the segment are distinct from the iterated limit.
example (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k => discTV (vertex k k) ⌊(1-δ) * (k : ℝ)^3 * Real.log k⌋₊)
      atTop (𝓝 1) ∧ DiagonalDiverges :=
  obstruction δ hδ

example (n : ℕ) : spectrum ℝ (K 2 n) =
    Set.range (fun j : Fin (n+1) => Real.cos (j.val * Real.pi / (2 * ((n : ℝ) + 1))) ^ 2) :=
  SegmentFinite.spectrum_K n

example : Tendsto (fun n : ℕ => (SegmentFinite.gap n)⁻¹ / (n : ℝ)^2)
    atTop (𝓝 (4 / Real.pi^2)) :=
  SegmentFinite.inverse_gap_limit

example (t u w : ℝ) :
    SegmentHeat.density t u w = 1 + 2 * ∑' j : ℕ,
      Real.exp (-(Real.pi^2 * t / 4) * ((j : ℝ) + 1)^2) *
        Real.cos (((j : ℝ) + 1) * Real.pi * u) * Real.cos (((j : ℝ) + 1) * Real.pi * w) := rfl

example {t : ℝ≥0} (ht : 0 < t) {x : V 2} (hx : x ∈ relativeBody 2 1) :
    unitHeatKernel 2 t x = (relativeUniform 2 1).withDensity
      (fun y => ENNReal.ofReal (SegmentHeat.density t (SegmentHeat.coord x) (SegmentHeat.coord y))) :=
  Audit.segment_density ht hx

example {t : ℝ≥0} (ht : 0 < t) {x : V 2} (hx : x ∈ relativeBody 2 1) :
    heatTV (unitHeatKernel 2) 1 t x ≤ heatTV (unitHeatKernel 2) 1 t (SegmentHeat.point 0) ∧
    heatTV (unitHeatKernel 2) 1 t (SegmentHeat.point 0) =
      heatTV (unitHeatKernel 2) 1 t (SegmentHeat.point 1) :=
  Audit.segment_endpoint ht hx

-- Fixed k first. The kernel, finite estimates and identification are all supplied.
example (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Table k n, ∀ t : ℝ, 0 ≤ t →
      |discTV x ⌊(n : ℝ)^2 * t⌋₊ - heatTV (unitHeatKernel k) 1
        (t / d k : ℝ).toNNReal (Unique.centered (embed x))| ≤ ε :=
  Audit.profile k hk hε

example (k : ℕ) (hk : 2 ≤ k) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Finset.univ.sup' Finset.univ_nonempty fun x : Table k n =>
      |((sInf {m : ℕ | discTV x m ≤ α} : ℕ) : ℝ) / (n : ℝ)^2 -
        (d k : ℝ) * hit (fun t => heatTV (unitHeatKernel k) 1 t.toNNReal
          (Unique.centered (embed x))) α|) atTop (𝓝 0) :=
  Audit.crossing k hk ha

example (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => ⨆ x : Table k n, ⨆ t : Set.Ici (0 : ℝ),
      |discTV x ⌊(n : ℝ)^2 * t.val⌋₊ - heatTV (unitHeatKernel k) 1
        (t.val / d k : ℝ).toNNReal (Unique.centered (embed x))|) atTop (𝓝 0) :=
  Audit.profile_sup k hk

example {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) {α : ℝ} (ha : 0 < α) (σ : MixStart) :
    IsLeast {m : ℕ | Iterated.distance σ k n m ≤ α} (Iterated.steps σ k n α) :=
  Iterated.first_passage hk hn ha σ

example (σ : MixStart) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (Iterated.steps σ k k α : ℝ) / (k : ℝ)^3) atTop atTop :=
  Iterated.diagonal_diverges σ ha

-- First n → ∞, then k → ∞. No assertion about c = 1/2.
example (σ : MixStart) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ b : ℕ → ℝ, (∀ k : ℕ, 2 ≤ k → Tendsto
      (fun n : ℕ => (Iterated.steps σ k n α : ℝ) / ((k : ℝ) * (n : ℝ)^2)) atTop (𝓝 (b k))) ∧
    Tendsto b atTop (𝓝 (1/2)) :=
  (Audit.discrete σ).1 α ha

example (σ : MixStart) (c : ℝ) (hc : 0 < c) (hne : c ≠ 1/2) :
    ∃ b : ℕ → ℝ, (∀ k : ℕ, 2 ≤ k → Tendsto
      (fun n : ℕ => Iterated.distance σ k n ⌊c*k*(n : ℝ)^2⌋₊) atTop (𝓝 (b k))) ∧
    Tendsto b atTop (𝓝 (if c < 1/2 then 1 else 0)) :=
  (Audit.discrete σ).2 c hc hne
