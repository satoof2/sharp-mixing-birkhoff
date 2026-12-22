module
public import BirkhoffMix.Main
import BirkhoffMix.Skorokhod
import all BirkhoffMix.HeatAPI
import all BirkhoffMix.Uniform

/-!
# Canonical reflected paths and the critical-time entry bound

The start parameter lives on the unit body. The path Y has margins k,
starts at k times that point, and is driven by independent coordinates of
variance rate two. All starts in a dimension use the same driver law.
-/
public section
noncomputable section
namespace BirkhoffMix
open Filter MeasureTheory Reflection
open scoped Topology NNReal ENNReal

namespace Canonical

/-- Neumann kernels for margins k. The indices below two are unused. -/
def kernel (k : ℕ) : HeatKernel k :=
  if hk : 2 ≤ k then
    (exists_neumannSpec (k := k) (by omega) (a := k) (by positivity)).choose
  else unitHeatKernel k

theorem kernel_spec (k : ℕ) (hk : 2 ≤ k) : NeumannSpec k k (kernel k) := by
  rw [kernel, dite_eq_left hk]
  exact (exists_neumannSpec (k := k) (by omega) (a := k) (by positivity)).choose_spec

def noise (k : ℕ) : Measure (Driver k) := (exists_rawBM_driver k).choose

theorem noise_probability (k : ℕ) : IsProbabilityMeasure (noise k) :=
  (exists_rawBM_driver k).choose_spec.1

theorem brownian (k : ℕ) : RawBM (noise k) (fun t w => w t) :=
  (exists_rawBM_driver k).choose_spec.2

def normal (k : ℕ) (s : Vanish.Start k) : NormalMap k k :=
  let hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) s.property.1
  Classical.choice (Skorokhod.reflectionNormalMap hk (by positivity))

@[expose] def initial (k : ℕ) (s : Vanish.Start k) : V k := (k : ℝ) • s.val

theorem initial_mem (k : ℕ) (s : Vanish.Start k) : initial k s ∈ relativeBody k k := by
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) s.property.1
  have ha : 0 < (k : ℝ) := by positivity
  have hb : heatScale k k ha ⁻¹' relativeBody k k = relativeBody k 1 := by
    simpa using (scale_body (k := k) (a := 1) ha)
  exact (show s.val ∈ heatScale k k ha ⁻¹' relativeBody k k by rw [hb]; exact s.property.2)

@[expose] def position (k : ℕ) (s : Vanish.Start k) (w : Driver k) : ℝ → E k :=
  (normal k s).Z (initial k s, w)

@[expose] def push (k : ℕ) (s : Vanish.Start k) (w : Driver k) : ℝ → E k :=
  (normal k s).L (initial k s, w)

/-- A simultaneous choice of the kernels, driver laws, paths and boundary pushes. -/
theorem realization (k : ℕ) (s : Vanish.Start k) :
    ReflectedRealization k (kernel k) (noise k) (translate k (initial k s))
      (position k s) (push k s) := by
  have := noise_probability k
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) s.property.1
  have hp := kernel_spec k s.property.1
  exact reflected_at s.property.1 (by positivity) hp (normal k s) (brownian k)
    (hp.stationaryNormalLaw hk (by positivity) (brownian k)) (initial_mem k s)

/-- Use a uniform probability estimate without unfolding the definition of HighProb. -/
theorem failure_bound {event : (k : ℕ) → Vanish.Start k → Set (Driver k)}
    (h : HighProb (fun k (_ : Vanish.Start k) => noise k) event)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ s, noise k (event k s)ᶜ ≤ ε :=
  h ε he

/-- Proposition 5.1, simultaneously over cells and intervals. -/
theorem row_rate {x lam η : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hl : 0 < lam) (he : 0 < η) :
    HighProb (fun k (_ : Vanish.Start k) => noise k) (fun k s => {w |
      RowRate.cellRate x lam η (fun t => position k s w t) (fun t => push k s w t)}) :=
  RowRate.rowRate (K := fun k _ => kernel k) (A := normal) (y := initial)
    realization ⟨hx, hx', hl, he⟩

/-- Proposition 5.2 on the same paths. -/
theorem average_rate {b m lam η : ℝ} (hb : 0 ≤ b) (hbm : b < m) (hl : 0 < lam) (he : 0 < η) :
    HighProb (fun k (_ : Vanish.Start k) => noise k) (fun k s => {w |
      Average.globalRate b m lam η (fun t => position k s w t) (fun t => push k s w t)}) :=
  Average.average (P := fun k _ => kernel k) (z := fun k s => translate k (initial k s))
    realization ⟨hb, hbm, hl, he⟩

/-- Proposition 5.3 up to and including the comparison time. -/
theorem comparison {δ : ℝ} (hd : 0 < δ) :
    HighProb (fun k (_ : Vanish.Start k) => noise k)
      (fun k s => {w | Contact.belowBoth δ (position k s w)}) :=
  Contact.comparison (P := fun k _ => kernel k) (A := normal) (y := initial) realization hd

/-- Proposition 6.1, for all entries throughout the whole late interval. -/
theorem small_cells :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      HighProb (fun k (_ : Vanish.Start k) => noise k) (fun k s => {w |
        ∀ v ∈ Small.late ε k, ∀ p : Cell k, position k s w v p ≤ C * Real.log k}) :=
  Small.small_cells (K := fun k _ => kernel k) (A := normal) (y := initial) realization

end Canonical

namespace Audit

/-- Proposition 3.4 controls individual entries at the critical time. -/
theorem vanish {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k : ℕ => ⨆ x ∈ relativeBody k 1,
      affineHeatLaw (unitHeatKernel k) 1 (1/(2*k)) x {z | ∃ p, η < z p}) atTop (𝓝 0) :=
  Vanish.vanish_unit (ν := fun k _ => Canonical.noise k) (N := Canonical.normal)
    Canonical.realization unitHeatKernel_spec Canonical.kernel_spec
    (fun _ hk => neumannUnique (by omega) one_pos) hη

/-- Lemma 10.1, including the one-sided error at every fixed level. -/
theorem early_time {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      1 / (2 * k) - C / (k : ℝ)^2 ≤ hit (identityTV (unitHeatKernel k)) α :=
  (early unitHeatKernel_spec (fun k hk => by
    have := Canonical.noise_probability k
    exact ⟨Canonical.noise k, Canonical.brownian k,
      (unitHeatKernel_spec k hk).stationaryNormalLaw (by omega) one_pos
        (Canonical.brownian k)⟩)).2 α ha

end Audit
end BirkhoffMix
