module
public import BirkhoffMix.Delmotte
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
namespace BirkhoffMix

variable {V : Type*} (G : DelmotteGraph V)

/-- Spatial and temporal proportions from §1.3, before restriction to the
half-radius discrete comparison used in Chapter 22. -/
def CylinderRatios.SourceValid (a : CylinderRatios) : Prop :=
  0 < a.θ ∧ a.θ < 1 ∧ 0 < a.t₁ ∧ a.t₁ < a.t₂ ∧ a.t₂ < a.t₃ ∧ a.t₃ < a.t₄

theorem CylinderRatios.Valid.sourceValid {a : CylinderRatios} (ha : a.Valid) :
    a.SourceValid :=
  ⟨ha.1, ha.2.1.trans_lt (by norm_num), ha.2.2⟩

/- Small-scale audit for §1.3. Number an 11-cycle from 0 and attach a ray at
0, giving all edges and loops weight one. At radius 9/2 about 0 the vertices
4 and 7 are inside the 0.9 comparison ball. Their length-three geodesic runs
through 5 and 6 outside the solution ball. With zero exterior values and
initial data δ₄ at time zero, the value at 7 after three steps is zero.
The lemma checks the time bands and the obstruction given these data.
WideExample.lean constructs the graph, verifies its geometry and uses the
Dirichlet kernel to realize this recurrence. Its numbering is reversed,
so 0, 4 and 7 here correspond to 10, 6 and 3 there. -/
def CylinderRatios.wide : CylinderRatios := ⟨9/10, 1/100, 2/100, 15/100, 17/100⟩

theorem CylinderRatios.wide_validity :
    CylinderRatios.wide.SourceValid ∧ ¬ CylinderRatios.wide.Valid := by
  norm_num [CylinderRatios.wide, CylinderRatios.SourceValid, CylinderRatios.Valid]

theorem wide_obstruction (x y z : V) (u : ℤ → V → ℝ)
    (hy : G.distance x y = 4) (hz : G.distance x z = 4) (hd : G.distance y z = 3)
    (hu : G.LocalSolution x (9/2) (-1/4) (1277/400) u)
    (hi : u 0 y = 1) (hf : u 3 z = 0) (C : ℝ) : ¬ PHI G CylinderRatios.wide C := by
  intro h
  have ht : -1/4 + CylinderRatios.wide.t₄ * (9/2 : ℝ) ^ 2 = 1277/400 := by
    norm_num [CylinderRatios.wide]
  rw [← ht] at hu
  have hcomp := h x (9/2) (-1/4) u (by norm_num) hu 0 3 y z
  norm_num [CylinderRatios.wide, hy, hz, hd, hi, hf] at hcomp

/-- Unit jump rate, with one-sided derivatives at the time endpoints.
The values on the extra spatial layer need only be nonnegative. -/
def DelmotteGraph.ContinuousLocalSolution (x : V) (r s e : ℝ) (u : ℝ → V → ℝ) : Prop :=
  (∀ t ∈ Set.Icc s e, ∀ y ∈ G.ball x (r + 1), 0 ≤ u t y) ∧
  ∀ t ∈ Set.Icc s e, ∀ y ∈ G.ball x r,
    HasDerivWithinAt (fun b ↦ u b y)
      ((∑ z ∈ G.neighbors y, G.weight y z * (u t z - u t y)) / G.mass y)
      (Set.Icc s e) t

def ContinuousPHI (a : CylinderRatios) (C : ℝ) : Prop :=
  ∀ (x : V) (r s : ℝ) (u : ℝ → V → ℝ), 0 < r →
    G.ContinuousLocalSolution x r s (s + a.t₄ * r ^ 2) u →
    ∀ t ∈ Set.Icc (s + a.t₁ * r ^ 2) (s + a.t₂ * r ^ 2),
    ∀ b ∈ Set.Icc (s + a.t₃ * r ^ 2) (s + a.t₄ * r ^ 2),
    ∀ y ∈ G.ball x (a.θ * r), ∀ z ∈ G.ball x (a.θ * r), u t y ≤ C * u b z

/-- Continuous transition probabilities, with density taken relative to mass. -/
def ContinuousNearLower (K : ℝ → V → V → ℝ) (c : ℝ) : Prop :=
  ∀ (t : ℝ) (x y : V), 0 < t → (G.distance x y : ℝ) ^ 2 ≤ t →
    c * G.mass y / G.volume x (Real.sqrt t) ≤ K t x y

/-- The distance restriction is needed for comparison with discrete time. -/
def ContinuousGaussianUpper (K : ℝ → V → V → ℝ) (C c : ℝ) : Prop :=
  ∀ (t : ℝ) (x y : V), 0 < t → (G.distance x y : ℝ) ≤ t →
    K t x y ≤ C * G.mass y / G.volume x (Real.sqrt t) *
      Real.exp (-c * ((G.distance x y : ℝ) ^ 2 / t))

def DiscreteNearLower (c : ℝ) : Prop :=
  ∀ (m : ℕ) (x y : V), 0 < m → G.distance x y ^ 2 ≤ m →
    c * G.mass y / G.volume x (Real.sqrt m) ≤ G.power m x y

def GaussianLower (c C : ℝ) : Prop :=
  ∀ (m : ℕ) (x y : V), 0 < m → G.distance x y ≤ m →
    c * G.mass y / G.volume x (Real.sqrt m) *
      Real.exp (-C * ((G.distance x y : ℝ) ^ 2 / m)) ≤ G.power m x y

def GaussianUpper (C c : ℝ) : Prop :=
  ∀ (m : ℕ) (x y : V), 0 < m → G.distance x y ≤ m →
    G.power m x y ≤ C * G.mass y / G.volume x (Real.sqrt m) *
      Real.exp (-c * ((G.distance x y : ℝ) ^ 2 / m))

theorem gaussian_iff_bounds (cl Cl Cr cr : ℝ) :
    Gaussian G cl Cl Cr cr ↔ GaussianLower G cl Cl ∧ GaussianUpper G Cr cr := by
  constructor
  · intro h
    exact ⟨fun m x y hm hd ↦ (h m x y hm hd).1, fun m x y hm hd ↦ (h m x y hm hd).2⟩
  · rintro ⟨hl, hu⟩ m x y hm hd
    exact ⟨hl m x y hm hd, hu m x y hm hd⟩

/-- The comparison used by the oscillation argument in Chapter 22. -/
def LatticePHI (C : ℝ) : Prop := PHI G CylinderRatios.lattice C

universe u

theorem InfiniteDelmotte.lattice_family (h : InfiniteDelmotte.{u})
    {ι : Type*} {W : ι → Type u} {F : ∀ i, DelmotteGraph (W i)} {D P α : ℝ}
    (hD : 0 < D) (hP : 0 < P) (hα : 0 < α) (hf : ∀ i, InfiniteGraphHyp (F i) D P α) :
    ∃ cl Cl Cr cr C : ℝ, 0 < cl ∧ 0 < Cl ∧ 0 < Cr ∧ 0 < cr ∧ 0 < C ∧
      ∀ i, Gaussian (F i) cl Cl Cr cr ∧ LatticePHI (F i) C :=
  h.for_family hD hP hα hf CylinderRatios.lattice_valid

end BirkhoffMix
