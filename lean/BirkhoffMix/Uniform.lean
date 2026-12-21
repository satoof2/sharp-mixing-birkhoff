module
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Instances.Real.Lemmas

public section
namespace BirkhoffMix

open Filter MeasureTheory Set
open scoped ENNReal

variable {Start Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- The failure mass tends to zero uniformly over the starting points.
For measurable events under probability laws this is the (1 - ε) lower bound on success.
The outer-measure formulation also permits passing from measurable witnesses to larger events. -/
def HighProb (P : (k : ℕ) → Start k → Measure (Ω k))
    (E : (k : ℕ) → Start k → Set (Ω k)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop, ∀ x, P k x (E k x)ᶜ ≤ ε

/-- Uniform stochastic big-O at scale `a`. For each failure tolerance the same constant
works in every sufficiently large dimension and for every starting point. -/
def UniformOp (P : (k : ℕ) → Start k → Measure (Ω k))
    (Z : (k : ℕ) → Start k → Ω k → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ k in atTop, ∀ x, P k x {ω | C * a k < |Z k x ω|} ≤ ε

variable {P : (k : ℕ) → Start k → Measure (Ω k)}
variable {E F : (k : ℕ) → Start k → Set (Ω k)}

theorem highProb_iff_measure_ge [∀ k x, IsProbabilityMeasure (P k x)]
    (hE : ∀ k x, MeasurableSet (E k x)) :
    HighProb P E ↔ ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ k in atTop, ∀ x, 1 - ε ≤ P k x (E k x) := by
  have hbound (k : ℕ) (x : Start k) (ε : ℝ≥0∞) :
      P k x (E k x)ᶜ ≤ ε ↔ 1 - ε ≤ P k x (E k x) := by
    rw [prob_compl_eq_one_sub (hE k x), tsub_le_iff_tsub_le]
  simp only [HighProb, hbound]

theorem highProb_mono (hE : HighProb P E)
    (hEF : ∀ k x, E k x ⊆ F k x) : HighProb P F := by
  intro ε hε
  filter_upwards [hE ε hε] with k hk
  exact fun x => (measure_mono (compl_subset_compl.mpr (hEF k x))).trans (hk x)

theorem highProb_inter (hE : HighProb P E) (hF : HighProb P F) :
    HighProb P (fun k x => E k x ∩ F k x) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hE (ε / 2) hhalf, hF (ε / 2) hhalf] with k hkE hkF
  intro x
  rw [compl_inter]
  exact (measure_union_le _ _).trans ((add_le_add (hkE x) (hkF x)).trans_eq
    (ENNReal.add_halves ε))

/-- Finitely many fixed requirements can be imposed simultaneously, including the empty family. -/
theorem highProb_finset {ι : Type*} (s : Finset ι)
    (G : ι → (k : ℕ) → Start k → Set (Ω k))
    (hG : ∀ i ∈ s, HighProb P (G i)) :
    HighProb P (fun k x => {ω | ∀ i ∈ s, ω ∈ G i k x}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Filter.Eventually.of_forall fun k x => by simp [hε.le]
  | @insert i s his ih =>
    have hi := hG i (Finset.mem_insert_self i s)
    have hs := ih fun j hj => hG j (Finset.mem_insert_of_mem hj)
    have h := highProb_inter hi hs
    change HighProb P (fun k x => {ω | ω ∈ G i k x ∧ ∀ j ∈ s, ω ∈ G j k x}) at h
    simpa only [Finset.forall_mem_insert] using h

theorem uniformOp_add {Z W : (k : ℕ) → Start k → Ω k → ℝ} {a : ℕ → ℝ}
    (hZ : UniformOp P Z a) (hW : UniformOp P W a) :
    UniformOp P (fun k x ω => Z k x ω + W k x ω) a := by
  intro ε hε
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨C, hC, hZ⟩ := hZ (ε / 2) hhalf
  obtain ⟨D, hD, hW⟩ := hW (ε / 2) hhalf
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hZ, hW] with k hkZ hkW
  intro x
  have hsub :
      {ω | (C + D) * a k < |Z k x ω + W k x ω|} ⊆
        {ω | C * a k < |Z k x ω|} ∪ {ω | D * a k < |W k x ω|} := by
    intro ω hω
    by_contra h
    rw [mem_union, not_or] at h
    exact (not_lt_of_ge ((abs_add_le _ _).trans
      ((add_le_add (le_of_not_gt h.1) (le_of_not_gt h.2)).trans_eq
        (add_mul C D (a k)).symm))) hω
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hkZ x) (hkW x)).trans_eq (ENNReal.add_halves ε)))

/-- Along a given sequence of dimensions and starts, select paths in the prescribed
positive-mass events. At stage `n` they satisfy all requirements numbered below `n`. -/
theorem diagonal_good
    (G : ℕ → (k : ℕ) → Start k → Set (Ω k)) (hG : ∀ i, HighProb P (G i))
    {d : ℕ → ℕ} (hd : StrictMono d) (x : ∀ j, Start (d j))
    (A : ∀ j, Set (Ω (d j))) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδfin : δ ≠ ∞)
    (hA : ∀ j, δ ≤ P (d j) (x j) (A j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ω : ∀ n, Ω (d (φ n)),
        ∀ n, ω n ∈ A (φ n) ∧ ∀ i < n, ω n ∈ G i (d (φ n)) (x (φ n)) := by
  classical
  have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hprefix (n : ℕ) : ∀ᶠ j in atTop,
      P (d j) (x j) {ω | ∀ i < n, ω ∈ G i (d j) (x j)}ᶜ ≤ δ / 2 := by
    have hn := highProb_finset (P := P) (Finset.range n) G (fun i _ => hG i) (δ / 2) hhalf
    filter_upwards [hd.tendsto_atTop.eventually hn] with j hj
    simpa only [Finset.mem_range] using hj (x j)
  choose cutoff hcutoff using fun n => eventually_atTop.mp (hprefix n)
  let φ : ℕ → ℕ := Nat.rec (cutoff 0) (fun n prev => max (prev + 1) (cutoff (n + 1)))
  have hφ : StrictMono φ :=
    strictMono_nat_of_lt_succ fun n => (Nat.lt_succ_self (φ n)).trans_le (le_max_left _ _)
  have hle (n : ℕ) : cutoff n ≤ φ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hgood (n : ℕ) : ∃ ω : Ω (d (φ n)),
      ω ∈ A (φ n) ∧ ∀ i < n, ω ∈ G i (d (φ n)) (x (φ n)) := by
    by_contra h
    have hsub : A (φ n) ⊆ {ω | ∀ i < n, ω ∈ G i (d (φ n)) (x (φ n))}ᶜ := by
      intro ω hω hprefix
      exact h ⟨ω, hω, hprefix⟩
    have hmass : δ ≤ δ / 2 :=
      (hA (φ n)).trans ((measure_mono hsub).trans (hcutoff n _ (hle n)))
    exact (not_le_of_gt (ENNReal.half_lt_self hδ.ne' hδfin)) hmass
  choose ω hω using hgood
  exact ⟨φ, hφ, ω, hω⟩

end BirkhoffMix
