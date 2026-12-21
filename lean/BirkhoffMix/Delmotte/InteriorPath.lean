module
public import BirkhoffMix.Delmotte.Contracts
public import BirkhoffMix.Delmotte.Volume

@[expose] public section
noncomputable section
namespace BirkhoffMix

namespace DelmotteGraph
variable {V : Type*} (G : DelmotteGraph V)

/-- A comparison in n discrete steps needs a walk in the solution ball.
The orientation agrees with the backward heat recurrence. -/
def InteriorPath (o : V) (R : ℝ) (x y : V) (n : ℤ) : Prop :=
  ∃ p : G.graph.Walk y x, (p.length : ℤ) ≤ n ∧ ∀ z ∈ p.support, z ∈ G.ball o R

theorem interiorPath_of_half {o x y : V} {R : ℝ} {n : ℤ}
    (hx : x ∈ G.ball o (R/2)) (hy : y ∈ G.ball o (R/2))
    (hd : (G.distance x y : ℤ) ≤ n) : G.InteriorPath o R x y n := by
  obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist y x
  refine ⟨p, ?_, fun _ hz ↦ G.shortest_walk_mem_ball hy hx hp hz⟩
  rw [hp, SimpleGraph.dist_comm]
  exact hd

private lemma walk_to_center_mem_ball {o x w : V} {ρ : ℝ} {p : G.graph.Walk x o}
    (hl : (p.length : ℝ) ≤ ρ) (hw : w ∈ p.support) : w ∈ G.ball o ρ := by
  obtain ⟨q, q', rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hw
  have hd := SimpleGraph.dist_le q'.reverse
  simp only [SimpleGraph.Walk.length_reverse] at hd
  have hlen : G.distance o w ≤ (q.append q').length := by
    simp only [SimpleGraph.Walk.length_append]
    exact hd.trans (Nat.le_add_left _ _)
  have hdreal : (G.distance o w : ℝ) ≤ (q.append q').length := by exact_mod_cast hlen
  exact G.mem_ball.mpr (hdreal.trans hl)

/-- The relay follows shortest walks through the center, so its vertices stay
in the prescribed ball, including any padded final vertices. -/
theorem exists_center_relay {o x y : V} {r : ℝ} {k L : ℕ}
    (hx : x ∈ G.ball o r) (hy : y ∈ G.ball o r)
    (hcover : 2*r ≤ (k*L : ℕ)) :
    ∃ v : ℕ → V, v 0 = x ∧ v k = y ∧
      (∀ i, v i ∈ G.ball o r) ∧ ∀ i, G.distance (v i) (v (i+1)) ≤ L := by
  obtain ⟨p, hp⟩ := G.connected_graph.exists_walk_length_eq_dist x o
  obtain ⟨q, hq⟩ := G.connected_graph.exists_walk_length_eq_dist y o
  have hp' : (p.length : ℝ) ≤ r := by
    rw [hp, G.graph.dist_comm]
    exact G.mem_ball.mp hx
  have hq' : (q.length : ℝ) ≤ r := by
    rw [hq, G.graph.dist_comm]
    exact G.mem_ball.mp hy
  let w := p.append q.reverse
  have hlen : w.length ≤ k*L := by
    have : (w.length : ℝ) ≤ (k*L : ℕ) := by
      dsimp [w]
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, Nat.cast_add]
      linarith
    exact_mod_cast this
  have hmem : ∀ z ∈ w.support, z ∈ G.ball o r := by
    intro z hz
    rcases (SimpleGraph.Walk.mem_support_append_iff p q.reverse).mp hz with hz | hz
    · exact G.walk_to_center_mem_ball hp' hz
    · apply G.walk_to_center_mem_ball hq'
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz
  refine ⟨fun i ↦ w.getVert (i*L), by simp, w.getVert_of_length_le hlen,
    fun i ↦ hmem _ (w.getVert_mem_support _), ?_⟩
  intro i
  have hh := (SimpleGraph.dist_le ((w.drop (i*L)).take L)).trans
    (show ((w.drop (i*L)).take L).length ≤ L by simp)
  simpa [DelmotteGraph.distance, Nat.add_mul] using hh

end DelmotteGraph

/-- Discrete Harnack with a path inside the solution ball, for the full
range of spatial proportions. At half radius this is equivalent to PHI. -/
def PathPHI {V : Type*} (G : DelmotteGraph V) (a : CylinderRatios) (C : ℝ) : Prop :=
  ∀ (x : V) (r s : ℝ) (u : ℤ → V → ℝ), 0 < r →
    G.LocalSolution x r s (s + a.t₄ * r ^ 2) u →
    ∀ (tEarly tLate : ℤ) (xEarly xLate : V),
      s + a.t₁ * r ^ 2 ≤ (tEarly : ℝ) → (tEarly : ℝ) ≤ s + a.t₂ * r ^ 2 →
      s + a.t₃ * r ^ 2 ≤ (tLate : ℝ) → (tLate : ℝ) ≤ s + a.t₄ * r ^ 2 →
      xEarly ∈ G.ball x (a.θ * r) → xLate ∈ G.ball x (a.θ * r) →
      G.InteriorPath x r xEarly xLate (tLate - tEarly) →
      u tEarly xEarly ≤ C * u tLate xLate

theorem PathPHI.toPHI {V : Type*} {G : DelmotteGraph V} {a : CylinderRatios} {C : ℝ}
    (h : PathPHI G a C) (ha : a.Valid) : PHI G a C := by
  intro o r s u hr hu t b x y ht ht' hb hb' hx hy hgap
  have hh : a.θ*r ≤ r/2 := by nlinarith only [ha.2.1, hr]
  exact h o r s u hr hu t b x y ht ht' hb hb' hx hy
    (G.interiorPath_of_half (G.ball_mono hh hx) (G.ball_mono hh hy) hgap)

theorem PHI.toPathPHI {V : Type*} {G : DelmotteGraph V} {a : CylinderRatios} {C : ℝ}
    (h : PHI G a C) : PathPHI G a C := by
  rintro o r s u hr hu t b x y ht ht' hb hb' hx hy ⟨p, hp, _⟩
  apply h o r s u hr hu t b x y ht ht' hb hb' hx hy
  apply le_trans _ hp
  unfold DelmotteGraph.distance
  rw [SimpleGraph.dist_comm]
  exact_mod_cast SimpleGraph.dist_le p

theorem InfiniteGraphHyp.path_bounded_radius {V : Type*} {G : DelmotteGraph V}
    {D P α : ℝ} (h : InfiniteGraphHyp G D P α) (hα : 0 < α) {o x y : V}
    {r s e : ℝ} {u : ℤ → V → ℝ} (hu : G.LocalSolution o r s e u)
    {t b : ℤ} (ht : s ≤ (t:ℝ)) (hb : (b:ℝ) ≤ e)
    (hpath : G.InteriorPath o r x y (b-t)) {N : ℕ} (hN : b-t ≤ N) :
    u t x ≤ (α^N)⁻¹ * u b y := by
  obtain ⟨p, hp, hm⟩ := hpath
  have heq : t + ((b - t).toNat : ℤ) = b := by omega
  have hl := h.local_walk hα hu p hm ht (b-t).toNat (by omega) (by rw [heq]; exact hb)
  rw [heq] at hl
  have hn := hu.1 t x ht ((Int.cast_le.mpr (by omega : t ≤ b)).trans hb)
    (G.ball_mono (by linarith : r ≤ r+1) (hm x p.end_mem_support))
  rw [le_inv_mul_iff₀ (pow_pos hα N)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα.le (h.alpha_le_one x)
    (by omega : (b - t).toNat ≤ N)) hn).trans hl

end BirkhoffMix
