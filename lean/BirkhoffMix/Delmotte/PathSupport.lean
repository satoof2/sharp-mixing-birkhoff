module
public import BirkhoffMix.Delmotte.InteriorPath
public import BirkhoffMix.Delmotte.KilledKernel

@[expose] public section
noncomputable section
namespace BirkhoffMix

open scoped Classical
variable {V : Type*} {G : DelmotteGraph V} {o x y : V} {r : ℝ}

/-- The Dirichlet kernel on a closed ball solves the local equation on the
whole ball, with zero data on the outer layer for positive times. -/
theorem DelmotteGraph.killed_local (G : DelmotteGraph V) (hl : ∀ z, 0 < G.weight z z)
    (o x : V) (r : ℝ) {s : ℝ} (hs : -1 < s) (e : ℝ) :
    G.LocalSolution o r s e (fun t z ↦ G.killed (G.ball o r) t.toNat z x) := by
  refine ⟨fun _ _ _ _ _ ↦ G.killed_nonneg _ _ _ _, ?_⟩
  intro t z ht _ hz
  have h0 : (-1:ℤ) < t := by exact_mod_cast hs.trans_le ht
  have he : (t+1).toNat = t.toNat + 1 := by omega
  simp only [he, DelmotteGraph.killed, ite_eq_left hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [DelmotteGraph.transition, ← mul_assoc, mul_div_cancel₀ _ (G.mass_pos (hl z)).ne']

/-- Nonzero killed-kernel mass yields a walk whose entire support is in
the ball. The initial point must also be in the ball by hypothesis. -/
theorem DelmotteGraph.interiorPath_of_killed (hx : x ∈ G.ball o r) {n : ℕ}
    (hne : G.killed (G.ball o r) n y x ≠ 0) : G.InteriorPath o r x y n := by
  induction n generalizing y with
  | zero =>
    by_cases h : y = x
    · subst y
      exact ⟨.nil, by simp, by simpa using hx⟩
    · simp [DelmotteGraph.killed, h] at hne
  | succ n ih =>
    by_contra hno
    apply hne
    rw [DelmotteGraph.killed]
    split
    · rename_i hy
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hh : G.killed (G.ball o r) n z x = 0 := by
        by_contra hn
        obtain ⟨p, hp, hm⟩ := ih hn
        apply hno
        by_cases h : y = z
        · subst y
          exact ⟨p, by omega, hm⟩
        · refine ⟨.cons (G.adj_iff.mpr ⟨h, G.mem_neighbors.mp hz⟩) p, ?_, ?_⟩
          · rw [SimpleGraph.Walk.length_cons]
            omega
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hy
            · exact hm w hw
      rw [hh, mul_zero]
    · rfl

/-- The path condition in the wide discrete comparison is exactly
positivity of the corresponding Dirichlet kernel, including holding steps. -/
theorem InfiniteGraphHyp.killed_pos_iff_path {D P α : ℝ} (h : InfiniteGraphHyp G D P α)
    (hα : 0 < α) (hx : x ∈ G.ball o r) (n : ℕ) :
    0 < G.killed (G.ball o r) n y x ↔ G.InteriorPath o r x y n := by
  refine ⟨fun hp ↦ DelmotteGraph.interiorPath_of_killed hx hp.ne', ?_⟩
  rintro ⟨p, hp, hm⟩
  have hh := h.local_walk hα
    (G.killed_local (fun z ↦ (h.loops z).1) o x r (by norm_num : (-1:ℝ) < 0) n)
    p hm (t := 0) (by simp) n (by exact_mod_cast hp) (by simp)
  simp at hh
  exact (pow_pos hα n).trans_le hh

end BirkhoffMix
