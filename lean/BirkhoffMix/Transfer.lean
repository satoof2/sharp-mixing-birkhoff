module
public import BirkhoffMix.ProductPI
public import BirkhoffMix.GaussianDown
public import BirkhoffMix.HarnackDown

@[expose] public section
namespace BirkhoffMix
open scoped Classical

/-- Finite estimates uniform in the margin. The Gaussian constants depend on
k alone. The Harnack constant may also depend on the cylinder proportions. -/
structure UniformFiniteGaussianAndPHI (k : ℕ) : Prop where
  gaussian : FiniteGaussian k
  phi : FinitePHI k

/-- Specialize X8 to the infinite product family, using the same geometric
constants at every positive margin. -/
theorem product_estimates (h : InfiniteDelmotte.{0}) (k : ℕ) (hk : 2 ≤ k) :
    ProductGaussian k ∧ ProductPHI k := by
  obtain ⟨D,P,α,hD,hP,hα,hG⟩ := productPI hk
  obtain ⟨⟨cl,Cl,Cr,cr,hl,hL,hR,hr,hgauss⟩,hphi⟩ := h D P α hD hP hα
  refine ⟨⟨hk,cl,Cl,Cr,cr,hl,hL,hR,hr,fun n hn =>
    hgauss (LiftVertex k n) (liftFamily hk n) (hG n hn)⟩,hk,?_⟩
  intro a ha
  obtain ⟨C,hC,hcomp⟩ := hphi a ha
  exact ⟨C,hC,fun n hn => hcomp (LiftVertex k n) (liftFamily hk n) (hG n hn)⟩

/-- Lemma 22.1. Marginalize the Gaussian bounds and lift local solutions
at constant height profile to transfer PHI. -/
theorem transfer (h : InfiniteDelmotte.{0}) :
    ∀ k : ℕ, 2 ≤ k → UniformFiniteGaussianAndPHI k := by
  intro k hk
  obtain ⟨hg,hp⟩ := product_estimates h k hk
  exact ⟨gaussian_down hg, harnack_down hp⟩

namespace UniformFiniteGaussianAndPHI
variable {k : ℕ}

/-- The comparison used for oscillation decay on the finite tables. -/
theorem lattice_phi (h : UniformFiniteGaussianAndPHI k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → TablePHI k n CylinderRatios.lattice C :=
  h.phi _ CylinderRatios.lattice_valid

/-- The finite bounds in terms of the counting volume from GraphPI. -/
theorem gaussian_bounds (h : UniformFiniteGaussianAndPHI k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m →
      ∀ z w : Table k n,
        let r := (graph k n).dist z w
        let V := graphVolume z (Real.sqrt m)
        let q := (r : ℝ)^2 / m
        (r ≤ m → c / V * Real.exp (-C * q) ≤ (K k n ^ m) z w ∧
          (K k n ^ m) z w ≤ C / V * Real.exp (-c * q)) ∧
        (m < r → (K k n ^ m) z w = 0) :=
  h.gaussian

end UniformFiniteGaussianAndPHI
end BirkhoffMix
