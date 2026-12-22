module
public import BirkhoffMix.Delmotte.OffDiagonal
public import BirkhoffMix.Delmotte.BallSobolev
public import BirkhoffMix.Delmotte.ContinuousProportions
public import BirkhoffMix.Delmotte.MeanPowers
public import BirkhoffMix.Delmotte.DiscreteUpper
public import BirkhoffMix.Delmotte.Chaining
public import BirkhoffMix.Delmotte.NearLower
public import BirkhoffMix.Delmotte.LocalChain
public import BirkhoffMix.Delmotte.PathSupport

public section
namespace BirkhoffMix
universe u

/-- Conditional composition of the continuous and discrete Harnack steps. -/
theorem infiniteDelmotte_of_estimates
    (continuous : ∀ D P α : ℝ, 0 < D → 0 < P → 0 < α →
      ∀ a : CylinderRatios, a.Valid → ∃ H : ℝ, 0 < H ∧
        ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α → ContinuousPHI G a H)
    (localPHI : ∀ D P α cl Cl Cr cr : ℝ, 0 < D → 0 < P → 0 < α →
      0 < cl → 0 < Cl → 0 < Cr → 0 < cr →
      ∀ a : CylinderRatios, a.Valid → ∃ H : ℝ, 0 < H ∧
        ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α →
          Gaussian G cl Cl Cr cr → PHI G a H) :
    InfiniteDelmotte.{u} := by
  intro D P α hD hP hα
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  obtain ⟨H, hH, kernel⟩ := continuous D P α hD hP hα _ CylinderRatios.kernel_valid
  obtain ⟨I, hI, retention⟩ := continuous D P α hD hP hα _ CylinderRatios.lower_valid.1
  obtain ⟨J, hJ, comparison⟩ := continuous D P α hD hP hα _ CylinderRatios.lower_valid.2
  let C := H^2 * Real.exp ((4*n + 64*(n : ℝ)^2 + 1)/2)
  let c := min (Real.exp (-1)) (I * J * D^2)⁻¹
  have hC : 0 < C := by unfold C; positivity
  have hc : 0 < c := by unfold c; positivity
  have hb : (0 : ℝ) < 1/256 := by norm_num
  have upper (V : Type u) (G : DelmotteGraph V) (h : InfiniteGraphHyp G D P α) :
      ContinuousGaussianUpper G G.poisson C (1/256) :=
    h.continuous_upper (kernel V G h) hH hD.le hn.le
  obtain ⟨Cr, hCr, _, discrete⟩ := uniform_discrete_upper hα hC hb upper
  obtain ⟨k, hk, lower⟩ := discreteNearLower_of_continuous.{u} D P α c C _ hD hP hα hc hC hb
  obtain ⟨cl, Cl, hcl, hCl, chain⟩ :=
    gaussianLower_of_discreteNearLower.{u} D P α k hD hα hk
  have bounds (V : Type u) (G : DelmotteGraph V) (h : InfiniteGraphHyp G D P α) :
      Gaussian G cl Cl Cr (1/256) := by
    have hn' := h.continuous_near_lower (retention V G h) (comparison V G h) hI hJ hD
    exact (gaussian_iff_bounds G _ _ _ _).mpr
      ⟨chain V G h (lower V G h hn' (upper V G h)), discrete V G h⟩
  refine ⟨⟨cl, Cl, Cr, _, hcl, hCl, hCr, hb, bounds⟩, ?_⟩
  intro a ha
  obtain ⟨A, hA, phi⟩ := localPHI D P α cl Cl Cr _ hD hP hα hcl hCl hCr hb a ha
  exact ⟨A, hA, fun V G h ↦ phi V G h (bounds V G h)⟩

/-- The discrete comparison follows from Gaussian bounds for every valid ratio. -/
theorem infiniteDelmotte_of_continuousPHI
    (continuous : ∀ D P α : ℝ, 0 < D → 0 < P → 0 < α →
      ∀ a : CylinderRatios, a.Valid → ∃ H : ℝ, 0 < H ∧
        ∀ (V : Type u) (G : DelmotteGraph V), InfiniteGraphHyp G D P α → ContinuousPHI G a H) :
    InfiniteDelmotte.{u} :=
  infiniteDelmotte_of_estimates continuous localPHI_of_gaussian

/-- Uniform Gaussian bounds and discrete parabolic Harnack on the infinite
graphs of X8. All analytic estimates are discharged before specialization. -/
theorem infiniteDelmotte : InfiniteDelmotte.{u} :=
  infiniteDelmotte_of_continuousPHI uniform_continuousPHI

/-- At arbitrary spatial proportions the discrete estimate uses a walk
that stays in the solution ball. The original PHI follows at half radius. -/
theorem uniform_pathPHI (D P α : ℝ) (hD : 0 < D) (hP : 0 < P) (hα : 0 < α)
    (a : CylinderRatios) (ha : a.SourceValid) :
    ∃ H : ℝ, 0 < H ∧ ∀ (V : Type u) (G : DelmotteGraph V),
      InfiniteGraphHyp G D P α → PathPHI G a H := by
  obtain ⟨⟨cl, Cl, Cr, cr, hcl, hCl, hCr, hcr, hg⟩, _⟩ :=
    infiniteDelmotte.{u} D P α hD hP hα
  obtain ⟨H, hH, hphi⟩ := pathPHI_of_gaussian.{u} D P α cl Cl Cr cr
    hD hP hα hcl hCl hCr hcr a ha
  exact ⟨H, hH, fun V G h ↦ hphi V G h (hg V G h)⟩

end BirkhoffMix
