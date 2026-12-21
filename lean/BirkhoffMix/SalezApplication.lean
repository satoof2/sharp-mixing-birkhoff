module
public import BirkhoffMix.SalezChain
public import BirkhoffMix.SalezGradient
public import BirkhoffMix.Gap

@[expose] public section
namespace BirkhoffMix.Salez
open MeasureTheory Reflection

/-- The stationary reflection law supplies both Harnack and gradient
contraction for the same kernel. The Poincaré constant is left free so
that the pointwise estimate can be used before taking a supremum. -/
theorem pointWindowBound_of_stationaryNormalLaw {k : ℕ} {b C : ℝ} {P : HeatKernel k}
    {μ : Measure (Driver k)} [IsProbabilityMeasure μ]
    (hk : 0 < k) (hb : 0 < b) (spec : NeumannSpec k b P)
    (h : RawBM μ (fun t w => w t)) (hs : StationaryNormalLaw b P μ)
    (hc : 0 < C) (pi : GapPI (relativeUniform k b) C) :
    PointWindowBound P b C :=
  pointWindowBound spec (Harnack.of_stationaryNormalLaw hk hb spec h hs)
    (chain hk hb) (gradientBound hk hb spec h hs) hc pi

end BirkhoffMix.Salez
