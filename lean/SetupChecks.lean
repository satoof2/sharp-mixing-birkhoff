import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean

open Filter MeasureTheory ProbabilityTheory InformationTheory

-- 01 Matrix and 02 Body
#check EuclideanSpace
#check PiLp.norm_sq_eq_of_L2
#check Module.finrank
#check LinearEquiv.finrank_eq
#check Submodule.starProjection
#check Submodule.starProjection_apply_mem
#check doublyStochastic_eq_convexHull_permMatrix
#check extremePoints_doublyStochastic

-- 03 Distance, 06 HeatAPI, 32 Coupling and 33 Transport
#check tvDist_eq_integral_abs_rnDeriv_of_ac
#check tvDist_eq_iSup_finPartition_abs
#check tvDist_of_mutuallySingular
#check IsMarkovKernel
#check Measure.comp_assoc
#check klDiv_compProd_eq_add

-- 04 Threshold
#check csInf_le
#check le_csInf
#check tendsto_natCast_atTop_atTop

-- 05 Uniform, 14 Overlap and 20 Dyadic
#check measure_iUnion_le
#check measure_union_le
#check Finset.sum_comm
#check Finset.sum_range_sub
#check geom_sum_mul

-- 07 Noise and X5 Concentration
#check IsBrownianReal
#check IsBrownianReal.shift
#check IsBrownianReal.smul
#check IsPreBrownianReal.hasLaw_sub
#check IsPreBrownianReal.hasIndepIncrements
#check variance_id_gaussianReal
#check hasSubgaussianMGF_of_mem_Icc
#check HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun

#print axioms doublyStochastic_eq_convexHull_permMatrix
#print axioms tvDist_eq_integral_abs_rnDeriv_of_ac
#print axioms klDiv_compProd_eq_add
#print axioms IsBrownianReal.smul
#print axioms hasSubgaussianMGF_of_mem_Icc
#print axioms HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
