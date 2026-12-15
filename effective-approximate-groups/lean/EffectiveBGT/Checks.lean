module -- shake: keep-all (the audit must see every project module)

import all EffectiveBGT.Action
import all EffectiveBGT.AdjointRank
import all EffectiveBGT.Boundary
import all EffectiveBGT.Bounds
import all EffectiveBGT.BoxRoot
import all EffectiveBGT.BoxRootStatement
import all EffectiveBGT.Boxes
import all EffectiveBGT.Cells
import all EffectiveBGT.Central
import all EffectiveBGT.CentralRank
import all EffectiveBGT.CentralRankStatement
import all EffectiveBGT.CentralSet
import all EffectiveBGT.CentralTorsion
import all EffectiveBGT.Chain
import all EffectiveBGT.Chart
import all EffectiveBGT.ChartCount
import all EffectiveBGT.Coeff
import all EffectiveBGT.Commutator
import all EffectiveBGT.Commutators
import all EffectiveBGT.Compression
import all EffectiveBGT.Costs
import all EffectiveBGT.Counting
import all EffectiveBGT.CubeBalance
import all EffectiveBGT.CubeFaces
import all EffectiveBGT.CubeFixed
import all EffectiveBGT.CubeParity
import all EffectiveBGT.Cutoff
import all EffectiveBGT.Defect
import all EffectiveBGT.Definitions
import all EffectiveBGT.Detection
import all EffectiveBGT.DifferenceGrowth
import all EffectiveBGT.Displacement
import all EffectiveBGT.Drop
import all EffectiveBGT.Dyadic
import all EffectiveBGT.Embedding
import all EffectiveBGT.EmbeddingStatement
import all EffectiveBGT.Enlarge
import all EffectiveBGT.Exit
import all EffectiveBGT.Expansion
import all EffectiveBGT.Explicit
import all EffectiveBGT.ExplicitCorollaries
import all EffectiveBGT.ExplicitCorollariesStatement
import all EffectiveBGT.ExplicitDoubling
import all EffectiveBGT.ExplicitStatement
import all EffectiveBGT.Fibers
import all EffectiveBGT.FiniteKernel
import all EffectiveBGT.FirstChart
import all EffectiveBGT.FixedApplications
import all EffectiveBGT.FixedRank
import all EffectiveBGT.FixedStatement
import all EffectiveBGT.FixedWindow
import all EffectiveBGT.FlagAlphabet
import all EffectiveBGT.FlagCount
import all EffectiveBGT.FlagFree
import all EffectiveBGT.FlagGenerate
import all EffectiveBGT.FlagRise
import all EffectiveBGT.FlagRoots
import all EffectiveBGT.Frozen
import all EffectiveBGT.GapAbelian
import all EffectiveBGT.GapAction
import all EffectiveBGT.GapAdapted
import all EffectiveBGT.GapAlphabet
import all EffectiveBGT.GapBrackets
import all EffectiveBGT.GapCharacter
import all EffectiveBGT.GapCommutators
import all EffectiveBGT.GapContraction
import all EffectiveBGT.GapCyclic
import all EffectiveBGT.GapHall
import all EffectiveBGT.GapIndex
import all EffectiveBGT.GapInvariant
import all EffectiveBGT.GapLattice
import all EffectiveBGT.GapLeibniz
import all EffectiveBGT.GapLength
import all EffectiveBGT.GapLift
import all EffectiveBGT.GapPacking
import all EffectiveBGT.GapReal
import all EffectiveBGT.GapScale
import all EffectiveBGT.GapSelection
import all EffectiveBGT.GapSeries
import all EffectiveBGT.GapSlow
import all EffectiveBGT.GapTorsion
import all EffectiveBGT.GateClass
import all EffectiveBGT.GateCompose
import all EffectiveBGT.GateCounts
import all EffectiveBGT.GateMove
import all EffectiveBGT.GateRank
import all EffectiveBGT.GateResolution
import all EffectiveBGT.GateWords
import all EffectiveBGT.Gauge
import all EffectiveBGT.GlobalLongRootStatement
import all EffectiveBGT.GlobalSeries
import all EffectiveBGT.GlobalStatement
import all EffectiveBGT.Growth
import all EffectiveBGT.GrowthBalls
import all EffectiveBGT.GrowthCover
import all EffectiveBGT.GrowthGap
import all EffectiveBGT.GrowthScale
import all EffectiveBGT.GrowthStatement
import all EffectiveBGT.GrowthUltra
import all EffectiveBGT.HallWitt
import all EffectiveBGT.Halving
import all EffectiveBGT.InnerCover
import all EffectiveBGT.Kernel
import all EffectiveBGT.KernelCell
import all EffectiveBGT.LatticeBox
import all EffectiveBGT.LatticeCosets
import all EffectiveBGT.LatticeFixed
import all EffectiveBGT.LatticeMotion
import all EffectiveBGT.LatticeObstruction
import all EffectiveBGT.LatticeObstructionStatement
import all EffectiveBGT.LatticeVolume
import all EffectiveBGT.LayerAction
import all EffectiveBGT.LayerAverage
import all EffectiveBGT.LayerCentral
import all EffectiveBGT.LayerChain
import all EffectiveBGT.LayerClass
import all EffectiveBGT.LayerDistortion
import all EffectiveBGT.LayerKemperman
import all EffectiveBGT.LayerLength
import all EffectiveBGT.LayerProduct
import all EffectiveBGT.LayerVolume
import all EffectiveBGT.LayerWeights
import all EffectiveBGT.Linear
import all EffectiveBGT.LogRank
import all EffectiveBGT.LogRankStatement
import all EffectiveBGT.LongRoot
import all EffectiveBGT.LongRootStatement
import all EffectiveBGT.Mixed
import all EffectiveBGT.MixedLaw
import all EffectiveBGT.MixedMetric
import all EffectiveBGT.MixedSolver
import all EffectiveBGT.Nilpotence
import all EffectiveBGT.Operator
import all EffectiveBGT.Packing
import all EffectiveBGT.PatchBall
import all EffectiveBGT.PatchBuild
import all EffectiveBGT.PatchComm
import all EffectiveBGT.PatchCoordinates
import all EffectiveBGT.PatchCyclicLayer
import all EffectiveBGT.PatchDevelop
import all EffectiveBGT.PatchExtendAction
import all EffectiveBGT.PatchFlag
import all EffectiveBGT.PatchGauge
import all EffectiveBGT.PatchLocalAction
import all EffectiveBGT.PatchMap
import all EffectiveBGT.PatchNil
import all EffectiveBGT.PatchQuotient
import all EffectiveBGT.PatchSeparated
import all EffectiveBGT.PatchStage
import all EffectiveBGT.PatchTests
import all EffectiveBGT.PatchTorsion
import all EffectiveBGT.PatchTransfer
import all EffectiveBGT.Path
import all EffectiveBGT.Plateau
import all EffectiveBGT.Polynomial
import all EffectiveBGT.PolynomialGrowth
import all EffectiveBGT.Popular
import all EffectiveBGT.PowerTests
import all EffectiveBGT.Powers
import all EffectiveBGT.Prices
import all EffectiveBGT.Probe
import all EffectiveBGT.ProfileScale
import all EffectiveBGT.ProgressionObstruction
import all EffectiveBGT.ProgressionObstructionStatement
import all EffectiveBGT.ProgressionSubgroup
import all EffectiveBGT.Project
import all EffectiveBGT.ProjectedBoundary
import all EffectiveBGT.ProjectedCompression
import all EffectiveBGT.ProjectedMeet
import all EffectiveBGT.ProjectedPool
import all EffectiveBGT.ProjectedProbe
import all EffectiveBGT.ProjectedSlab
import all EffectiveBGT.ProjectedWindow
import all EffectiveBGT.Proof
import all EffectiveBGT.QuasiRank
import all EffectiveBGT.QuasiRankStatement
import all EffectiveBGT.QuasipolyBGT
import all EffectiveBGT.QuasipolyBGTStatement
import all EffectiveBGT.QuasipolyBox
import all EffectiveBGT.QuasipolyCost
import all EffectiveBGT.QuasipolyCover
import all EffectiveBGT.QuasipolyFew
import all EffectiveBGT.QuasipolyGlobalStatement
import all EffectiveBGT.QuasipolyGrowth
import all EffectiveBGT.QuasipolyGrowthStatement
import all EffectiveBGT.QuasipolyPacking
import all EffectiveBGT.QuasipolyScale
import all EffectiveBGT.Quotient
import all EffectiveBGT.Radii
import all EffectiveBGT.RankBound
import all EffectiveBGT.RankCentral
import all EffectiveBGT.RankChart
import all EffectiveBGT.RankCutoff
import all EffectiveBGT.RankJoint
import all EffectiveBGT.RankProject
import all EffectiveBGT.RankSection
import all EffectiveBGT.RankSet
import all EffectiveBGT.RankTorsion
import all EffectiveBGT.Reduced
import all EffectiveBGT.Regular
import all EffectiveBGT.RelativeAbelian
import all EffectiveBGT.RelativeAmplification
import all EffectiveBGT.RelativeAnchor
import all EffectiveBGT.RelativeBottom
import all EffectiveBGT.RelativeCentral
import all EffectiveBGT.RelativeCompression
import all EffectiveBGT.RelativeConjugates
import all EffectiveBGT.RelativeDigits
import all EffectiveBGT.RelativeFrame
import all EffectiveBGT.RelativeGoal
import all EffectiveBGT.RelativeImage
import all EffectiveBGT.RelativeKernel
import all EffectiveBGT.RelativeLayers
import all EffectiveBGT.RelativeLift
import all EffectiveBGT.RelativeNet
import all EffectiveBGT.RelativeNormal
import all EffectiveBGT.RelativeProbe
import all EffectiveBGT.RelativePullback
import all EffectiveBGT.RelativeReduction
import all EffectiveBGT.RelativeScales
import all EffectiveBGT.RelativeSmall
import all EffectiveBGT.RelativeTrap
import all EffectiveBGT.RelativeVolume
import all EffectiveBGT.RelativeWindow
import all EffectiveBGT.Removal
import all EffectiveBGT.Rescale
import all EffectiveBGT.RootAction
import all EffectiveBGT.RootBox
import all EffectiveBGT.RootBudget
import all EffectiveBGT.RootColor
import all EffectiveBGT.RootDescent
import all EffectiveBGT.RootEnergy
import all EffectiveBGT.RootEnvelope
import all EffectiveBGT.RootExceptions
import all EffectiveBGT.RootExpansion
import all EffectiveBGT.RootExponential
import all EffectiveBGT.RootFibre
import all EffectiveBGT.RootFixed
import all EffectiveBGT.RootGood
import all EffectiveBGT.RootImages
import all EffectiveBGT.RootLetters
import all EffectiveBGT.RootMotion
import all EffectiveBGT.RootNorm
import all EffectiveBGT.RootNumbers
import all EffectiveBGT.RootPeak
import all EffectiveBGT.RootPrefix
import all EffectiveBGT.RootProducts
import all EffectiveBGT.RootProgress
import all EffectiveBGT.RootRamp
import all EffectiveBGT.RootReference
import all EffectiveBGT.RootRotation
import all EffectiveBGT.RootRoute
import all EffectiveBGT.RootRows
import all EffectiveBGT.RootSampling
import all EffectiveBGT.RootScales
import all EffectiveBGT.RootScore
import all EffectiveBGT.RootSignal
import all EffectiveBGT.RootSix
import all EffectiveBGT.RootSlice
import all EffectiveBGT.RootSpeeds
import all EffectiveBGT.RootStart
import all EffectiveBGT.RootTuples
import all EffectiveBGT.RootVariation
import all EffectiveBGT.RootWeights
import all EffectiveBGT.Runs
import all EffectiveBGT.Second
import all EffectiveBGT.SecondCover
import all EffectiveBGT.SecondIncrement
import all EffectiveBGT.SecondRoot
import all EffectiveBGT.SecondScales
import all EffectiveBGT.Slices
import all EffectiveBGT.Smooth
import all EffectiveBGT.Spectral
import all EffectiveBGT.Stable
import all EffectiveBGT.Stages
import all EffectiveBGT.Statement
import all EffectiveBGT.StepBox
import all EffectiveBGT.StepCost
import all EffectiveBGT.StepLink
import all EffectiveBGT.StepQuasipoly
import all EffectiveBGT.StepQuasipolyGlobalStatement
import all EffectiveBGT.StepQuasipolyStatement
import all EffectiveBGT.StepScale
import all EffectiveBGT.StepTrees
import all EffectiveBGT.StepWide
import all EffectiveBGT.StepWindow
import all EffectiveBGT.Subgroup
import all EffectiveBGT.SubgroupGlobal
import all EffectiveBGT.Sylvester
import all EffectiveBGT.Tails
import all EffectiveBGT.Telescope
import all EffectiveBGT.Torsion
import all EffectiveBGT.TorsionFinite
import all EffectiveBGT.TorsionRemoval
import all EffectiveBGT.TorsionStatement
import all EffectiveBGT.TotalGroup
import all EffectiveBGT.Tower
import all EffectiveBGT.Translation
import all EffectiveBGT.UltraStatement
import all EffectiveBGT.Vector
import all EffectiveBGT.Volume
import all EffectiveBGT.WalkAverage
import all EffectiveBGT.WalkBlock
import all EffectiveBGT.WalkColor
import all EffectiveBGT.WalkCovariance
import all EffectiveBGT.WalkCut
import all EffectiveBGT.WalkDetector
import all EffectiveBGT.WalkDiffuse
import all EffectiveBGT.WalkEntropy
import all EffectiveBGT.WalkEscape
import all EffectiveBGT.WalkExistence
import all EffectiveBGT.WalkHarmonic
import all EffectiveBGT.WalkLaw
import all EffectiveBGT.WalkMetric
import all EffectiveBGT.WalkMoments
import all EffectiveBGT.WalkOrbit
import all EffectiveBGT.WalkPath
import all EffectiveBGT.WalkProjection
import all EffectiveBGT.WalkRotation
import all EffectiveBGT.WalkScale
import all EffectiveBGT.WalkSeparation
import all EffectiveBGT.WalkSignal
import all EffectiveBGT.WalkSmooth
import all EffectiveBGT.WalkTranslation
import all EffectiveBGT.WalkWindow
import all EffectiveBGT.Words
import Lean

example : BGT.Theorem210 := BGT.theorem210
example : BGT.Theorem11 := BGT.theorem11
example : BGT.Corollary12 := BGT.corollary12
example : BGT.Corollary14 := BGT.corollary14
example : BGT.Theorem11Sharp := BGT.theorem11Sharp
example : BGT.Corollary12Sharp := BGT.corollary12Sharp
example : BGT.Corollary14Sharp := BGT.corollary14Sharp
example : BGT.Theorem11Ultra := BGT.theorem11Ultra
example : BGT.Corollary12Ultra := BGT.corollary12Ultra
example : BGT.Corollary14Ultra := BGT.corollary14Ultra
example : BGT.Corollary14Adaptive := BGT.corollary14Adaptive
example : BGT.LongRoot := BGT.longRoot
example : BGT.GlobalLongRoot := BGT.globalLongRoot
example : BGT.Theorem11Quasipoly := BGT.theorem11Quasipoly
example : BGT.Corollary12Quasipoly := BGT.corollary12Quasipoly
example : BGT.Theorem11LogStep := BGT.theorem11LogStep
example : BGT.Corollary12LogStep := BGT.corollary12LogStep
example : BGT.Corollary12TorsionFree := BGT.corollary12TorsionFree
example : BGT.Corollary12ModuloTorsion := BGT.corollary12ModuloTorsion
example : BGT.Corollary12CentralRank := BGT.corollary12CentralRank
example : BGT.Corollary14Quasipoly := BGT.corollary14Quasipoly
example : BGT.Corollary14Chart := BGT.corollary14Chart
example : BGT.FactorialObstruction := BGT.factorialObstruction
example : BGT.NoPolynomialCover := BGT.noPolynomialCover
example : BGT.FactorialProgressionObstruction := BGT.factorialProgressionObstruction
example : BGT.NoPolynomialProgression := BGT.noPolynomialProgression
example : BGT.BoxRootObstruction := BGT.boxRootObstruction
example : BGT.QuadraticRootObstruction := BGT.quadraticRootObstruction
example : BGT.LogRankProgression := BGT.logRankProgression
example : BGT.LogRankSubgroup := BGT.logRankSubgroup
example : BGT.ExplicitDoubling := BGT.explicitDoubling
example : BGT.ExplicitGrowth := BGT.explicitGrowth
example : BGT.ExplicitAbsoluteGrowth := BGT.explicitAbsoluteGrowth
example : BGT.ExplicitMargulis := BGT.explicitMargulis
example : BGT.Fixed.LogRankProgression := BGT.Fixed.logRankProgression
example : BGT.Fixed.LogRankSubgroup := BGT.Fixed.logRankSubgroup
example : BGT.Fixed.ExplicitDoubling := BGT.Fixed.explicitDoubling
example : BGT.Fixed.ExplicitGrowth := BGT.Fixed.explicitGrowth
example : BGT.Fixed.ExplicitAbsoluteGrowth := BGT.Fixed.explicitAbsoluteGrowth
example : BGT.Fixed.ExplicitMargulis := BGT.Fixed.explicitMargulis
example : BGT.Theorem213 := BGT.theorem213
example : BGT.BoundedTorsion := BGT.boundedTorsion

#print axioms BGT.Theorem210
#print axioms BGT.theorem210
#print axioms BGT.Theorem11Quasipoly
#print axioms BGT.theorem11Quasipoly
#print axioms BGT.Corollary12Quasipoly
#print axioms BGT.corollary12Quasipoly
#print axioms BGT.Theorem11LogStep
#print axioms BGT.theorem11LogStep
#print axioms BGT.Corollary12LogStep
#print axioms BGT.corollary12LogStep
#print axioms BGT.Corollary12TorsionFree
#print axioms BGT.corollary12TorsionFree
#print axioms BGT.Corollary12CentralRank
#print axioms BGT.corollary12CentralRank
#print axioms BGT.LongRoot
#print axioms BGT.longRoot
#print axioms BGT.GlobalLongRoot
#print axioms BGT.globalLongRoot
#print axioms BGT.FactorialObstruction
#print axioms BGT.factorialObstruction
#print axioms BGT.NoPolynomialCover
#print axioms BGT.noPolynomialCover
#print axioms BGT.FactorialProgressionObstruction
#print axioms BGT.factorialProgressionObstruction
#print axioms BGT.NoPolynomialProgression
#print axioms BGT.noPolynomialProgression
#print axioms BGT.BoxRootObstruction
#print axioms BGT.boxRootObstruction
#print axioms BGT.QuadraticRootObstruction
#print axioms BGT.quadraticRootObstruction
#print axioms BGT.Fixed.logRankProgression
#print axioms BGT.Fixed.logRankSubgroup
#print axioms BGT.theorem213
#print axioms BGT.boundedTorsion

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  -- Every file of the library except this one must be imported (with `import all`) above.
  let files ← (System.FilePath.mk "EffectiveBGT").readDir
  let modules := files.filterMap fun f =>
    match f.fileName.dropSuffix? ".lean" with
    | some stem => if stem.toString == "Checks" then none else some (`EffectiveBGT ++ .mkSimple stem.toString)
    | none => none
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Audit missing module {m}"
  let project := env.header.moduleNames.map fun m => modules.contains m
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if project[idx.toNat]! then
        if ci.isAxiom then throwError "Project axiom {n}"
        if (ci matches .thmInfo _) || [
            `BGT.Theorem210, `BGT.Theorem11, `BGT.Corollary12, `BGT.Corollary14,
            `BGT.Theorem11Sharp, `BGT.Corollary12Sharp, `BGT.Corollary14Sharp,
            `BGT.Theorem11Ultra, `BGT.Corollary12Ultra, `BGT.Corollary14Ultra,
            `BGT.Corollary14Adaptive, `BGT.LongRoot, `BGT.GlobalLongRoot,
            `BGT.Theorem11Quasipoly, `BGT.Corollary12Quasipoly,
            `BGT.Theorem11LogStep, `BGT.Corollary12LogStep,
            `BGT.Corollary12TorsionFree, `BGT.Corollary12ModuloTorsion, `BGT.Corollary12CentralRank,
            `BGT.Corollary14Quasipoly, `BGT.Corollary14Chart, `BGT.QuasipolyGrowth,
            `BGT.FactorialObstruction, `BGT.NoPolynomialCover,
            `BGT.FactorialProgressionObstruction, `BGT.NoPolynomialProgression,
            `BGT.BoxRootObstruction, `BGT.QuadraticRootObstruction,
            `BGT.LogRankProgression, `BGT.LogRankSubgroup,
            `BGT.ExplicitDoubling, `BGT.ExplicitGrowth, `BGT.ExplicitAbsoluteGrowth, `BGT.ExplicitMargulis,
            `BGT.Fixed.LogRankProgression, `BGT.Fixed.LogRankSubgroup,
            `BGT.Fixed.ExplicitDoubling, `BGT.Fixed.ExplicitGrowth, `BGT.Fixed.ExplicitAbsoluteGrowth, `BGT.Fixed.ExplicitMargulis,
            `BGT.Theorem213, `BGT.GlobalCopy, `BGT.BoundedTorsion,
            `BGT.CosetNormal].contains n then
          checked := checked + 1
          for ax in ← collectAxioms n do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{n} uses forbidden axiom {ax}"
  if checked < 4500 then throwError "Audit missed project modules ({checked})"
  logInfo m!"Checked {checked} declarations across {modules.size} project modules."
