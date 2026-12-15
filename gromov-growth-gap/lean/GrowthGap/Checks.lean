module -- shake: keep-all (the audit must see every project module)

import all GrowthGap.Action
import all GrowthGap.Bounds
import all GrowthGap.Cells
import all GrowthGap.CentralSchur
import all GrowthGap.Chain
import all GrowthGap.Chart
import all GrowthGap.Coeff
import all GrowthGap.Commutator
import all GrowthGap.Compression
import all GrowthGap.CosetCode
import all GrowthGap.CosetDiscrepancy
import all GrowthGap.CosetGrowth
import all GrowthGap.CosetLength
import all GrowthGap.CosetPeriod
import all GrowthGap.Costs
import all GrowthGap.Counting
import all GrowthGap.CubeBalance
import all GrowthGap.CubeFaces
import all GrowthGap.CubeFixed
import all GrowthGap.CubeParity
import all GrowthGap.Cutoff
import all GrowthGap.Defect
import all GrowthGap.Definitions
import all GrowthGap.Detection
import all GrowthGap.DetectorPlan
import all GrowthGap.DigitBasis
import all GrowthGap.DigitCode
import all GrowthGap.DigitCount
import all GrowthGap.DigitPower
import all GrowthGap.Displacement
import all GrowthGap.Exit
import all GrowthGap.FactorBound
import all GrowthGap.FactorDegree
import all GrowthGap.FactorProjection
import all GrowthGap.FactorReal
import all GrowthGap.FactorSchedule
import all GrowthGap.Fibers
import all GrowthGap.FiniteAtom
import all GrowthGap.FiniteAutos
import all GrowthGap.FiniteBlock
import all GrowthGap.FiniteChain
import all GrowthGap.FiniteClean
import all GrowthGap.FiniteCosets
import all GrowthGap.FiniteCost
import all GrowthGap.FiniteDiameter
import all GrowthGap.FiniteDiameterStatement
import all GrowthGap.FiniteFamily
import all GrowthGap.FiniteFragment
import all GrowthGap.FiniteInner
import all GrowthGap.FiniteLocated
import all GrowthGap.FiniteMeet
import all GrowthGap.FiniteMerge
import all GrowthGap.FiniteOpposite
import all GrowthGap.FiniteOrders
import all GrowthGap.FinitePeel
import all GrowthGap.FinitePrimitive
import all GrowthGap.FiniteProducts
import all GrowthGap.FiniteScale
import all GrowthGap.FiniteSections
import all GrowthGap.FiniteSeparate
import all GrowthGap.FiniteSeries
import all GrowthGap.FiniteShort
import all GrowthGap.FirstChart
import all GrowthGap.ForestChoice
import all GrowthGap.ForestCore
import all GrowthGap.ForestLift
import all GrowthGap.ForestObstruction
import all GrowthGap.ForestScale
import all GrowthGap.ForestShort
import all GrowthGap.ForestTree
import all GrowthGap.GapAbelian
import all GrowthGap.GapAction
import all GrowthGap.GapAdapted
import all GrowthGap.GapAlphabet
import all GrowthGap.GapBrackets
import all GrowthGap.GapCharacter
import all GrowthGap.GapCommutators
import all GrowthGap.GapContraction
import all GrowthGap.GapCyclic
import all GrowthGap.GapHall
import all GrowthGap.GapIndex
import all GrowthGap.GapInvariant
import all GrowthGap.GapLattice
import all GrowthGap.GapLeibniz
import all GrowthGap.GapLength
import all GrowthGap.GapLift
import all GrowthGap.GapPacking
import all GrowthGap.GapReal
import all GrowthGap.GapScale
import all GrowthGap.GapSelection
import all GrowthGap.GapSeries
import all GrowthGap.GapSlow
import all GrowthGap.GapTorsion
import all GrowthGap.Gauge
import all GrowthGap.GlobalStatement
import all GrowthGap.Growth
import all GrowthGap.GrowthBalls
import all GrowthGap.GrowthStatement
import all GrowthGap.Kernel
import all GrowthGap.KernelCell
import all GrowthGap.KernelGap
import all GrowthGap.KernelGapStatement
import all GrowthGap.LayerBudget
import all GrowthGap.LayerConclusion
import all GrowthGap.LayerConjugation
import all GrowthGap.LayerDepth
import all GrowthGap.LayerLinear
import all GrowthGap.LayerReal
import all GrowthGap.LayerShift
import all GrowthGap.LayerSteps
import all GrowthGap.LayerStop
import all GrowthGap.LayerTower
import all GrowthGap.LayerWords
import all GrowthGap.LogSquaredGap
import all GrowthGap.LogSquaredGapStatement
import all GrowthGap.LogSquaredRelative
import all GrowthGap.LogSquaredRelativeStatement
import all GrowthGap.Mixed
import all GrowthGap.MixedActivate
import all GrowthGap.MixedBalance
import all GrowthGap.MixedCutoff
import all GrowthGap.MixedLaw
import all GrowthGap.MixedMetric
import all GrowthGap.MixedMotion
import all GrowthGap.MixedScale
import all GrowthGap.MixedScores
import all GrowthGap.MixedSelection
import all GrowthGap.MixedShare
import all GrowthGap.MixedSolver
import all GrowthGap.MixedTrial
import all GrowthGap.MixedValue
import all GrowthGap.MixedWindow
import all GrowthGap.Operator
import all GrowthGap.Packing
import all GrowthGap.PairActual
import all GrowthGap.PairDigits
import all GrowthGap.PairFailure
import all GrowthGap.PairGood
import all GrowthGap.PairLaw
import all GrowthGap.PairMarginal
import all GrowthGap.PairMatch
import all GrowthGap.PairMean
import all GrowthGap.PairMoments
import all GrowthGap.PairPrior
import all GrowthGap.PairProgress
import all GrowthGap.PairProjected
import all GrowthGap.PairReverse
import all GrowthGap.PairScale
import all GrowthGap.PairScore
import all GrowthGap.PairState
import all GrowthGap.PairUniform
import all GrowthGap.PairUpdate
import all GrowthGap.PairVariance
import all GrowthGap.Path
import all GrowthGap.PerfectGap
import all GrowthGap.PerfectGapStatement
import all GrowthGap.Plateau
import all GrowthGap.PolynomialLift
import all GrowthGap.PolynomialSeries
import all GrowthGap.PowerTests
import all GrowthGap.Prices
import all GrowthGap.PrimeTrace
import all GrowthGap.Probe
import all GrowthGap.Quotient
import all GrowthGap.Reduced
import all GrowthGap.Regular
import all GrowthGap.RelativeAbelian
import all GrowthGap.RelativeAmplification
import all GrowthGap.RelativeAnchor
import all GrowthGap.RelativeBottom
import all GrowthGap.RelativeCentral
import all GrowthGap.RelativeCompression
import all GrowthGap.RelativeConjugates
import all GrowthGap.RelativeDigits
import all GrowthGap.RelativeFrame
import all GrowthGap.RelativeGoal
import all GrowthGap.RelativeImage
import all GrowthGap.RelativeKernel
import all GrowthGap.RelativeLayers
import all GrowthGap.RelativeLift
import all GrowthGap.RelativeNet
import all GrowthGap.RelativeNormal
import all GrowthGap.RelativeProbe
import all GrowthGap.RelativePullback
import all GrowthGap.RelativeReduction
import all GrowthGap.RelativeScales
import all GrowthGap.RelativeSmall
import all GrowthGap.RelativeTrap
import all GrowthGap.RelativeVolume
import all GrowthGap.RelativeWindow
import all GrowthGap.RotationPacking
import all GrowthGap.RotationPower
import all GrowthGap.Runs
import all GrowthGap.Second
import all GrowthGap.SectionGap
import all GrowthGap.SectionGapStatement
import all GrowthGap.SectionTest
import all GrowthGap.SectionTree
import all GrowthGap.SectionTreeGap
import all GrowthGap.SeriesGap
import all GrowthGap.SeriesGapStatement
import all GrowthGap.ShortChain
import all GrowthGap.ShortKernels
import all GrowthGap.ShortNormal
import all GrowthGap.ShortQuotient
import all GrowthGap.ShortRotation
import all GrowthGap.ShortStep
import all GrowthGap.ShortTower
import all GrowthGap.SignalDensity
import all GrowthGap.SignalDetector
import all GrowthGap.SignalHit
import all GrowthGap.SignalInformation
import all GrowthGap.SignalMartingale
import all GrowthGap.SignalNoise
import all GrowthGap.SignalPair
import all GrowthGap.SignalPrice
import all GrowthGap.SignalProjection
import all GrowthGap.SignalReverse
import all GrowthGap.SignalReversible
import all GrowthGap.SignalScale
import all GrowthGap.SignalTest
import all GrowthGap.SignalTransform
import all GrowthGap.SignalWords
import all GrowthGap.SimpleAction
import all GrowthGap.SimpleCount
import all GrowthGap.SimpleDescent
import all GrowthGap.SimpleFactor
import all GrowthGap.SimpleGap
import all GrowthGap.SimpleGapStatement
import all GrowthGap.SimpleMaps
import all GrowthGap.SimpleSmall
import all GrowthGap.Smooth
import all GrowthGap.SolvableAbelian
import all GrowthGap.SolvableAffine
import all GrowthGap.SolvableCentral
import all GrowthGap.SolvableCost
import all GrowthGap.SolvableElementary
import all GrowthGap.SolvableFlag
import all GrowthGap.SolvableIndex
import all GrowthGap.SolvableIrred
import all GrowthGap.SolvableLayers
import all GrowthGap.SolvableLengthStatement
import all GrowthGap.SolvableLinear
import all GrowthGap.SolvableOrbit
import all GrowthGap.SolvablePairing
import all GrowthGap.SolvablePerm
import all GrowthGap.SolvableProjective
import all GrowthGap.SolvableScalar
import all GrowthGap.SolvableSpace
import all GrowthGap.SolvableWeight
import all GrowthGap.Spectral
import all GrowthGap.SquareActive
import all GrowthGap.SquareBalls
import all GrowthGap.SquareDescent
import all GrowthGap.SquareDetector
import all GrowthGap.SquareEntry
import all GrowthGap.SquareFine
import all GrowthGap.SquareKernel
import all GrowthGap.SquareLift
import all GrowthGap.SquareMixed
import all GrowthGap.SquarePool
import all GrowthGap.SquareQuiet
import all GrowthGap.SquareReal
import all GrowthGap.SquareReset
import all GrowthGap.SquareRounds
import all GrowthGap.SquareRun
import all GrowthGap.SquareScale
import all GrowthGap.SquareTwist
import all GrowthGap.SquareUniform
import all GrowthGap.SquaredConjugation
import all GrowthGap.StageAngle
import all GrowthGap.StageBracket
import all GrowthGap.StageDigits
import all GrowthGap.StageMotion
import all GrowthGap.StagePacking
import all GrowthGap.StageProduct
import all GrowthGap.StageQuiet
import all GrowthGap.StageScale
import all GrowthGap.StageSequence
import all GrowthGap.StageSpeeds
import all GrowthGap.StageSubgroup
import all GrowthGap.StageTower
import all GrowthGap.Stages
import all GrowthGap.Statement
import all GrowthGap.Subgroup
import all GrowthGap.Sylvester
import all GrowthGap.Telescope
import all GrowthGap.TotalGroup
import all GrowthGap.TraceCharacter
import all GrowthGap.TraceExpansion
import all GrowthGap.TraceSpectrum
import all GrowthGap.Translation
import all GrowthGap.TriangleBalance
import all GrowthGap.TriangleCut
import all GrowthGap.TriangleRank
import all GrowthGap.TriangleTest
import all GrowthGap.Vector
import all GrowthGap.WalkAverage
import all GrowthGap.WalkBlock
import all GrowthGap.WalkColor
import all GrowthGap.WalkCovariance
import all GrowthGap.WalkCut
import all GrowthGap.WalkDetector
import all GrowthGap.WalkDiffuse
import all GrowthGap.WalkEntropy
import all GrowthGap.WalkEscape
import all GrowthGap.WalkExistence
import all GrowthGap.WalkHarmonic
import all GrowthGap.WalkLaw
import all GrowthGap.WalkMetric
import all GrowthGap.WalkMoments
import all GrowthGap.WalkOrbit
import all GrowthGap.WalkPath
import all GrowthGap.WalkProjection
import all GrowthGap.WalkRotation
import all GrowthGap.WalkScale
import all GrowthGap.WalkSeparation
import all GrowthGap.WalkSignal
import all GrowthGap.WalkSmooth
import all GrowthGap.WalkTrace
import all GrowthGap.WalkTranslation
import all GrowthGap.WalkTriangle
import all GrowthGap.WalkWindow
import all GrowthGap.WideBottom
import all GrowthGap.WideCell
import all GrowthGap.WideChain
import all GrowthGap.WideCompression
import all GrowthGap.WideConclusion
import all GrowthGap.WideDescent
import all GrowthGap.WideDetector
import all GrowthGap.WideDigits
import all GrowthGap.WideKernel
import all GrowthGap.WideLift
import all GrowthGap.WidePad
import all GrowthGap.WidePool
import all GrowthGap.WideQuiet
import all GrowthGap.WideReal
import all GrowthGap.WideReduction
import all GrowthGap.WideRun
import all GrowthGap.WideScale
import all GrowthGap.WideScore
import all GrowthGap.WideTrap
import all GrowthGap.WideTwist
import Lean

example : BGT.LogSquaredGrowthGap := BGT.logSquaredGrowthGap
example : BGT.LogSquaredGrowthRank := BGT.logSquaredGrowthRank
example : BGT.LogSquaredGrowthDiameter := BGT.logSquaredGrowthDiameter
example : BGT.LogSquaredGrowthRelative := BGT.logSquaredGrowthRelative
example : BGT.LogSquaredRelativeRank := BGT.logSquaredRelativeRank
example : BGT.ShortPerfectReduction := BGT.shortPerfectReduction
example : BGT.StretchedPerfectObstruction := BGT.stretchedPerfectObstruction
example : BGT.StretchedPerfectGap := BGT.stretchedPerfectGap
example : BGT.StretchedResidualGap := BGT.stretchedResidualGap
example : BGT.StretchedSectionObstruction := BGT.stretchedSectionObstruction
example : BGT.StretchedSectionGap := BGT.stretchedSectionGap
example : BGT.StretchedTreeGap := BGT.stretchedTreeGap

#print axioms BGT.LogSquaredGrowthGap
#print axioms BGT.logSquaredGrowthGap
#print axioms BGT.LogSquaredGrowthRank
#print axioms BGT.logSquaredGrowthRank
#print axioms BGT.LogSquaredGrowthDiameter
#print axioms BGT.logSquaredGrowthDiameter
#print axioms BGT.LogSquaredGrowthRelative
#print axioms BGT.logSquaredGrowthRelative
#print axioms BGT.LogSquaredRelativeRank
#print axioms BGT.logSquaredRelativeRank
#print axioms BGT.ShortPerfectReduction
#print axioms BGT.shortPerfectReduction
#print axioms BGT.StretchedPerfectObstruction
#print axioms BGT.stretchedPerfectObstruction
#print axioms BGT.StretchedPerfectGap
#print axioms BGT.stretchedPerfectGap
#print axioms BGT.StretchedResidualGap
#print axioms BGT.stretchedResidualGap
#print axioms BGT.StretchedSectionObstruction
#print axioms BGT.stretchedSectionObstruction
#print axioms BGT.StretchedSectionGap
#print axioms BGT.stretchedSectionGap
#print axioms BGT.StretchedTreeGap
#print axioms BGT.stretchedTreeGap

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  -- Every file of the library except this one must be imported (with `import all`) above.
  let files ← (System.FilePath.mk "GrowthGap").readDir
  let modules := files.filterMap fun f =>
    match f.fileName.dropSuffix? ".lean" with
    | some stem => if stem.toString == "Checks" then none else some (`GrowthGap ++ .mkSimple stem.toString)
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
            `BGT.LogSquaredGrowthGap, `BGT.LogSquaredGrowthRank, `BGT.LogSquaredGrowthDiameter,
            `BGT.LogSquaredGrowthRelative, `BGT.LogSquaredRelativeRank,
            `BGT.ShortPerfectReduction, `BGT.StretchedPerfectObstruction,
            `BGT.StretchedPerfectGap, `BGT.StretchedResidualGap,
            `BGT.StretchedSectionObstruction, `BGT.StretchedSectionGap,
            `BGT.StretchedTreeGap].contains n then
          checked := checked + 1
          for ax in ← collectAxioms n do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{n} uses forbidden axiom {ax}"
  if checked < 3000 then throwError "Audit missed project modules ({checked})"
  logInfo m!"Checked {checked} declarations across {modules.size} project modules."
