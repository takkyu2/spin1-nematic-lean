# Proof Module Index

[Overview](../README.md) · [Proof guide](Proof.md) ·
[Finite certificates](Certificates.md) · [Verification](Verification.md)

The public entry points are [Challenge.lean](../Challenge.lean) and
[Solution.lean](../Solution.lean). Below are all 279 implementation modules
under [`Nematic/`](../Nematic/), ordered so that every module's direct
dependencies appear before it (reading top to bottom, and left to right within
each row). Auxiliary audit drivers reside in [Axioms.lean](../Axioms.lean) and
[scripts/Interface.lean](../scripts/Interface.lean).

The final column reports the sum of per-module elapsed wall seconds for each
`lean -j1` process recorded in [docs/verification/verify.log](verification/verify.log).
Because up to two workers run concurrently, overlapping wall intervals are
counted in each module's individual duration; this sum is distinct from total
wall-clock build time, CPU time, and Lake Comparator replay time.

## Model, graph selection, and density minimization

| Mathematical role | Modules | Sum of module seconds |
| --- | --- | ---: |
| Finite model definitions and matrix algebra | [Model](../Nematic/Model.lean) · [Local](../Nematic/Local.lean) · [Algebra](../Nematic/Algebra.lean) · [Ground](../Nematic/Ground.lean) · [Panel](../Nematic/Panel.lean) | 25.3 |
| Periodic tori, pressure, and translation invariance | [Torus](../Nematic/Torus.lean) · [Thermodynamics](../Nematic/Thermodynamics.lean) · [Perron](../Nematic/Perron.lean) | 12.4 |
| Configuration comparisons and color transitions | [Comparison](../Nematic/Comparison.lean) · [Cost](../Nematic/Cost.lean) · [Walk](../Nematic/Walk.lean) · [Paths](../Nematic/Paths.lean) · [Signs](../Nematic/Signs.lean) · [Rotation](../Nematic/Rotation.lean) | 19.7 |
| Remote ultrafilter limits and extreme-point factorization | [Remote](../Nematic/Remote.lean) · [Push](../Nematic/Push.lean) · [Slab](../Nematic/Slab.lean) · [Rays](../Nematic/Rays.lean) · [Splitting](../Nematic/Splitting.lean) · [Factor](../Nematic/Factor.lean) | 20.3 |
| Axis determination from two- and three-site signs | [Orientation](../Nematic/Orientation.lean) · [Tilt](../Nematic/Tilt.lean) · [Form](../Nematic/Form.lean) | 14.1 |
| Distant conditioning tests and cone stability | [Cancellation](../Nematic/Cancellation.lean) · [TestCost](../Nematic/TestCost.lean) · [Sampling](../Nematic/Sampling.lean) · [TestEval](../Nematic/TestEval.lean) · [Reach](../Nematic/Reach.lean) · [Condition](../Nematic/Condition.lean) | 22.7 |
| Uniaxial law, dipole vanishing, and spectral constraints | [Axis](../Nematic/Axis.lean) · [Dipole](../Nematic/Dipole.lean) · [Values](../Nematic/Values.lean) | 9.8 |
| Conditioning by dominated positive maps | [Positive](../Nematic/Positive.lean) · [Selector](../Nematic/Selector.lean) · [Selected](../Nematic/Selected.lean) | 9.7 |
| Joint approximate spectrum and weak cluster points | [LocalProbe](../Nematic/LocalProbe.lean) · [ProbeSite](../Nematic/ProbeSite.lean) · [SpectrumExists](../Nematic/SpectrumExists.lean) · [Claims](../Nematic/Claims.lean) | 22.8 |
| Induced finite exhaustions of bounded-degree graphs | [Exhaust](../Nematic/Exhaust.lean) | 2.9 |
| Window convergence of the tensor Bragg weight | [Kernel](../Nematic/Kernel.lean) · [Bragg](../Nematic/Bragg.lean) | 7.1 |
| Positive-density local packing and minimizer selection | [Packing](../Nematic/Packing.lean) · [Batch](../Nematic/Batch.lean) · [BatchScore](../Nematic/BatchScore.lean) · [Penalty](../Nematic/Penalty.lean) · [Deficit](../Nematic/Deficit.lean) · [Translation](../Nematic/Translation.lean) · [Density](../Nematic/Density.lean) | 22.6 |

## Reflection positivity, local measurements, and infrared bound

| Mathematical role | Modules | Sum of module seconds |
| --- | --- | ---: |
| Bond-centered reflection and Gaussian domination | [CompletionC](../Nematic/CompletionC.lean) · [CrossBound](../Nematic/CrossBound.lean) · [Split](../Nematic/Split.lean) · [ReflectUnit](../Nematic/ReflectUnit.lean) · [MirrorCost](../Nematic/MirrorCost.lean) · [MirrorLine](../Nematic/MirrorLine.lean) · [ReflectLoss](../Nematic/ReflectLoss.lean) · [ReflectTotal](../Nematic/ReflectTotal.lean) · [Gaussian](../Nematic/Gaussian.lean) | 32.9 |
| Two-outcome measurements and first-moment susceptibility | [Instrument](../Nematic/Instrument.lean) · [Quiet](../Nematic/Quiet.lean) · [Measure](../Nematic/Measure.lean) · [Placement](../Nematic/Placement.lean) · [Weak](../Nematic/Weak.lean) · [Source](../Nematic/Source.lean) · [Perturb](../Nematic/Perturb.lean) · [FirstMoment](../Nematic/FirstMoment.lean) | 28.9 |
| Double commutators and contracted correlation kernel | [Frame](../Nematic/Frame.lean) · [Between](../Nematic/Between.lean) · [Kick](../Nematic/Kick.lean) · [Excitation](../Nematic/Excitation.lean) · [Correlation](../Nematic/Correlation.lean) · [BondMoment](../Nematic/BondMoment.lean) · [TensorBound](../Nematic/TensorBound.lean) · [Envelope](../Nematic/Envelope.lean) · [KernelBound](../Nematic/KernelBound.lean) · [Static](../Nematic/Static.lean) | 44.6 |
| Brillouin-zone functionals and momentum-space infrared bound | [Zone](../Nematic/Zone.lean) · [Functional](../Nematic/Functional.lean) · [Grid](../Nematic/Grid.lean) · [Overlap](../Nematic/Overlap.lean) · [Fejer](../Nematic/Fejer.lean) · [Plane](../Nematic/Plane.lean) · [Infrared](../Nematic/Infrared.lean) | 28.8 |

## Fourier filter, variational strip, and coupling interval

| Mathematical role | Modules | Sum of module seconds |
| --- | --- | ---: |
| Zero-mode isolation and singular-kernel envelope | [Harmonic](../Nematic/Harmonic.lean) · [Detection](../Nematic/Detection.lean) · [RootPoly](../Nematic/RootPoly.lean) · [Singularity](../Nematic/Singularity.lean) · [Walks](../Nematic/Walks.lean) · [Remainder](../Nematic/Remainder.lean) · [Tangent](../Nematic/Tangent.lean) · [Budget](../Nematic/Budget.lean) | 29.9 |
| Square-lattice point-group symmetrization | [Mirror](../Nematic/Mirror.lean) · [PointGroup](../Nematic/PointGroup.lean) | 5.2 |
| Autocorrelation certificates and integer walk moments | [Ledger](../Nematic/Ledger.lean) · [AutoCorrelation](../Nematic/AutoCorrelation.lean) · [Majorize](../Nematic/Majorize.lean) · [IntegerWalk](../Nematic/IntegerWalk.lean) · [BudgetNum](../Nematic/BudgetNum.lean) · [Prices](../Nematic/Prices.lean) · [FoldPrice](../Nematic/FoldPrice.lean) | 26.8 |
| Certified Fourier test polynomial and fluctuation budget | [FilterData](../Nematic/FilterData.lean) · [FilterSign](../Nematic/FilterSign.lean) · [FilterSums](../Nematic/FilterSums.lean) · [FilterCap](../Nematic/FilterCap.lean) · [FilterBound](../Nematic/FilterBound.lean) | 88.7 |
| Width-3 strip states and reset-completed transfer channel | [Blocks](../Nematic/Blocks.lean) · [Diagonal](../Nematic/Diagonal.lean) · [Hidden](../Nematic/Hidden.lean) · [Transfer](../Nematic/Transfer.lean) · [Channel](../Nematic/Channel.lean) · [Reset](../Nematic/Reset.lean) · [Completed](../Nematic/Completed.lean) · [EndPoints](../Nematic/EndPoints.lean) · [Chain](../Nematic/Chain.lean) · [Copies](../Nematic/Copies.lean) · [Rows](../Nematic/Rows.lean) | 37.2 |
| Orthogonal seam gates and six-bond gains | [SeamGate](../Nematic/SeamGate.lean) · [Seams](../Nematic/Seams.lean) · [Marginals](../Nematic/Marginals.lean) · [Sheet](../Nematic/Sheet.lean) · [Coupler](../Nematic/Coupler.lean) · [SixBonds](../Nematic/SixBonds.lean) · [Restrict](../Nematic/Restrict.lean) · [GateTotal](../Nematic/GateTotal.lean) · [Trial](../Nematic/Trial.lean) | 36.1 |
| Width-3 integer data and affine variational bound | [Tables](../Nematic/Tables.lean) · [StripData](../Nematic/StripData.lean) · [Receipts](../Nematic/Receipts.lean) · [GateEval](../Nematic/GateEval.lean) · [Witness](../Nematic/Witness.lean) | 171.8 |
| Commutator stationarity, word charges, and interval interpolation | [Products](../Nematic/Products.lean) · [Stationary](../Nematic/Stationary.lean) · [Letters](../Nematic/Letters.lean) · [Vocabulary](../Nematic/Vocabulary.lean) · [Eight](../Nematic/Eight.lean) · [Charges](../Nematic/Charges.lean) · [Interval](../Nematic/Interval.lean) | 34.8 |

## Lifting local integer certificates to the full Hilbert space

| Mathematical role | Modules | Sum of module seconds |
| --- | --- | ---: |
| Magnetic basis change and spin ladder operators | [Angular](../Nematic/Angular.lean) · [Ladder](../Nematic/Ladder.lean) · [ScalarOp](../Nematic/ScalarOp.lean) | 10.4 |
| Four-site actions and patch geometry | [Digits](../Nematic/Digits.lean) · [Responses](../Nematic/Responses.lean) · [Amplitudes](../Nematic/Amplitudes.lean) · [Tile](../Nematic/Tile.lean) · [TileLift](../Nematic/TileLift.lean) · [Deck](../Nematic/Deck.lean) · [Geometry](../Nematic/Geometry.lean) · [Shuffle](../Nematic/Shuffle.lean) · [TileFrame](../Nematic/TileFrame.lean) | 29.0 |
| Zero-magnetization simultaneous parity reduction | [Motion](../Nematic/Motion.lean) · [ZeroLevel](../Nematic/ZeroLevel.lean) · [TileSigns](../Nematic/TileSigns.lean) | 10.9 |
| Packed signed-radix Gram inner products and positivity | [GramKernel](../Nematic/GramKernel.lean) · [GramRegions](../Nematic/GramRegions.lean) · [OrbitKey](../Nematic/OrbitKey.lean) · [GramReverse](../Nematic/GramReverse.lean) · [GramRadix](../Nematic/GramRadix.lean) · [GramRecovery](../Nematic/GramRecovery.lean) · [GramCoeff](../Nematic/GramCoeff.lean) · [GramBounds](../Nematic/GramBounds.lean) · [GramPositive](../Nematic/GramPositive.lean) | 25.6 |
| Orbit coverage and full-space operator positivity | [OrbitCover](../Nematic/OrbitCover.lean) · [ParityAction](../Nematic/ParityAction.lean) · [ParityPositive](../Nematic/ParityPositive.lean) | 9.7 |
| Packed row reconstruction across parity sectors | [RectCode](../Nematic/RectCode.lean) · [OrbitPacking](../Nematic/OrbitPacking.lean) · [ScoreRows](../Nematic/ScoreRows.lean) · [ShortRow](../Nematic/ShortRow.lean) · [TailHead](../Nematic/TailHead.lean) · [FastRows](../Nematic/FastRows.lean) | 30.5 |

## Five local patches and final assembly

For each patch, modules are grouped in dependency order: four-site action tables
and spatial embedding (`Table`, `Patch`), parity-indexed integer Gram tables
(`Data`), orbit representatives and zero-magnetization coverage (`Atlas`,
`Cover`), row reconstruction (`Assemble`), Gram residual checks (`Check`), and
the resulting operator lower bound (`Bound`). Links labeled by digits under
`Data` and `Check` refer to the corresponding parity page index. Because the
`Data` files store large packed integer literals, read
[GramKernel](../Nematic/GramKernel.lean) and
[docs/Certificates.md](Certificates.md) first.

| Mathematical role | Modules | Sum of module seconds |
| --- | --- | ---: |
| Tail local action | [TableTailA](../Nematic/TableTailA.lean) · [TableTailB](../Nematic/TableTailB.lean) · [TableTailC](../Nematic/TableTailC.lean) · [PatchTail](../Nematic/PatchTail.lean) | 73.6 |
| Tail integer tables (`Data`) | [0](../Nematic/DataTailPage0.lean) · [1](../Nematic/DataTailPage1.lean) · [2](../Nematic/DataTailPage2.lean) · [3](../Nematic/DataTailPage3.lean) | 146.4 |
| Tail representatives and coverage | [AtlasTail](../Nematic/AtlasTail.lean) · [CoverTail](../Nematic/CoverTail.lean) | 26.7 |
| Tail row reconstruction | [AssembleTail0](../Nematic/AssembleTail0.lean) · [AssembleTail1](../Nematic/AssembleTail1.lean) · [AssembleTail2](../Nematic/AssembleTail2.lean) · [AssembleTail3](../Nematic/AssembleTail3.lean) · [AssembleTail4](../Nematic/AssembleTail4.lean) · [AssembleTail5](../Nematic/AssembleTail5.lean) | 479.1 |
| Tail Gram residual checks (`Check`) | [0](../Nematic/CheckTailPage0.lean) · [1](../Nematic/CheckTailPage1.lean) · [2](../Nematic/CheckTailPage2.lean) · [3](../Nematic/CheckTailPage3.lean) | 687.3 |
| Tail operator lower bound | [BoundTail](../Nematic/BoundTail.lean) | 7.4 |
| Square local action | [TableSquareA](../Nematic/TableSquareA.lean) · [TableSquareB](../Nematic/TableSquareB.lean) · [PatchSquare](../Nematic/PatchSquare.lean) | 30.4 |
| Square integer tables (`Data`) | [0](../Nematic/DataSquarePage0.lean) · [1](../Nematic/DataSquarePage1.lean) · [2](../Nematic/DataSquarePage2.lean) · [3](../Nematic/DataSquarePage3.lean) · [4](../Nematic/DataSquarePage4.lean) · [5](../Nematic/DataSquarePage5.lean) · [6](../Nematic/DataSquarePage6.lean) · [7](../Nematic/DataSquarePage7.lean) | 63.5 |
| Square representatives and coverage | [AtlasSquare](../Nematic/AtlasSquare.lean) · [CoverSquare](../Nematic/CoverSquare.lean) | 23.8 |
| Square row reconstruction | [AssembleSquare0](../Nematic/AssembleSquare0.lean) · [AssembleSquare1](../Nematic/AssembleSquare1.lean) · [AssembleSquare2](../Nematic/AssembleSquare2.lean) · [AssembleSquare3](../Nematic/AssembleSquare3.lean) | 748.2 |
| Square Gram residual checks (`Check`) | [0](../Nematic/CheckSquarePage0.lean) · [1](../Nematic/CheckSquarePage1.lean) · [2](../Nematic/CheckSquarePage2.lean) · [3](../Nematic/CheckSquarePage3.lean) · [4](../Nematic/CheckSquarePage4.lean) · [5](../Nematic/CheckSquarePage5.lean) · [6](../Nematic/CheckSquarePage6.lean) · [7](../Nematic/CheckSquarePage7.lean) | 393.3 |
| Square operator lower bound | [BoundSquare](../Nematic/BoundSquare.lean) | 3.5 |
| Fork local action | [TableFork](../Nematic/TableFork.lean) · [PatchFork](../Nematic/PatchFork.lean) | 28.2 |
| Fork integer tables (`Data`) | [0](../Nematic/DataForkPage0.lean) · [1](../Nematic/DataForkPage1.lean) · [2](../Nematic/DataForkPage2.lean) · [3](../Nematic/DataForkPage3.lean) · [4](../Nematic/DataForkPage4.lean) · [5](../Nematic/DataForkPage5.lean) · [6](../Nematic/DataForkPage6.lean) · [7](../Nematic/DataForkPage7.lean) | 86.2 |
| Fork representatives and coverage | [AtlasFork](../Nematic/AtlasFork.lean) · [CoverFork](../Nematic/CoverFork.lean) | 37.7 |
| Fork row reconstruction | [AssembleFork0](../Nematic/AssembleFork0.lean) · [AssembleFork1](../Nematic/AssembleFork1.lean) · [AssembleFork2](../Nematic/AssembleFork2.lean) | 261.5 |
| Fork Gram residual checks (`Check`) | [0](../Nematic/CheckForkPage0.lean) · [1](../Nematic/CheckForkPage1.lean) · [2](../Nematic/CheckForkPage2.lean) · [3](../Nematic/CheckForkPage3.lean) · [4](../Nematic/CheckForkPage4.lean) · [5](../Nematic/CheckForkPage5.lean) · [6](../Nematic/CheckForkPage6.lean) · [7](../Nematic/CheckForkPage7.lean) | 474.2 |
| Fork operator lower bound | [BoundFork](../Nematic/BoundFork.lean) | 4.9 |
| Rect local action | [TableRect](../Nematic/TableRect.lean) · [PatchRect](../Nematic/PatchRect.lean) | 20.3 |
| Rect integer tables (`Data`) | [0](../Nematic/DataRectPage0.lean) · [1](../Nematic/DataRectPage1.lean) · [2](../Nematic/DataRectPage2.lean) · [3](../Nematic/DataRectPage3.lean) · [4](../Nematic/DataRectPage4.lean) · [5](../Nematic/DataRectPage5.lean) · [6](../Nematic/DataRectPage6.lean) · [7](../Nematic/DataRectPage7.lean) | 3.9 |
| Rect representatives and coverage | [AtlasRect](../Nematic/AtlasRect.lean) · [CoverRect](../Nematic/CoverRect.lean) | 9.0 |
| Rect row reconstruction | [AssembleRect](../Nematic/AssembleRect.lean) | 18.7 |
| Rect Gram residual checks (`Check`) | [0](../Nematic/CheckRectPage0.lean) · [1](../Nematic/CheckRectPage1.lean) · [2](../Nematic/CheckRectPage2.lean) · [3](../Nematic/CheckRectPage3.lean) · [4](../Nematic/CheckRectPage4.lean) · [5](../Nematic/CheckRectPage5.lean) · [6](../Nematic/CheckRectPage6.lean) · [7](../Nematic/CheckRectPage7.lean) | 7.0 |
| Rect operator lower bound | [BoundRect](../Nematic/BoundRect.lean) | 3.5 |
| Star local action | [TableStar](../Nematic/TableStar.lean) · [PatchStar](../Nematic/PatchStar.lean) | 22.4 |
| Star integer tables (`Data`) | [0](../Nematic/DataStarPage0.lean) · [1](../Nematic/DataStarPage1.lean) · [2](../Nematic/DataStarPage2.lean) · [3](../Nematic/DataStarPage3.lean) | 1.7 |
| Star representatives and coverage | [AtlasStar](../Nematic/AtlasStar.lean) · [CoverStar](../Nematic/CoverStar.lean) | 7.2 |
| Star row reconstruction | [AssembleStar](../Nematic/AssembleStar.lean) | 12.7 |
| Star Gram residual checks (`Check`) | [0](../Nematic/CheckStarPage0.lean) · [1](../Nematic/CheckStarPage1.lean) · [2](../Nematic/CheckStarPage2.lean) · [3](../Nematic/CheckStarPage3.lean) | 3.4 |
| Star operator lower bound | [BoundStar](../Nematic/BoundStar.lean) | 2.9 |
| Charge totals and interval lower bound | [Collect](../Nematic/Collect.lean) · [Order](../Nematic/Order.lean) | 5.9 |

Finally, `Nematic.quantum_nematic` in [Solution.lean](../Solution.lean#L57)
combines `Tile.Patches.tensor_minimum` from [Order](../Nematic/Order.lean) with
the selection results from [Density](../Nematic/Density.lean) in the same state.
