# Index of Lean theorems

The links below lead to the exact propositions, including their quantifiers and assumptions, and the declarations that prove them. The audit checks each proof against the named proposition and reports its transitive axioms. Auxiliary lemmas are part of the proof sources but are not counted as additional research results.

The Fourier transfer bounds assume explicit cancellation estimates. The abstract generic-group lower bounds apply with the observation interface specified in their statements. The results on group coordinates distinguish properties on the punctured group from properties at its identity. These distinctions matter when interpreting a theorem outside its formal setting.

The source derives from the ParityLab formal tree. The edition preserves declaration names and proof terms for the included results. It omits experimental interfaces and internal workflow commentary. Parts of the symmetry, character-transfer, slope-cocycle, window and majority-vote developments incorporate earlier project working proofs. The accepted propositions document mathematical correctness within Lean; claims of independent novelty or real-world cryptographic efficacy require separate evidence.

## Canonical scalar parity on an odd-order subgroup

The exact bit at the identity is imposed through its local-ring residue. The results give lower bounds for rational field degree, expression depth and the number of successes, including a separate result for decisions based on rational equality tests. The numerical specialization assumes the public generator order given in SEC 2. [Types](KeyaiFormal/OrbitSeven/CanonicalParityStatements.lean) · [Bit values](KeyaiFormal/OrbitSeven/CanonicalBitEncoding.lean) · [Full distribution](KeyaiFormal/OrbitSeven/StandardAgreementThreshold.lean) · [Russian explanation](../proofs/canonical-scalar-parity.md)

## Coordinate observations and agreement

The literal short-curve theorem gives a strict upper bound on agreement for every Boolean function of the ordinate. Both denominators and all domain parameter hypotheses are explicit. The interval, rectangle and multiplicative-class Fourier theorems have explicit mixed-moment hypotheses. The written note supplies those hypotheses from published curve theorems. [Standard curve](KeyaiFormal/OrbitSeven/OrderOnlyOrdinateStatement.lean) · [Cubic symmetry](KeyaiFormal/OrbitSeven/CubicOrdinateStatements.lean) · [Reflection and partitions](KeyaiFormal/OrbitSeven/LargeSetStatements.lean) · [Intervals](KeyaiFormal/OrbitSeven/IntervalDiscrepancyStatements.lean) · [Coset classes](KeyaiFormal/OrbitSeven/CyclicClassFourierStatement.lean) · [Three-class score](KeyaiFormal/OrbitSeven/TernaryClassStatement.lean) · [Russian explanation](../proofs/large-set-membership.md)

For contiguous windows, the coordinate representative, bit offsets, arbitrary joint decision, full and punctured baselines are explicit. The analytic mixed-moment estimate is a hypothesis. The extension to arbitrary binary tables uses normalized two-dimensional Fourier coefficients and a repeated-block transform. [Exact 32-bit window statement](KeyaiFormal/OrbitSeven/WindowPairStatements.lean) · [Single window](KeyaiFormal/OrbitSeven/SingleWindowAgreement.lean) · [Normalized block transform](KeyaiFormal/OrbitSeven/BlockFourierStretch.lean) · [Two-dimensional Boolean mass](KeyaiFormal/OrbitSeven/BivariateBooleanMass.lean)

## Identities for signs of least nonnegative residues under a cubic unit

| Proposition | Proof |
| --- | --- |
| [CarrySum](KeyaiFormal/Statements.lean#L15) | [carrySum](KeyaiFormal/ProofsF1.lean#L52) |
| [CarrySign](KeyaiFormal/Statements.lean#L21) | [carrySign](KeyaiFormal/ProofsF1.lean#L81) |
| [JEven](KeyaiFormal/Statements.lean#L26) | [jEven](KeyaiFormal/ProofsF1.lean#L96) |
| [GOdd](KeyaiFormal/Statements.lean#L30) | [gOdd](KeyaiFormal/ProofsF1.lean#L110) |
| [GInvariant](KeyaiFormal/Statements.lean#L34) | [gInvariant](KeyaiFormal/ProofsF1.lean#L118) |
| [JOrbitProduct](KeyaiFormal/Statements.lean#L38) | [jOrbitProduct](KeyaiFormal/ProofsF1.lean#L129) |

## Balance of a sign product on cubic-unit orbits

| Proposition | Proof |
| --- | --- |
| [JBalance](KeyaiFormal/Statements.lean#L42) | [jBalance](KeyaiFormal/ProofsF2.lean#L62) |

## Counting agreement after multiplication by a nonzero sign

| Proposition | Proof |
| --- | --- |
| [Relabel](KeyaiFormal/Statements.lean#L49) | [relabel](KeyaiFormal/ProofsF3F4a.lean#L9) |

## Magnitude of the discrete Fourier transform of alternating signs

| Proposition | Proof |
| --- | --- |
| [SigmaHatClosedForm](KeyaiFormal/StatementsF5.lean#L13) | [sigmaHatClosedForm](KeyaiFormal/ProofsF5a.lean#L9) |

## Fourier mass outside a window in an odd cyclic group

| Proposition | Proof |
| --- | --- |
| [SigmaTail](KeyaiFormal/StatementsF5.lean#L17) | [sigmaTail](KeyaiFormal/ProofsF5b.lean#L164) |

## Normalized discrete Fourier transform and concentration of a sign product

| Proposition | Proof |
| --- | --- |
| [JConcentration](KeyaiFormal/StatementsC44.lean#L28) | [jConcentration](KeyaiFormal/ProofsC44.lean#L327) |

## Norm divisibility and exclusion of zero in a finite frequency set

| Proposition | Proof |
| --- | --- |
| [NormLemma](KeyaiFormal/StatementsC44d.lean#L7) | [normLemma](KeyaiFormal/ProofsC44d.lean#L9) |
| [ZeroNotInGammaJ](KeyaiFormal/StatementsC44d.lean#L12) | [zeroNotInGammaJ](KeyaiFormal/ProofsC44d.lean#L28) |

## Harmonic upper bounds for the finite Fourier spectrum

| Proposition | Proof |
| --- | --- |
| [L1lowBound](KeyaiFormal/StatementsC44L.lean#L9) | [l1lowBound](KeyaiFormal/ProofsC44L.lean#L108) |
| [JConcentrationExplicit](KeyaiFormal/StatementsC44L.lean#L13) | [jConcentrationExplicit](KeyaiFormal/ProofsC44L.lean#L123) |

## Bounds on the average of a product of signs in a prime residue field

| Proposition | Proof |
| --- | --- |
| [JBalanceBound](KeyaiFormal/StatementsC44B.lean#L7) | [jBalanceBound](KeyaiFormal/ProofsC44B.lean#L11) |

## Finite character-sum bounds under explicit cancellation hypotheses

| Proposition | Proof |
| --- | --- |
| [WeilTransfer](KeyaiFormal/StatementsWT.lean#L15) | [weilTransfer](KeyaiFormal/ProofsWT.lean#L26) |
| [WeilTransferLsb](KeyaiFormal/StatementsWT.lean#L23) | [weilTransferLsb](KeyaiFormal/ProofsWT.lean#L125) |

## Vanishing correlations of even and odd functions, including coordinate symmetry

| Proposition | Proof |
| --- | --- |
| [ParityMismatchZero](KeyaiFormal/StatementsK.lean#L14) | [parityMismatchZero](KeyaiFormal/ProofsK.lean#L51) |
| [EvenFeatureZero](KeyaiFormal/StatementsK.lean#L19) | [evenFeatureZero](KeyaiFormal/ProofsK.lean#L147) |
| [OddFeatureZero](KeyaiFormal/StatementsK.lean#L28) | [oddFeatureZero](KeyaiFormal/ProofsK.lean#L162) |
| [XOnlyZero](KeyaiFormal/StatementsK.lean#L36) | [xOnlyZero](KeyaiFormal/ProofsK.lean#L182) |

## Fourier transfer estimates, conditional on the stated bounds on twisted sums

| Proposition | Proof |
| --- | --- |
| [CharTransfer](KeyaiFormal/StatementsCT.lean#L10) | [charTransfer](KeyaiFormal/ProofsCT.lean#L14) |
| [L1JBound](KeyaiFormal/StatementsCT.lean#L15) | [l1JBound](KeyaiFormal/ProofsCT.lean#L98) |
| [L1GBound](KeyaiFormal/StatementsCT.lean#L19) | [l1GBound](KeyaiFormal/ProofsCT.lean#L109) |
| [WeilTransferLsbJ](KeyaiFormal/StatementsCT.lean#L23) | [weilTransferLsbJ](KeyaiFormal/ProofsCT.lean#L162) |
| [WeilTransferLsbG](KeyaiFormal/StatementsCT.lean#L30) | [weilTransferLsbG](KeyaiFormal/ProofsCT.lean#L193) |

## The elliptic-curve slope cocycle and its coboundary on a finite group

| Proposition | Proof |
| --- | --- |
| [SlopeCocycle](KeyaiFormal/StatementsZeta.lean#L17) | [slopeCocycleLaw](KeyaiFormal/ProofsZeta.lean#L413) |
| [ZetaCoboundary](KeyaiFormal/StatementsZeta.lean#L24) | [zetaCoboundary](KeyaiFormal/ProofsZeta.lean#L417) |
| [ZetaLsbTransfer](KeyaiFormal/ZetaTransfer.lean#L10) | [zetaLsbTransfer](KeyaiFormal/ZetaTransfer.lean#L29) |

## A correlation bound for approximation by a finite trigonometric sum

| Proposition | Proof |
| --- | --- |
| [HeavyCore](KeyaiFormal/StatementsC44H.lean#L10) | [heavyCore](KeyaiFormal/ProofsC44H.lean#L13) |

## Cardinality bounds for frequency sets from lattice arguments and Parseval

| Proposition | Proof |
| --- | --- |
| [GammaJCard](KeyaiFormal/StatementsC44R.lean#L8) | [gammaJCard](KeyaiFormal/ProofsC44R.lean#L15) |
| [HeavySetSmall](KeyaiFormal/StatementsC44R.lean#L13) | [heavySetSmall](KeyaiFormal/ProofsC44R.lean#L62) |

## Relabelling signs with exceptional inputs and comparing square roots over a field

| Proposition | Proof |
| --- | --- |
| [RelabelDefect](KeyaiFormal/StatementsC37.lean#L13) | [relabelDefect](KeyaiFormal/ProofsC37.lean#L42) |
| [SqrtBranch](KeyaiFormal/StatementsC37.lean#L30) | [sqrtBranch](KeyaiFormal/ProofsC37.lean#L91) |

## Symmetric windows on cyclic groups and bounds on reflected finite sums

| Proposition | Proof |
| --- | --- |
| [WindowShape](KeyaiFormal/StatementsW.lean#L14) | [windowShape](KeyaiFormal/ProofsW.lean#L204) |
| [WindowLaw](KeyaiFormal/StatementsW.lean#L22) | [windowLaw](KeyaiFormal/ProofsW.lean#L209) |
| [WindowRefined](KeyaiFormal/StatementsW.lean#L34) | [windowRefined](KeyaiFormal/ProofsW.lean#L256) |
| [WindowX](KeyaiFormal/StatementsW.lean#L40) | [windowX](KeyaiFormal/ProofsW.lean#L299) |

## Hoeffding bounds for counts in finite products with independent uniform coordinates

| Proposition | Proof |
| --- | --- |
| [MajorityVote](KeyaiFormal/StatementsPB.lean#L7) | [majorityVote](KeyaiFormal/ProofsPB1.lean#L235) |

## Sawtooth identities and bounds for finite Fourier sums

| Proposition | Proof |
| --- | --- |
| [GSawtooth](KeyaiFormal/StatementsC44G.lean#L32) | [gSawtooth](KeyaiFormal/ProofsC44G1.lean#L331) |
| [L1G0Sharp](KeyaiFormal/StatementsC44G.lean#L36) | [l1G0Sharp](KeyaiFormal/ProofsC44G1.lean#L786) |
| [GammaGCard](KeyaiFormal/StatementsC44G.lean#L43) | [gammaGCard](KeyaiFormal/ProofsC44G1.lean#L605) |
| [ZeroNotInGammaG](KeyaiFormal/StatementsC44G.lean#L47) | [zeroNotInGammaG](KeyaiFormal/ProofsC44G1.lean#L575) |
| [LambdaGBound](KeyaiFormal/StatementsC44G.lean#L51) | [lambdaGBound](KeyaiFormal/ProofsC44G1.lean#L694) |
| [GApprox](KeyaiFormal/StatementsC44G.lean#L55) | [gApprox](KeyaiFormal/ProofsC44G1.lean#L521) |
| [GConcentration](KeyaiFormal/StatementsC44G.lean#L66) | [gConcentration](KeyaiFormal/ProofsC44G1.lean#L872) |

## Quantitative bounds for Fourier truncation of a finite sawtooth sum

| Proposition | Proof |
| --- | --- |
| [GApproxSharp](KeyaiFormal/StatementsC44G.lean#L60) | [gApproxSharp](KeyaiFormal/ProofsC44G2.lean#L1099) |
| [GTailLower](KeyaiFormal/StatementsC44G.lean#L74) | [gTailLower](KeyaiFormal/ProofsC44G2.lean#L1121) |

## Dilation of the discrete Fourier transform and a Parseval cardinality bound

| Proposition | Proof |
| --- | --- |
| [Dilation](KeyaiFormal/StatementsD531.lean#L7) | [dilation](KeyaiFormal/ProofsD531.lean#L11) |
| [HeavySetCard](KeyaiFormal/StatementsD531.lean#L10) | [heavySetCard](KeyaiFormal/ProofsD531.lean#L14) |

## Lower bounds for an abstract group model with equality up to roots of unity

| Proposition | Proof |
| --- | --- |
| [WViewGroup](KeyaiFormal/StatementsMu6.lean#L71) | [wViewGroup](KeyaiFormal/ProofsMu6.lean#L294) |
| [WBadSetCard](KeyaiFormal/StatementsMu6.lean#L76) | [wBadSetCard](KeyaiFormal/ProofsMu6.lean#L312) |
| [WGenericConstant](KeyaiFormal/StatementsMu6.lean#L80) | [wGenericConstant](KeyaiFormal/ProofsMu6.lean#L316) |
| [WGenericAgreement](KeyaiFormal/StatementsMu6.lean#L88) | [wGenericAgreement](KeyaiFormal/ProofsMu6.lean#L320) |
| [Mu6Card](KeyaiFormal/StatementsMu6.lean#L95) | [mu6Card](KeyaiFormal/ProofsMu6.lean#L324) |
| [Mu6Eq](KeyaiFormal/StatementsMu6.lean#L98) | [mu6Eq](KeyaiFormal/ProofsMu6.lean#L336) |
| [Mu6PredicateProb](KeyaiFormal/StatementsMu6.lean#L103) | [mu6PredicateProb](KeyaiFormal/ProofsMu6.lean#L357) |
| [Mu6DlogProb](KeyaiFormal/StatementsMu6.lean#L111) | [mu6DlogProb](KeyaiFormal/ProofsMu6.lean#L399) |
| [Mu6DlogSqrt](KeyaiFormal/StatementsMu6.lean#L116) | [mu6DlogSqrt](KeyaiFormal/ProofsMu6.lean#L419) |

## Eisenstein norms, fractions and reindexing finite sums

| Proposition | Proof |
| --- | --- |
| [SubstSum](KeyaiFormal/StatementsEisDilate.lean#L20) | [substSum](KeyaiFormal/ProofsEisDilate.lean#L39) |
| [EisActRed](KeyaiFormal/StatementsEisDilate.lean#L25) | [eisActRed](KeyaiFormal/ProofsEisDilate.lean#L45) |
| [EisActBij](KeyaiFormal/StatementsEisDilate.lean#L30) | [eisActBij](KeyaiFormal/ProofsEisDilate.lean#L49) |
| [TwoDilateSubst](KeyaiFormal/StatementsEisDilate.lean#L35) | [twoDilateSubst](KeyaiFormal/ProofsEisDilate.lean#L66) |
| [EisNormIdeal](KeyaiFormal/StatementsEisDilate.lean#L43) | [eisNormIdeal](KeyaiFormal/ProofsEisDilate.lean#L118) |
| [EisFracInj](KeyaiFormal/StatementsEisDilate.lean#L48) | [eisFracInj](KeyaiFormal/ProofsEisDilate.lean#L133) |

## Orbit-invariant functions and multiplicative characters

| Proposition | Proof |
| --- | --- |
| [InvariantCharSpan](KeyaiFormal/StatementsOrbitInv.lean#L13) | [invariantCharSpan](KeyaiFormal/ProofsOrbitInv.lean#L42) |
| [MulCharTrivialIff](KeyaiFormal/StatementsOrbitInv.lean#L22) | [mulCharTrivialIff](KeyaiFormal/ProofsOrbitInv.lean#L108) |
| [InvariantConstOfFull](KeyaiFormal/StatementsOrbitInv.lean#L28) | [invariantConstOfFull](KeyaiFormal/ProofsOrbitInv.lean#L136) |
| [InvariantFibreCard](KeyaiFormal/StatementsOrbitInv.lean#L35) | [invariantFibreCard](KeyaiFormal/ProofsOrbitInv.lean#L150) |

## Digit weights and support obstructions for cyclic convolution inverses

| Proposition | Proof |
| --- | --- |
| [BinWeightTop](KeyaiFormal/StatementsCPC.lean#L11) | [binWeightTop](KeyaiFormal/ProofsCPC.lean#L38) |
| [CyclicQuadInverseTop](KeyaiFormal/StatementsCPC.lean#L14) | [cyclicQuadInverseTop](KeyaiFormal/ProofsCPC.lean#L79) |
| [SliceInverseWeight](KeyaiFormal/StatementsCPC.lean#L21) | [sliceInverseWeight](KeyaiFormal/ProofsCPC.lean#L186) |

## Three results formalized for this edition

The preceding index covers the 73 historical declarations. The aggregate audit also checks three statements from an earlier written observation. All three are named in the [statement module](KeyaiFormal/StatementsSignWeights.lean) and proved in the [proof module](KeyaiFormal/SignWeights.lean).

- `KeyaiFormal.SignWeights.endpointWeight`
- `KeyaiFormal.SignWeights.closedWeight`
- `KeyaiFormal.SignWeights.incompatibleWeights`

## Pole orders and separation of opposite triples

| Exact statement | Lean proof |
| --- | --- |
| Odd rational functions of pole order at most six have the form y(αx+β) | [rational_odd_pole_le_six_iff](KeyaiFormal/OrbitSeven/OddPoleAtInfinity.lean) |
| Projection to the odd part preserves every upper bound on pole order | [oddPart_pole_bound](KeyaiFormal/OrbitSeven/OddProjection.lean) |
| A separator of pole order at most six forces a triple of collinear points to lie on a horizontal line | [separator_line_horizontal](KeyaiFormal/OrbitSeven/OddProjection.lean) |
| For three points with distinct abscissas on a nonhorizontal line, separation with pole bound d is possible exactly when each ordinate is nonzero and d ≥ 7 | [separator_exact_seven](KeyaiFormal/OrbitSeven/ExactSeven.lean) |

The two marked-point results have separate [statement types](KeyaiFormal/OrbitSeven/MarkedStatements.lean). For any point P of order seven the least pole order is three if P and 2P have the same ordinate, and seven otherwise. On a smooth short curve of nonzero j-invariant the least order is always seven. [Marked-point proof](KeyaiFormal/OrbitSeven/OrderSevenMinimum.lean) · [Nonzero j-invariant](KeyaiFormal/OrbitSeven/NonzeroJ.lean)

Over an algebraically closed field of characteristic zero, a smooth short curve with j=0 has exactly two subgroups with minimum three and six with minimum seven. The proof also counts all eight cyclic subgroups and all 49 points killed by seven. [Exact counts](KeyaiFormal/OrbitSeven/CountStatements.lean) · [Proof](KeyaiFormal/OrbitSeven/GeometricCounts.lean)

The threshold is invariant under changing generators and under extending scalars for an already rational marked point. It is always seven over an ordered field. For a short smooth j=0 curve, the count over the ground field is the number of primitive cube roots passing the simultaneous cube and square tests. [Statement types](KeyaiFormal/OrbitSeven/FieldStatements.lean) · [Change of marking](KeyaiFormal/OrbitSeven/GeneratorInvariant.lean) · [Base change](KeyaiFormal/OrbitSeven/MarkedExtension.lean) · [Ordered fields](KeyaiFormal/OrbitSeven/FieldOfDefinition.lean) · [Rationally generated lines](KeyaiFormal/OrbitSeven/RationalLines.lean)

The finite paired-interpolation theorem identifies the exact bound for any finite collection with distinct abscissas and nonzero ordinates. The norm-filtration theorem identifies the pole bound on every affine section with the degree bound on its norm. With poles allowed anywhere, the minimum function-field degree on the original order-seven marking is exactly three. [Statement types](KeyaiFormal/OrbitSeven/InterpolationStatements.lean) · [Paired interpolation](KeyaiFormal/OrbitSeven/PairedInterpolation.lean) · [Norm filtration](KeyaiFormal/OrbitSeven/WeightedPole.lean) · [Free-pole theorem](KeyaiFormal/OrbitSeven/FreePoleMinimum.lean)

For every prime q≥5, separating the two index-two multiplicative cosets of indices on a marked cyclic subgroup has minimum rational-map degree (q−1)/2 with unrestricted poles. The two bounds use the same function-field invariant. [Statement](KeyaiFormal/OrbitSeven/PrimeStatements.lean) · [Proof](KeyaiFormal/OrbitSeven/PrimeCosetMinimum.lean)

For two disjoint nonempty sets of m distinct affine points whose sums are both the identity, the minimum map degree is exactly m. The result applies to any two distinct cosets of any nontrivial multiplicative subgroup of a prime field. A finite rational fibre gives the general lower bound. For the index-two case there is also a sharp result counting affine poles with multiplicity among functions regular at O. [Statements](KeyaiFormal/OrbitSeven/FibreStatements.lean) · [Balanced sets and arbitrary cosets](KeyaiFormal/OrbitSeven/BalancedFibres.lean) · [Pole length](KeyaiFormal/OrbitSeven/PoleLengthMinimum.lean)

The four coordinate-level types and their hypotheses are in [Statements.lean](KeyaiFormal/OrbitSeven/Statements.lean). The [mathematical note](../proofs/opposite-triples.md) explains why the position of the pole matters.

### Arbitrary paired labels

The two interpolating polynomials for the even and odd parts determine the least allowed order at infinity. Their degrees carry weights two and two with a shift of three for the odd part. At a point fixed by negation the labels must agree. [Statement](KeyaiFormal/OrbitSeven/TwoSidedStatements.lean) · [Proof](KeyaiFormal/OrbitSeven/TwoSidedInterpolation.lean)

### Equal group sums and a uniform upper bound

For two disjoint nonempty reduced affine rational point sets of size m on a characteristic-zero short elliptic curve, equality of the sums of the points implies that the smallest separator degree is m. When E(K) is infinite, arbitrary such sets can be separated in degree at most m+1. [Precise statement types](KeyaiFormal/OrbitSeven/EqualSumStatements.lean) · [Minimum](KeyaiFormal/OrbitSeven/EqualSumMinimum.lean) · [Extension argument](KeyaiFormal/OrbitSeven/UnequalSumUpper.lean)

### Sharp affine pole length

For functions regular at O the minimum affine pole length equals m or m+1 according to equality of the sums, assuming E(K) infinite. Equal sums admit the same witness for exact field degree and affine pole length. The cuspidal cubic illustrates the smoothness boundary for the field-degree converse. [Exact types](KeyaiFormal/OrbitSeven/PolarStatements.lean) · [Full proof](KeyaiFormal/OrbitSeven/PolarLengthClassification.lean) · [Cusp](KeyaiFormal/OrbitSeven/SingularCounterexample.lean)

The dichotomy also applies to finite rational point groups of size greater than 4m+2. At distinct smooth rational affine points over any field, the jet algebra of orders rᵢ has dimension Σrᵢ. [Exact statement types](KeyaiFormal/OrbitSeven/FiniteAndJetStatements.lean)

### Field degree on normal models and weighted divisors

For an integrally closed affine coordinate ring and an infinite group of rational points, unrestricted minimum field degree is m or m+1 according to the group sums. The weighted principal divisor criterion is also formalized for disjoint nonzero rational point supports, with full numerator and denominator ideals and a unit at infinity. [Statement types](KeyaiFormal/OrbitSeven/NormalAndWeightedStatements.lean) · [Field proof](KeyaiFormal/OrbitSeven/NormalFieldDichotomy.lean) · [Weighted proof](KeyaiFormal/OrbitSeven/WeightedProjective.lean)

Supporting lemmas for the smooth-model specialization give a quadratic presentation of every function, squarefreeness of the cubic under the discriminant condition, and polynomial coefficients for a quadratic element and its conjugate when both are integral. See `coefficients_of_integral_conjugates` in [quadratic normality](KeyaiFormal/OrbitSeven/QuadraticNormality.lean) and the [fraction presentation](KeyaiFormal/OrbitSeven/QuadraticFractions.lean).

For smooth short curves, integral closedness is derived from the discriminant condition. The unrestricted field-degree dichotomy now requires only smoothness, characteristic zero and an infinite rational point group, in addition to the hypotheses on the marked sets. [Exact type](KeyaiFormal/OrbitSeven/SmoothFieldStatements.lean) · [Specialization](KeyaiFormal/OrbitSeven/SmoothFieldDichotomy.lean) · [Normality](KeyaiFormal/OrbitSeven/SmoothAffineNormality.lean)

### Arbitrary rational point groups

For the marked affine sets of size m the minimum affine pole length is m or m+1, according to equality of group sums. On the smooth short curve the same formula holds for unrestricted field degree, and a single function realizes both minima. The extension may repeat a mark or use O. This removes the cardinality hypotheses from the earlier versions. [Closed statement types](KeyaiFormal/OrbitSeven/ArbitraryGroupStatements.lean) · [Three proofs](KeyaiFormal/OrbitSeven/ArbitraryGroupMinimum.lean)

The explicit degree-two function for (0,±4) on y²=x³+16 is checked in the [rational example](KeyaiFormal/OrbitSeven/RationalThreeExample.lean). On a smooth short curve, a nonconstant function with rational affine pole support has field degree equal to the greater of the affine zero and pole lengths. [Exact types](KeyaiFormal/OrbitSeven/ResidualExamples.lean) · [Proof of the degree identity](KeyaiFormal/OrbitSeven/SplitFibreDegree.lean)
