# KeyAI ParityLab · Mathematical proofs

[Читать по-русски](READ_PROOFS_RU.md) · [Lean theorem index](formal/THEOREMS.md) · [Written proofs](proofs/README.md)

This edition collects **150 formally checked results** and **twelve mathematical notes** from KeyAI ParityLab. Each entry in the [Lean index](formal/THEOREMS.md) points to its exact statement and proof. For a result that can be read without Lean, start with [what a symmetric observation can distinguish](proofs/symmetry.md). It proves that if a measurement gives the same value on two inputs with opposite labels, every decoder using only that measurement succeeds on exactly half the inputs in each uniformly sampled pair.

| Topic | Start here |
| --- | --- |
| Coordinate observations and parity | [What the ordinate can tell us (Russian)](proofs/large-set-membership.md) · [Standard-curve theorem](formal/KeyaiFormal/OrbitSeven/OrderOnlyOrdinateStatement.lean) |
| Canonical scalar parity | [Which rational formulas are ruled out?](proofs/canonical-scalar-parity.md) · [Checked statements](formal/KeyaiFormal/OrbitSeven/CanonicalParityStatements.lean) |
| Elliptic interpolation on two disjoint sets | [Sharp minimum for finite and infinite rational point groups](proofs/opposite-triples.md#arbitrary-rational-point-groups) · [Lean classification](formal/KeyaiFormal/OrbitSeven/ArbitraryGroupMinimum.lean) · [Singular counterexample](formal/KeyaiFormal/OrbitSeven/SingularCounterexample.lean) |
| Finite groups, symmetries and information lost by an observation | [Symmetry and exceptional points](proofs/symmetry.md), [signs on a walk](proofs/sign-weights.md), [orbit-invariant functions](formal/KeyaiFormal/StatementsOrbitInv.lean) |
| Finite Fourier analysis | [Transfer bounds](proofs/fourier.md), [second moments](proofs/second-moments.md), [the zero fibre in multiplicative inversion](proofs/multiplicative-inversion.md) |
| Prime-order subgroups | [Exact minimum for two index-two cosets](proofs/opposite-triples.md#moving-the-poles-changes-the-minimum) · [Lean statement](formal/KeyaiFormal/OrbitSeven/PrimeStatements.lean) |
| Elliptic curves | [Separating opposite triples](proofs/opposite-triples.md), [divisors and fibres](proofs/curve-divisors.md), [point counts](proofs/cardinality.md) |
| Algebra and arithmetic | [Polynomial certificates](proofs/certificate-degree.md), [bounded Eisenstein fractions](proofs/eisenstein.md) |

## How much of the lab this covers

We examined the four research repository branch tips. The pinned research tree contained 109 named final statements in its formal audit. This collection publishes 73 of them, including the four orbit-invariance proofs in the first release. Three additional theorems formalize an earlier written observation about signs. The elliptic-curve series determines the pole minimum for each marked subgroup and how the answer depends on the ground field. On a smooth short curve with j=0 over an algebraically closed field of characteristic zero the two thresholds occur on two and six subgroups, respectively. Several notes contain multiple propositions. Counts of written notes, helper lemmas and externally linked results are separate. See [scope and evidence](proofs/COVERAGE.md) and the [related public sources](proofs/related-public-results.md).

## Recheck the proofs

From the repository root, use Lean via elan, Git and Python 3.12 or later. The first command inside `formal` downloads the pinned dependencies and their cache on a fresh machine.

```sh
cd formal
lake exe cache get
lake build
python3 -B check_axioms.py
```

The audit type-checks each named proof against the proposition in the [manifest](formal/proofs.json). It checks the proof's transitive axioms against `propext`, `Classical.choice` and `Quot.sound`. The original proofs-v1 [reader ZIP](https://github.com/KeyAIGit/keyai-parity-lab-public/releases/tag/proofs-v1) contains the written notes and Lean source files, with a SHA-256 checksum. The proof sources are readable as text.

The earlier [reproducible artifact identifier example](repro/README.md) remains part of the repository. The [ECDLP Lean Verification project](https://github.com/KeyAIGit/ecdlp-lean-verification) maintains a separate set of proofs and independent version history.

## Credits and license

KeyAI ParityLab used AI assistance to develop and check these materials. The original contributions in this edition are released under the [Apache License, Version 2.0](LICENSE). External dependencies and cited works retain their own terms. [Licensing scope](LICENSING.md)
