# KeyAI ParityLab · Orbit invariants

KeyAI ParityLab studies which mathematical representations preserve distinctions between elements of finite groups. This first public release candidate contains four formally proved results about invariant functions and a small replay utility from the lab. The results are standard facts about finite groups. The contribution here is a reproducible Lean formalization.

## A worked example

Multiplying by 5 modulo 13 sends 1 to 5, then to 12, then to 8, then back to 1. If a measurement is unchanged by that multiplication, it assigns the same value to all four inputs. The twelve nonzero residues split into three such orbits. Multiplication by 2 has a single orbit of length twelve, so any measurement invariant under that action is constant on the nonzero residues.

## What Lean checks

For a prime $n$ and a unit $u$ modulo $n$, write $d$ for the order of $u$.

| Declaration | Statement |
| --- | --- |
| `InvariantCharSpan` | A complex-valued function on the units modulo $n$ is invariant under multiplication by $u$ exactly when it belongs to the span of the multiplicative characters that take value one at $u$. |
| `MulCharTrivialIff` | A multiplicative character takes value one at $u$ exactly when its order divides $(n-1)/d$. |
| `InvariantConstOfFull` | If $d=n-1$, every invariant function on the units is constant, for any type of output. |
| `InvariantFibreCard` | In an additive group of prime order $n$, a function invariant under multiplication by $u$ takes the same value on at least $d$ points in the fibre of each nonzero point. |

Read the [statements](formal/KeyaiFormal/StatementsOrbitInv.lean) and [proofs](formal/KeyaiFormal/ProofsOrbitInv.lean). The four statements concern orbit structure. The complexity of computing a scalar bit from an elliptic-curve point remains a separate question.

## Reproduce the checks

Use Lean 4.31.0 through elan, Git, and Python 3.12 or later. On a fresh checkout, from the directory containing this README, run

```sh
python3 -B -m unittest discover -s repro -p test_ids.py -v
cd formal
lake exe cache get
lake build
python3 -B check_axioms.py
```

Lake uses the committed dependency revisions. The first setup downloads Mathlib dependencies and their build cache. The last command type-checks the four proofs against the stated propositions and inspects the axioms of each proof and its dependencies. The allowed set is `propext`, `Classical.choice`, and `Quot.sound`.

The [artifact replay example](repro/README.md) documents the serializer, a public test vector, and how to verify the hash independently.

## Project context

This release contains selected ParityLab materials with AI-assisted development and verification. The related public [ECDLP Lean Verification](https://github.com/KeyAIGit/ecdlp-lean-verification) project has its own repository and history. The ParityLab sources in this package have no project-wide license declaration. Mathlib and its dependencies retain their respective licenses.
