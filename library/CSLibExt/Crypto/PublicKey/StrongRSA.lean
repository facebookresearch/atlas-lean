/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

/-!
# The strong RSA assumption

A generator of groups of unknown order samples a finite abelian group and an element `g` of it.
In the strong RSA experiment an adversary answers with an element `x` and an integer `e` other
than `1` and `-1`, and wins when `x ^ e = g`. The strong RSA assumption says that every efficient
adversary family wins only with negligible probability. Unlike the RSA-inversion experiment
`rsaGame`, the adversary chooses the exponent.

## Main definitions

* `Cslib.Crypto.PublicKey.Assumptions.strongRSAGame`: the strong RSA experiment.
* `Cslib.Crypto.PublicKey.Assumptions.strongRSA`: the strong RSA assumption relative to a group
  generator, the proposition its characterization specifies.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§10.9, groups of unknown
  order and the strong RSA game, p. 420)][boneh2023graduate]
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions

/-- The Strong RSA experiment: sample a public group description and challenge, then test
the root and integer exponent chosen by the adversary. -/
noncomputable def strongRSAGame {I : Type*} (G : I → Type*) [∀ i, CommGroup (G i)]
    (gen : PMF ((i : I) × G i)) (A : (i : I) → G i → PMF (G i × ℤ)) : PMF Bool := by
  classical
  exact gen.bind fun challenge =>
    (A challenge.1 challenge.2).map fun answer =>
      decide (answer.2 ≠ 1 ∧ answer.2 ≠ -1 ∧ answer.1 ^ answer.2 = challenge.2)

/-- **Strong RSA assumption, relative to a group generator.** The wanted data is a predicate
characterized by negligible success probability for every efficient adversary family.

`I` consists of public group descriptions, and `G i` is the corresponding finite abelian group.
At security parameter `n`, `gen n` is the joint law of the description and challenge element
produced by the group-of-unknown-order sampler; no uniformity or cyclic-generator condition is
imposed. `Efficient` specifies probabilistic polynomial-time adversaries under the chosen public
encodings and group-operation interface. An adversary receives the security parameter, public
description and challenge, with no secret factorization or group order supplied as input.
Its `PMF` accounts for its internal randomness.

Success means returning `x : G i` and `e : ℤ` with `e ≠ 1`, `e ≠ -1`, and `x ^ e = g`.
In contrast to `rsaGame`, the adversary chooses the exponent. Integer powers include negative
exponents, and the stated exclusions permit zero. Negligibility is superpolynomial decay in
the security parameter. This specifies the assumption; it does not assert that an arbitrary
generator satisfies it.

Sources: N. Barić and B. Pfitzmann, "Collision-Free Accumulators and Fail-Stop Signature
Schemes Without Trees", EUROCRYPT 1997, LNCS 1233; D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*, version 0.6, 2023. -/
def strongRSA {I : Type*} (G : I → Type*) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (gen : ℕ → PMF ((i : I) × G i))
    (Efficient : ((n : ℕ) → (i : I) → G i → PMF (G i × ℤ)) → Prop) :
    { assumption : Prop // assumption ↔
      ∀ A : (n : ℕ) → (i : I) → G i → PMF (G i × ℤ), Efficient A →
        Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
          (fun n => Cslib.Crypto.Framework.winProb (strongRSAGame G (gen n) (A n))) } :=
  ⟨_, have _ : ∀ i, Finite (G i) := inferInstance; Iff.rfl⟩

end Cslib.Crypto.PublicKey.Assumptions

end
