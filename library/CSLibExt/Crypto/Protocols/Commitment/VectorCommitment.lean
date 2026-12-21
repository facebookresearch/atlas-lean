/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage

/-!
# Vector commitments and the position-binding game

A **vector commitment scheme** for vectors `T : Fin n → X` of a fixed length `n` adapts the
deterministic syntax of Boneh and Shoup's authenticated data structure scheme `D = (H, P, V)`
over `(Xⁿ, Y)` (Definition 8.3), with correctness kept separate and efficiency not modelled:
`commit` computes the commitment `H(T)`, `prove T i` computes a proof that position `i` of `T`
holds `T i`, and `verify i x c π` checks the claim that position `i` of the vector committed in
`c` holds `x`. All three are deterministic. The source's prover takes the claimed entry as an
argument in general; the honest correctness call proves the entry `T i`, so `prove` takes only
`T` and `i`.

* `VectorCommitmentScheme`, `VectorCommitmentScheme.Correct`: the syntax and the correctness
  requirement of Definition 8.3 (every honest proof verifies against the honest commitment).
* `PositionBindingAdversary`, `PositionBindingWin`, `positionBindingGame`,
  `positionBindingAdvantage`: a keyed analogue of Attack Game 8.2, for a keyed family
  `S : K → VectorCommitmentScheme`
  with key generation `gen`. A key `k ← gen` is published; the adversary outputs a commitment
  `c`, a position `i` and two pairs `(x, π)` and `(x', π')`, and wins when both pairs verify at
  position `i` against `c` and `x ≠ x'`. For a constant family the advantage is the source's
  `ADSadv[A, D]`; for vector
  commitments this property is called *position binding*. Definition 8.4 (security: negligible
  advantage for every efficient adversary) is not restated.

As in `CSLibExt.Crypto.Protocols.Commitment.Binding`, the adversary carries its coins as an
arbitrary distribution and is otherwise a deterministic function of the key and its coins, and
neither the algorithms nor the adversary are required to be efficient. The source's scheme has no
key; a key here models public parameters such as the key of a hash function, and an unkeyed
scheme is the constant family.

`CSLibExt.Crypto.Protocols.Commitment.MerkleVectorCommitment` instantiates the interface with
Merkle trees and bounds their position-binding advantage by a collision-finding advantage.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 8.9.1: Definition 8.3, Attack Game 8.2 and Definition 8.4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment

open Cslib.Crypto.Framework

/-- A **vector commitment scheme** for vectors of `n` entries in `X`, with commitments in `C`
and position proofs in `P`: the deterministic syntax adapted from Boneh and Shoup,
Definition 8.3. Correctness is the separate `VectorCommitmentScheme.Correct`; the efficiency
of the three algorithms is not modelled. -/
structure VectorCommitmentScheme (n : ℕ) (X C P : Type*) where
  /-- The commitment `H(T)` to a vector `T`. -/
  commit : (Fin n → X) → C
  /-- The proof that position `i` of `T` holds `T i`. -/
  prove : (Fin n → X) → Fin n → P
  /-- The verifier: does the proof show that position `i` of the vector committed in `c` holds
  `x`? -/
  verify : Fin n → X → C → P → Bool

/-- **Correctness** (Boneh and Shoup, Definition 8.3): for every vector `T` and every position
`i`, the honest proof for position `i` verifies the entry `T i` against the commitment to `T`. -/
def VectorCommitmentScheme.Correct {n : ℕ} {X C P : Type*}
    (S : VectorCommitmentScheme n X C P) : Prop :=
  ∀ (T : Fin n → X) (i : Fin n), S.verify i (T i) (S.commit T) (S.prove T i) = true

/-- A position-binding adversary against a keyed family of vector commitment schemes with keys in
`K` (keyed analogue of Boneh and Shoup, Attack Game 8.2): with coins `r ← coins`, from the
key it outputs a
commitment, a position and two entry-proof pairs. -/
structure PositionBindingAdversary (K : Type*) (n : ℕ) (X C P R : Type*) where
  /-- The distribution of the adversary's random coins. -/
  coins : PMF R
  /-- The adversary, as a function of the key and its coins. -/
  run : K → R → C × Fin n × (X × P) × (X × P)

/-- The adversary wins against the scheme `S` on output `(c, i, (x, π), (x', π'))` when both pairs
verify at position `i` against `c` and `x ≠ x'`. -/
def PositionBindingWin {n : ℕ} {X C P : Type*} (S : VectorCommitmentScheme n X C P)
    (out : C × Fin n × (X × P) × (X × P)) : Prop :=
  S.verify out.2.1 out.2.2.1.1 out.1 out.2.2.1.2 = true ∧
    S.verify out.2.1 out.2.2.2.1 out.1 out.2.2.2.2 = true ∧ out.2.2.1.1 ≠ out.2.2.2.1

instance {n : ℕ} {X C P : Type*} [DecidableEq X] (S : VectorCommitmentScheme n X C P)
    (out : C × Fin n × (X × P) × (X × P)) : Decidable (PositionBindingWin S out) := by
  unfold PositionBindingWin; infer_instance

/-- **The position-binding experiment** (keyed analogue of Boneh and Shoup, Attack Game 8.2)
for the keyed family
`S` with key generation `gen`: `k ← gen`, `r ← A.coins`, and the experiment outputs `1` when
`A.run k r` opens one position of one commitment of `S k` to two different entries. -/
noncomputable def positionBindingGame {K : Type*} {n : ℕ} {X C P R : Type*} [DecidableEq X]
    (gen : PMF K) (S : K → VectorCommitmentScheme n X C P)
    (A : PositionBindingAdversary K n X C P R) : PMF Bool :=
  gen.bind fun k => A.coins.map fun r => decide (PositionBindingWin (S k) (A.run k r))

/-- The position-binding advantage, the keyed analogue of Boneh and Shoup's `ADSadv[A, D]`: the
success probability in
`positionBindingGame`. -/
noncomputable def positionBindingAdvantage {K : Type*} {n : ℕ} {X C P R : Type*}
    [DecidableEq X] (gen : PMF K) (S : K → VectorCommitmentScheme n X C P)
    (A : PositionBindingAdversary K n X C P R) : ℝ :=
  winProb (positionBindingGame gen S A)

end Cslib.Crypto.Protocols.Commitment
