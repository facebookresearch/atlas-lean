/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Colons of a primary ideal

Let `Q` be a `P`-primary ideal of a commutative ring `A`: the colon `(Q : x)`
is `A` for `x ∈ Q`, is `P`-primary for `x ∉ Q`, and equals `Q` for `x ∉ P`.

Source: D. Abramovich, *Primary decompositions*, MA 252 notes, slide 6,
lemma on colon ideals.
https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch4.pdf
-/

@[expose] public noncomputable section

namespace WantedExt.RingTheory.PrimaryIdealColon

universe u

variable (A : Type u) [CommRing A]

/-- Colons of a primary ideal: let `Q` be a `P`-primary ideal of a commutative ring `A`
(`Q.IsPrimary` with `Q.radical = P`). For `x ∈ Q` the colon `Q.colon {x}` is `⊤`;
for `x ∉ Q` it is primary with radical `P`; for `x ∉ P` it equals `Q`.
Source: D. Abramovich, *Primary decompositions*, MA 252 notes, slide 6,
lemma on colon ideals.
https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch4.pdf -/
public theorem_wanted colon_of_primary
    (Q P : Ideal A) (hQ : Q.IsPrimary) (hrad : Q.radical = P) (x : A) :
    (x ∈ Q → Q.colon {x} = ⊤)
      ∧ (x ∉ Q → (Q.colon {x}).IsPrimary ∧ (Q.colon {x}).radical = P)
      ∧ (x ∉ P → Q.colon {x} = Q)

end WantedExt.RingTheory.PrimaryIdealColon
