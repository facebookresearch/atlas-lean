/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.Denotational
public import CSLibExt.Languages.IMP.Hoare
public import Mathlib.Basic.Rel

@[expose] public section

namespace Cslib.IMP

/-- Forward and backward characterizations of partial correctness: the strongest
postcondition of `P` for `c`, the relational image of `P` under `Denote c`, entails `Q` iff
`{P} c {Q}` is valid, which holds iff `P` entails `wlp c Q`. Moreover, this image is itself
a valid postcondition and entails every valid postcondition for `P` and `c`. Entailment is
inclusion of the corresponding sets of states.
By `Denote.iff_bigStep`, the image concerns terminating final states, not intermediate
configurations of a diverging run. Neither validity nor `wlp` asserts termination.

Source: Frank Pfenning, *Weakest Preconditions and Strongest Postconditions*,
CMU 15-414, lecture 11 (2022), §§2–3 and 5–6. -/
theorem_wanted valid_iff_sp_wlp (c : Cmd) (P Q : Assertion) :
    (Assertion.Entails
        (fun t => t ∈ SetRel.image {pair : State × State | Denote c pair.1 pair.2} {s | P s})
        Q ↔ Valid P c Q) ∧
      (Valid P c Q ↔ P.Entails (wlp c Q)) ∧
      Valid P c
        (fun t => t ∈ SetRel.image {pair : State × State | Denote c pair.1 pair.2} {s | P s}) ∧
      (∀ Q' : Assertion, Valid P c Q' →
        Assertion.Entails
          (fun t => t ∈ SetRel.image {pair : State × State | Denote c pair.1 pair.2} {s | P s})
          Q')

end Cslib.IMP

end
