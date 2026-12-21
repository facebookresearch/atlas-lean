/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Hoare.RecursionRuleSoundness

@[expose] public section

set_option autoImplicit false

namespace Cslib.RecursiveHoare

universe u v

/-- **Hoare logic for one recursive procedure is sound, and complete for semantic assertions.**
For commands with one parameterless procedure whose body is `body`, and the calculus
`Derivable` with Nipkow's consequence rule, which handles adaptation to auxiliary values:

* every triple derivable in the empty context is valid, for every type `Aux` of auxiliary
  values (soundness);
* every valid triple whose assertions take auxiliary values in the state type `State` is
  derivable in the empty context (completeness for semantic assertions).

Validity is partial correctness for terminating big-step executions, and assertions are
arbitrary predicates of an auxiliary value and a state. Atomic actions may have arbitrary
sets of successor states, so the result holds for unbounded nondeterminism.

Source: T. Nipkow, "Hoare logics for recursive procedures and unbounded nondeterminism",
Computer Science Logic (CSL 2002), LNCS 2471, Springer, 2002, pp. 103–119, Section 3: the
soundness theorem, proved by induction on the call depth, and the completeness theorem,
proved through the most general triple and the MGT-lemma; read in the author's copy,
https://www21.in.tum.de/~nipkow/pubs/csl02.pdf, pp. 5–7. -/
theorem_wanted derivable_sound_and_complete {State : Type u} (body : Cmd State) :
    (∀ {Aux : Type v} (P Q : Assertion Aux State) (c : Cmd State),
      Derivable body ∅ ⟨P, c, Q⟩ → Valid body ⟨P, c, Q⟩) ∧
    ∀ (P Q : Assertion State State) (c : Cmd State),
      Valid body ⟨P, c, Q⟩ → Derivable body ∅ ⟨P, c, Q⟩

end Cslib.RecursiveHoare

end
