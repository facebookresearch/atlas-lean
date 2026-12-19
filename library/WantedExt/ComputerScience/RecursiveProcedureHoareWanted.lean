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

The absence of nonemptiness assumptions on the state and auxiliary types is a convention
of this statement, not a claim about the source's types.

Source: [T. Nipkow, *Hoare Logics for Recursive Procedures and Unbounded Nondeterminism*
(author's copy, §1.1 for adaptation, §2 for commands and semantics; §3, pp. 5–7 for the consequence
rule, soundness specialised to the empty context and completeness via the most general
triple)][nipkow2002hoareAuthor].
[T. Nipkow, *Hoare Logics for Recursive Procedures and
Unbounded Nondeterminism* (CSL 2002, LNCS 2471, pp. 103–119)][nipkow2002hoare]
(not read; unverified). Background: [C. A. R. Hoare, *Procedures and parameters: An axiomatic
approach* (LNM 188, 1971)][hoare1971procedures] (not read; unverified) and
[K. R. Apt, F. S. de Boer and E.-R. Olderog, *Verification of Sequential and Concurrent Programs*
(3rd ed., 2009)][apt2009verification] (not read; unverified). -/
theorem_wanted derivable_sound_and_complete {State : Type u} (body : Cmd State) :
    (∀ {Aux : Type v} (P Q : Assertion Aux State) (c : Cmd State),
      Derivable body ∅ ⟨P, c, Q⟩ → Valid body ⟨P, c, Q⟩) ∧
    ∀ (P Q : Assertion State State) (c : Cmd State),
      Valid body ⟨P, c, Q⟩ → Derivable body ∅ ⟨P, c, Q⟩

end Cslib.RecursiveHoare

end
