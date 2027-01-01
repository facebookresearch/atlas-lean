/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Protocols.DolevYao.Inference

/-!
# Tests for Dolev–Yao inference systems
-/

namespace Cslib.Crypto.Protocols.DolevYao.InferenceTests

-- A variable and a name with the same underlying value remain distinct.
example (σ : Bool → Term Bool Bool) :
    Term.subst σ (.senc (.atom (.inl false)) (.pk (.atom (.inr false)))) =
      .senc (.atom (.inl false)) (.pk (σ false)) := rfl

example : Msg.atom (.inr false) ∈
    (Msg.aenc (.atom (.inl false)) (.pk (.atom (.inr false))) : Term Bool Bool).subterms := by
  decide

variable {N X Y : Type*}

-- A nonstandard system can allow public key formation in one step.
example (t : Term N Y) :
    let x : Term N Unit := .atom (.inr ())
    DeducibleIn {⟨[x], .pk x⟩} {t} (.pk t) := by
  intro x
  exact ⟨.node ⟨[x], .pk x⟩ (Set.mem_singleton _) (fun _ => t) (by simp)
    (fun | ⟨0, _⟩ => .leaf (Set.mem_singleton _))⟩

example (S : Set (Term N Y)) (t : Term N Y) :
    DeducibleIn (∅ : Set (Rule N X)) S t ↔ t ∈ S := by
  constructor
  · rintro ⟨d⟩
    cases d with
    | leaf ht => exact ht
    | node _ hr _ _ _ => exact False.elim hr
  · exact fun ht => ⟨.leaf ht⟩

-- No variables in the input are needed to instantiate both rule variables.
example [DecidableEq N] (m k : Term N Empty) :
    intruderDeduction (standardRules N) {.aenc m (.pk k), k} m := by
  apply (deducibleIn_standardRules_iff _ _).mpr
  exact .adec (k := k) (.mem (by simp)) (.mem (by simp))

#print axioms Term
#print axioms Term.subst
#print axioms Rule
#print axioms standardRules
#print axioms ProofTree
#print axioms DeducibleIn
#print axioms intruderDeduction
#print axioms deducibleIn_standardRules_iff

end Cslib.Crypto.Protocols.DolevYao.InferenceTests
