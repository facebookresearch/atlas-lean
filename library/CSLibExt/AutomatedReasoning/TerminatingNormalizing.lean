/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.Termination

/-! # Termination implies normalization, but not conversely -/

@[expose] public section

namespace MathlibExt.Logic.TerminatingNormalizingWanted

universe u

open Relation

/-- A terminating abstract reduction system is normalizing: every element has a normal form.
`Terminating r` is well-foundedness of the inverse relation; `Normalizing r` means every
element reaches an element with no successor. The carrier `A` is nonempty, as for an abstract
reduction system. The converse fails: on `Bool` with `a = false` and `b = true`, the relation
`fun x _ => x = false` (so `a → a` and `a → b`) is normalizing but not terminating.

Source: U. Waldmann, *Automated Reasoning I*, winter term 2019/20, §1.2, Lemma 1.1 and
its following note, p. 4 (the implication and failure of its converse),
<https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>.

Source: CSLib, revision 22b39634cb3dc80d829683ad1f65c5680b722309,
`Relation.Terminating.to_normalizing` in `Cslib/Foundations/Relation/Termination.lean`
(forward implication only). -/
@[nolint unusedArguments] -- `[Nonempty A]` is the carrier convention, not needed by CSLib.
public theorem terminating_implies_normalizing
    (A : Type u) [Nonempty A] (r : A → A → Prop) :
    (Terminating r → Normalizing r) ∧
      (Normalizing (fun x _ : Bool => x = false) ∧
        ¬ Terminating (fun x _ : Bool => x = false)) := by
  refine ⟨Terminating.to_normalizing, ?_, ?_⟩
  · intro x
    refine ⟨true, ?_, fun ⟨_, h⟩ => Bool.noConfusion h⟩
    cases x with
    | false => exact .single rfl
    | true => exact .refl
  · intro ht
    exact ht.to_acyclic.irrefl false (.single rfl)

end MathlibExt.Logic.TerminatingNormalizingWanted
