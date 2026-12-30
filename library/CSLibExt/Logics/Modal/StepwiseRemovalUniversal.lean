/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.StepwiseRemoval

/-!
# The universal modality in stepwise removal logic

The dual of removal only tests deletions of worlds other than the current one.
The first conjunct of `Formula.universal` accounts for the current world.
-/

@[expose] public section

namespace Cslib.Modal.StepwiseRemoval.Formula

/-- **Universal modality.** For any type of relation indices and any atom type, the
stepwise-removal formula `Uφ` is `φ ∧ [-¬φ]⊥`. Here `[-α]β` is `allRemovals α β`,
and `α ∧ β` abbreviates `¬(¬α ∨ ¬β)`. The arbitrary index type and this expansion of
conjunction are the conventions of the formalization.

Source: [J. van Benthem, K. Mierzewski and F. Zaffora Blando, *The Modal Logic of Stepwise
Removal* (§2, Definition 2.1 and definable notions, p. 4; §5.2, proof of Theorem 5.3,
p. 23)][vanBenthem2021stepwise]. -/
def universal {Index : Type*} {Atom : Type*} (φ : Formula Index Atom) : Formula Index Atom :=
  .neg (.or (.neg φ) (.neg (allRemovals (.neg φ) .bot)))

end Cslib.Modal.StepwiseRemoval.Formula
