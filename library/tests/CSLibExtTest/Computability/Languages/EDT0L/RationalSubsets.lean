/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.EDT0L.RationalSubsets

/-! # Tests for rational subsets as EDT0L subsets -/

namespace Cslib.Language.EDT0L

open Multiplicative

-- One state with one loop: every path is accepted, and a path of `n` steps contributes `m ^ n`.
private def loopControl {M : Type} [Monoid M] (m : M) : RationalControl M Unit Unit where
  finiteLabels := inferInstance
  finiteStates := inferInstance
  automaton := { step := fun _ _ => Set.univ, start := Set.univ, accept := Set.univ }
  label _ := m

private theorem loopControl_accepted {M : Type} [Monoid M] (m : M) :
    (loopControl m).accepted = Set.range (m ^ · : ℕ → M) := by
  have hpath (w : List Unit) : Nonempty ((loopControl m).automaton.Path () () w) := by
    induction w with
    | nil => exact ⟨.nil ()⟩
    | cons _ w ih => exact ih.map (.cons () () () () w trivial)
  have hvalue (w : List Unit) : (loopControl m).value w = m ^ w.length := by
    simp [RationalControl.value, loopControl]
  ext x
  rw [RationalControl.mem_accepted_iff]
  constructor
  · rintro ⟨w, -, -, -, -, -, rfl⟩
    exact ⟨w.length, (hvalue w).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n (), (), (), trivial, trivial, hpath _, by simp [hvalue]⟩

-- The even numbers form an EDT0L subset of the additive monoid `ℕ` with generating set `{1}`,
-- although the only label contributes `2`, which is outside that set.
example : IsEDT0LSubset
    (FreeMonoid.lift fun a : ({ofAdd 1} : Set (Multiplicative ℕ)) => (a : Multiplicative ℕ))
    (Set.range fun n : ℕ => ofAdd 2 ^ n) := by
  refine IsRationalSubset.isEDT0LSubset ⟨_, _, _, loopControl_accepted _⟩ _ fun n => ?_
  exact ⟨FreeMonoid.of ⟨_, rfl⟩ ^ n.toAdd, by simp [← ofAdd_nsmul]⟩

-- The empty alphabet generates the trivial monoid, whose only element is the empty product.
example {M : Type} [Monoid M] [Subsingleton M] :
    IsEDT0LSubset (FreeMonoid.lift fun a : (∅ : Set M) => (a : M)) {1} :=
  IsRationalSubset.isEDT0LSubset ⟨_, _, loopControl 1, by simp [loopControl_accepted]⟩ ∅
    fun _ => ⟨1, Subsingleton.elim _ _⟩

-- An automaton without a final state selects the empty subset.
example {M : Type} [Monoid M] (A : Set M) [Finite A]
    (hA : Function.Surjective (FreeMonoid.lift fun a : A => (a : M))) :
    IsEDT0LSubset (FreeMonoid.lift fun a : A => (a : M)) ∅ := by
  let C : RationalControl M Unit Unit :=
    ⟨inferInstance, inferInstance, ⟨fun _ _ => Set.univ, Set.univ, ∅⟩, 1⟩
  refine IsRationalSubset.isEDT0LSubset ⟨_, _, C, ?_⟩ A hA
  exact Set.eq_empty_of_forall_notMem fun _ ⟨_, ⟨_, h, _⟩, _⟩ => h

end Cslib.Language.EDT0L
