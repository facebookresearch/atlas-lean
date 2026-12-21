/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ManyToManyStrongSubstitutability
import Mathlib.Tactic

/-!
# Tests for strongly substitutable preferences

An additive preference over the sets of three partners `0`, `1` and `2`, with the values `1`, `-2`
and `4`: a set is preferred to another when the sum of the values of its members is larger. The
sums of distinct sets differ, so this is a strict total order.

* It is separable: adding `b` to a set changes the sum by the value of `b`, so it is an
  improvement exactly when `b` is acceptable, that is, when its value is positive.
* Its choice from `{0, 1, 2}` is the set `{0, 2}` of the acceptable partners.
* It is strongly substitutable and substitutable, and so is a market in which every agent has it.
-/

open Finset MathlibExt.Order MathlibExt.GameTheory.ManyToManyMatching

namespace MathlibExtTest.GameTheory.ManyToManyStrongSubstitutability

-- The values of the three partners.
def value : Fin 3 → ℤ := ![1, -2, 4]

-- The sum of the values of the members of a set.
def worth (S : Finset (Fin 3)) : ℤ := ∑ a ∈ S, value a

theorem worth_injective : Function.Injective worth := by
  intro A B h
  revert A B
  decide

-- The additive preference: a set is preferred to another when its worth is larger.
def additive : StrictTotalOrder (Finset (Fin 3)) :=
  StrictTotalOrder.mk (fun A B => worth B < worth A) (fun A => lt_irrefl (worth A))
    (fun h₁ h₂ => lt_trans h₂ h₁)
    (fun h => lt_or_gt_of_ne fun h' => h (worth_injective h').symm)

-- Adding `b` to a set adds the value of `b` to the worth of the set without `b`.
theorem worth_insert_eq (S : Finset (Fin 3)) (b : Fin 3) :
    worth (insert b S) = worth (S.erase b) + value b := by
  rw [worth, worth, ← insert_erase_eq_insert, sum_insert (notMem_erase b S), add_comm]

theorem separable (S : Finset (Fin 3)) (b : Fin 3) :
    additive.lt (insert b S) (S.erase b) ↔ additive.lt {b} ∅ := by
  change worth (S.erase b) < worth (insert b S) ↔ worth ∅ < worth {b}
  rw [worth_insert_eq]
  simp [worth]

-- Acceptability is decided by comparing worths.
instance : DecidablePred fun b : Fin 3 => additive.lt {b} ∅ :=
  fun b => show Decidable (worth ∅ < worth {b}) from inferInstance

example : choice additive {0, 1, 2} = {0, 2} := by
  rw [choice_eq_filter_of_separable separable]
  decide

example : IsStronglySubstitutable additive := isStronglySubstitutable_of_separable separable

example : IsSubstitutable additive :=
  (isStronglySubstitutable_of_separable separable).isSubstitutable

example :
    (⟨fun _ => additive, fun _ => additive⟩ : Market (Fin 3) (Fin 3)).IsStronglySubstitutable :=
  ⟨fun _ => isStronglySubstitutable_of_separable separable,
    fun _ => isStronglySubstitutable_of_separable separable⟩

end MathlibExtTest.GameTheory.ManyToManyStrongSubstitutability
