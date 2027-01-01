/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.Basic

import Domains.Economics.Preference.ContractionConsistency

/-!
# A menu-dependent choice rule that is not rationalizable

On the alternatives `x`, `y` and `z`, the choice correspondence `C` chooses `x` from `{x, y, z}`
and from `{x, z}`, `y` from `{x, y}` and from `{y, z}`, and the only element of each singleton.
Dropping `z` from `{x, y, z}` keeps the chosen `x` available but changes the choice to `y`, so `C`
violates contraction consistency. Choosing the greatest elements of a complete and transitive
relation is contraction consistent (`MathlibExt.Economics.Preference.choice_inter_subset_choice`),
and for a complete relation the greatest and maximal elements of a menu coincide, so no complete
and transitive relation has `C(A)` as its set of maximal elements of every nonempty menu `A`.

## Main results

* `MathlibExt.Economics.Preference.MenuDependentChoice.not_rationalizable`

## References

* Ariel Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton University Press (2006),
  Lecture 3 (Choice), p. 27: the second-best procedure violates condition ∗.
  <https://assets.press.princeton.edu/rubinstein/lecture3.pdf>
-/

@[expose] public section

namespace MathlibExt.Economics.Preference.MenuDependentChoice

/-- **The alternatives of the example.** The set $X = \{x, y, z\}$ of three alternatives.

Source: as defined on the repository page `menu-dependent-choice-is-not-rationalizable.md` in the
folder `preference-relations-and-choice/` of `graph/roadmap/Economics/choice-and-utility/`, which
credits A. Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton University Press
(Lecture 3 (Choice), "Violation of condition ∗" (second-best procedure)) (not read; unverified). -/
inductive Alt where
  | x
  | y
  | z
  deriving DecidableEq

open Classical in
/-- **The choice correspondence of the example.** On the nonempty subsets of $X = \{x, y, z\}$, the
choice correspondence $C$ with $C(\{x, y, z\}) = \{x\}$, $C(\{x, y\}) = \{y\}$,
$C(\{x, z\}) = \{x\}$, $C(\{y, z\}) = \{y\}$ and $C(\{w\}) = \{w\}$ for each singleton.

Allowing the empty menu, which is sent to $\emptyset$, is introduced here; the nonempty menus are
the intended ones.

Source: as defined on the repository page `menu-dependent-choice-is-not-rationalizable.md` in the
folder `preference-relations-and-choice/` of `graph/roadmap/Economics/choice-and-utility/`, which
credits A. Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton University Press
(Lecture 3 (Choice), "Violation of condition ∗" (second-best procedure)) (not read; unverified). -/
noncomputable def menuChoice (A : Set Alt) : Set Alt :=
  if A = {.x, .y, .z} then {.x}
  else if A = {.x, .y} then {.y}
  else if A = {.x, .z} then {.x}
  else if A = {.y, .z} then {.y}
  else if ∃ w, A = {w} then A
  else ∅

/-- **A menu-dependent choice rule that is not rationalizable.** Let `X = {x, y, z}` (`Alt`) and
let `C` (`menuChoice`) choose `C({x, y, z}) = {x}`, `C({x, y}) = {y}`, `C({x, z}) = {x}`,
`C({y, z}) = {y}` and `C({w}) = {w}` for each `w ∈ X`; the empty menu, which no clause below
uses, is sent to `∅`. Then `x ∈ C({x, y, z}) ∩ {x, y}` but `x ∉ C({x, y})`, so `C` violates
contraction consistency: `C(B) ∩ A ⊆ C(A)` fails for some nonempty menus `A ⊆ B`. Hence no
complete and transitive relation `≿` on `X` (a `Preference Alt`) has, for every nonempty menu `A`,
`C(A)` as its set of maximal elements of `A`: the `a ∈ A` such that no `b ∈ A` is strictly
preferred to `a` (`b ≿ a` but not `a ≿ b`). This follows from contraction consistency of
maximizing choice (`choice_inter_subset_choice`), since the maximal and greatest elements of a
menu coincide for a complete relation (`Preference.maximal_eq_choice`).

Source: A. Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton University Press (2006),
Lecture 3 (Choice), p. 27, states that the second-best procedure (choose from each menu the best of
the alternatives other than its best one, under a fixed ordering) violates condition ∗, and that
choice by maximizing a preference satisfies condition ∗ on menus with a unique best alternative.
On menus of two or three alternatives, `C` is that procedure for the ordering `z ≻ x ≻ y`; the
example, its singleton choices, its set-valued form and the conclusion drawn from those two
statements are not stated in the source. -/
theorem not_rationalizable :
    (Alt.x ∈ menuChoice {.x, .y, .z} ∩ {.x, .y} ∧ Alt.x ∉ menuChoice {.x, .y}) ∧
      (¬ ∀ A B : Set Alt, A.Nonempty → A ⊆ B → menuChoice B ∩ A ⊆ menuChoice A) ∧
      ¬ ∃ P : Preference Alt, ∀ A : Set Alt, A.Nonempty → P.maximal A = menuChoice A := by
  have hxy : ({.x, .y} : Set Alt) ≠ {.x, .y, .z} := by
    intro h
    have hz : Alt.z ∈ ({.x, .y} : Set Alt) := by
      rw [h]
      simp
    simp at hz
  have witness : Alt.x ∈ menuChoice {.x, .y, .z} ∩ {.x, .y} ∧ Alt.x ∉ menuChoice {.x, .y} := by
    rw [menuChoice, ite_eq_left rfl, menuChoice, ite_eq_right hxy, ite_eq_left rfl]
    simp
  have violation :
      ¬ ∀ A B : Set Alt, A.Nonempty → A ⊆ B → menuChoice B ∩ A ⊆ menuChoice A := by
    intro h
    exact witness.2 (h {.x, .y} {.x, .y, .z} (by simp) (by simp [Set.insert_subset_iff])
      witness.1)
  refine ⟨witness, violation, ?_⟩
  rintro ⟨P, hP⟩
  refine violation fun A B hA hAB => ?_
  rw [← hP A hA, ← hP B (hA.mono hAB), P.maximal_eq_choice, P.maximal_eq_choice]
  exact P.choice_inter_subset_choice hAB

end MathlibExt.Economics.Preference.MenuDependentChoice
