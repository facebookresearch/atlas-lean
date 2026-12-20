/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.PersistentCharacters
import all Domains.Biology.Phylogenetics.PersistentCharacters

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Parsimony
open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree (leafNodes)
open WantedExt.Biology.PairwiseHomoplasyWanted (unitTree)
open Domains.Biology.Epidemiology.TransmissionTrees (IsCaterpillar)
open Domains.Biology.Phylogenetics.PersistentCharacters

namespace DomainsTest.Biology.Phylogenetics.PersistentCharacters

/-- A caterpillar on the taxa `0, …, 3`, with leaf `2` next to the root and the cherry `(3, 1)`
deepest. -/
def catFour : PlaneTree (Fin 4) :=
  .node (.node (.node (.leaf 3) (.leaf 1)) (.leaf 0)) (.leaf 2)

/-- A tree on the taxa `0, …, 5` whose root has no leaf child: the leaves `5` and `1` next to the
cherries `(0, 4)` and `(3, 2)`. -/
def twoPairs : PlaneTree (Fin 6) :=
  let pair (a b : Fin 6) : PlaneTree (Fin 6) := .node (.leaf a) (.leaf b)
  .node (.node (.leaf 5) (pair 0 4)) (.node (.leaf 1) (pair 3 2))

/-- `catFour` as a tree whose leaves carry each taxon exactly once. -/
def catFourOn : PlaneTree.On (Finset.univ : Finset (Fin 4)) := ⟨catFour, by decide⟩

/-- The states below the root of an extension of the character of `catFour` with the leaves
`0, 1` in state `1` and the leaves `2, 3` in state `0`, whose root has state `0`: both internal
vertices other than the root in state `1`, and each leaf in its own state. The root's state `0` is
passed beside this labeling. -/
noncomputable def extensionFour : Labeling (unitTree (S := Bool) catFour) :=
  ((true, ((true, ((false, PUnit.unit), (true, PUnit.unit))), (true, PUnit.unit))),
    (false, PUnit.unit))

-- With the root in state `0`, it has one edge from state `0` to state `1` and one edge from state
-- `1` to state `0`.
example : transitions false true (unitTree (S := Bool) catFour) false extensionFour = 1 := rfl

example : transitions true false (unitTree (S := Bool) catFour) false extensionFour = 1 := rfl

-- So that character is persistent on `catFour`, and achievable from a parent in state `0` within
-- one change of each kind.
example : IsPersistent (fun a : Fin 4 => decide (a.val < 2)) catFour :=
  ⟨false, extensionFour, by decide, by decide, by decide⟩

example : Achievable catFour false 1 1 (fun a : Fin 4 => decide (a.val < 2)) :=
  (isPersistent_iff_achievable _ _).1 ⟨false, extensionFour, by decide, by decide, by decide⟩

-- On the single leaf `0`, on one taxon, both characters are persistent: in state `0` with no
-- change, and in state `1` with one change on the root edge.
example : IsPersistent (fun _ : Fin 1 => false) (.leaf 0) := ⟨false, PUnit.unit, rfl, by decide,
  by decide⟩

example : IsPersistent (fun _ : Fin 1 => true) (.leaf 0) := ⟨true, PUnit.unit, rfl, by decide,
  by decide⟩

-- The character of `twoPairs` with the leaves `5`, `0` and `3` in state `1` has parsimony score
-- above `2`, so it is not persistent; the constant character `0` has score at most `1`, so it is
-- persistent, and it is achievable from a parent in state `0` with no change.
example : ¬ IsPersistent (fun a : Fin 6 => decide (a = 5 ∨ a = 0 ∨ a = 3)) twoPairs :=
  fun h => absurd (fitch_le_two_of_isPersistent h) (by decide)

example : IsPersistent (fun _ : Fin 6 => false) twoPairs :=
  isPersistent_of_fitch_le_one (by decide)

example : Achievable twoPairs false 0 0 (fun _ : Fin 6 => false) :=
  (achievable_false_zero_iff _ _ _).2 (by decide)

-- The leaves of `catFour` have depths summing to `1 + 2 + 3 + 3 = 9`, so `catFour` has
-- `2 * 9 + 4 - 2 * 4 = 14` persistent characters; as a caterpillar it has `4 ^ 2 + 2 - 4 = 14`;
-- and `14 + 4 - 4 * 4 = 2` of them have parsimony score `2`.
example : persistentCount catFour = 14 := by
  have h := persistentCount_add_two_mul catFourOn
  have h9 : ∑ p ∈ leafNodes catFourOn.1, p.length = 9 := by decide
  rw [h9] at h
  exact Nat.add_right_cancel (m := 2 * 4) h

example : persistentCount catFour = 14 := by
  have h := (isCaterpillar_iff_persistentCount catFourOn).1
    (by simp [catFourOn, catFour, PlaneTree.shape, IsCaterpillar])
  exact Nat.add_right_cancel (m := 4) h

example : Nat.card {f : Fin 4 → Bool //
    IsPersistent f catFour ∧ (fitch f (unitTree (S := Bool) catFour)).2 = 2} = 2 := by
  have h := card_persistent_score_two catFourOn (by norm_num)
  have h14 : persistentCount catFour = 14 := Nat.add_right_cancel (m := 4)
    ((isCaterpillar_iff_persistentCount catFourOn).1
      (by simp [catFourOn, catFour, PlaneTree.shape, IsCaterpillar]))
  change Nat.card {f : Fin 4 → Bool //
    IsPersistent f catFour ∧ (fitch f (unitTree (S := Bool) catFour)).2 = 2} + 4 * 4 =
      persistentCount catFour + 4 at h
  omega

-- `twoPairs` is not a caterpillar.
example : ¬ IsCaterpillar twoPairs.shape := by
  simp [twoPairs, PlaneTree.shape, IsCaterpillar]

end DomainsTest.Biology.Phylogenetics.PersistentCharacters
