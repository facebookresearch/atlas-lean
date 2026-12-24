/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.PersistentCharactersSackin

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Parsimony
open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree (leafNodes)
open WantedExt.Biology.PairwiseHomoplasyWanted (unitTree)
open WantedExt.Biology.SackinIndexWanted (sackinIndex rootedTreeSetoid)
open Domains.Biology.Epidemiology.TransmissionTrees (IsCaterpillar)
open Domains.Biology.Phylogenetics.FitchUnionNodes
open Domains.Biology.Phylogenetics.PersistentCharacters

namespace DomainsTest.Biology.Phylogenetics.PersistentCharactersSackin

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

/-- `twoPairs` as a tree whose leaves carry each taxon exactly once. -/
def twoPairsOn : PlaneTree.On (Finset.univ : Finset (Fin 6)) := ⟨twoPairs, by decide⟩

/-- The balanced tree on the taxa `0, …, 3` with the cherries `(0, 1)` and `(2, 3)`. -/
def balFourOn : PlaneTree.On (Finset.univ : Finset (Fin 4)) :=
  ⟨.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)), by decide⟩

-- The character of `twoPairs` with the leaves `5`, `0` and `3` in state `1` has Fitch score above
-- `2`, so it is not persistent.
example : ¬ IsPersistent (fun a : Fin 6 => decide (a = 5 ∨ a = 0 ∨ a = 3)) twoPairs :=
  persistentCount_sackinIndex.1 _ _ (by decide)

-- On `twoPairs`, the constant characters `0` and `1` have Fitch score at most `1`, so they are
-- persistent.
example : IsPersistent (fun _ : Fin 6 => false) twoPairs :=
  persistentCount_sackinIndex.2.1 _ _ (by decide)

example : IsPersistent (fun _ : Fin 6 => true) twoPairs :=
  persistentCount_sackinIndex.2.1 _ _ (by decide)

-- On `catFour`, the characters with leaves `0, 1` and with leaves `2, 3` in state `1` both have
-- Fitch score `2`, with the root and the parent of leaves `3` and `1` as union nodes.
example : (fitch (fun a : Fin 4 => decide (a.val < 2)) (unitTree (S := Bool) catFour)).2 = 2 := by
  decide

theorem unionNodes01 :
    fitchUnionNodes (fun a : Fin 4 => decide (a.val < 2)) catFour = {[], [false, false]} := by
  rw [fitchUnionNodes_def]
  simp only [fitchSetAt_def]
  decide

example : (fitch (fun a : Fin 4 => decide (2 ≤ a.val)) (unitTree (S := Bool) catFour)).2 = 2 := by
  decide

theorem unionNodes23 :
    fitchUnionNodes (fun a : Fin 4 => decide (2 ≤ a.val)) catFour = {[], [false, false]} := by
  rw [fitchUnionNodes_def]
  simp only [fitchSetAt_def]
  decide

-- By the criterion for score `2`, the character with leaves `0, 1` in state `1` is persistent:
-- the root is an ancestor of the other union node but not its parent, and the Fitch sets are
-- `{1}` at the root's left child and at leaf `0`, and `{0}` at leaf `2`.
theorem persistent01 : IsPersistent (fun a : Fin 4 => decide (a.val < 2)) catFour :=
  (persistentCount_sackinIndex.2.2.1 catFour _ [] [false, false] (by decide)
    (by rw [unionNodes01]; decide) (by rw [unionNodes01]; decide) (by decide)).2
    ⟨[], [false, false], false, Or.inl ⟨rfl, rfl⟩, by decide, by decide,
      by simp only [fitchSetAt_def]; decide, by simp only [fitchSetAt_def]; decide⟩

-- By the same criterion, the character with leaves `2, 3` in state `1` is not persistent: the
-- parent of leaves `3` and `1` is not an ancestor of the root, and the root's left child, at or
-- below the child of the root on the path to the other union node and not at or below that node,
-- does not have the Fitch set `{1}`.
example : ¬ IsPersistent (fun a : Fin 4 => decide (2 ≤ a.val)) catFour := by
  rw [persistentCount_sackinIndex.2.2.1 catFour _ [] [false, false] (by decide)
    (by rw [unionNodes23]; decide) (by rw [unionNodes23]; decide) (by decide)]
  rintro ⟨u', w', b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hb, -, h₁, -⟩
  · obtain rfl : b = false := by simpa using hb
    exact absurd (h₁ [false] (by decide) (by decide) (by decide))
      (by rw [fitchSetAt_def]; decide)
  · simp at hb

-- The character with leaves `0, 1` in state `1` on `catFour`, and the character `1` on the single
-- leaf `0` on one taxon, each have exactly one persistent extension with the fewest changes.
example : ∃! e : Bool × Labeling (unitTree (S := Bool) catFour),
    (Agrees (fun a : Fin 4 => decide (a.val < 2)) (unitTree catFour) e.1 e.2 ∧
      (if e.1 then 1 else 0) + transitions false true (unitTree catFour) e.1 e.2 ≤ 1 ∧
      transitions true false (unitTree catFour) e.1 e.2 ≤ 1) ∧
    ∀ e' : Bool × Labeling (unitTree (S := Bool) catFour),
      (Agrees (fun a : Fin 4 => decide (a.val < 2)) (unitTree catFour) e'.1 e'.2 ∧
        (if e'.1 then 1 else 0) + transitions false true (unitTree catFour) e'.1 e'.2 ≤ 1 ∧
        transitions true false (unitTree catFour) e'.1 e'.2 ≤ 1) →
      (if e.1 then 1 else 0) + transitions false true (unitTree catFour) e.1 e.2 +
          transitions true false (unitTree catFour) e.1 e.2 ≤
        (if e'.1 then 1 else 0) + transitions false true (unitTree catFour) e'.1 e'.2 +
          transitions true false (unitTree catFour) e'.1 e'.2 :=
  persistentCount_sackinIndex.2.2.2.1 catFour _ persistent01

example : ∃! e : Bool × Labeling (unitTree (S := Bool) (.leaf (0 : Fin 1))),
    (Agrees (fun _ : Fin 1 => true) (unitTree (.leaf 0)) e.1 e.2 ∧
      (if e.1 then 1 else 0) + transitions false true (unitTree (.leaf 0)) e.1 e.2 ≤ 1 ∧
      transitions true false (unitTree (.leaf 0)) e.1 e.2 ≤ 1) ∧
    ∀ e' : Bool × Labeling (unitTree (S := Bool) (.leaf (0 : Fin 1))),
      (Agrees (fun _ : Fin 1 => true) (unitTree (.leaf 0)) e'.1 e'.2 ∧
        (if e'.1 then 1 else 0) + transitions false true (unitTree (.leaf 0)) e'.1 e'.2 ≤ 1 ∧
        transitions true false (unitTree (.leaf 0)) e'.1 e'.2 ≤ 1) →
      (if e.1 then 1 else 0) + transitions false true (unitTree (.leaf 0)) e.1 e.2 +
          transitions true false (unitTree (.leaf 0)) e.1 e.2 ≤
        (if e'.1 then 1 else 0) + transitions false true (unitTree (.leaf 0)) e'.1 e'.2 +
          transitions true false (unitTree (.leaf 0)) e'.1 e'.2 :=
  persistentCount_sackinIndex.2.2.2.1 (.leaf 0) _ (persistentCount_sackinIndex.2.1 _ _ (by decide))

-- `catFour` has Sackin index `1 + 2 + 3 + 3 = 9`.
theorem sackinIndex_catFour :
    sackinIndex.1 (Quotient.mk rootedTreeSetoid (toRootedTreeRep catFour)) = 9 := by
  rw [sackinIndex_toRootedTreeRep]
  decide

-- `catFour` has `2 * 9 - 2 * 4 + 4 = 14` persistent characters, from the formula and, as a
-- caterpillar, from `4 ^ 2 - 4 + 2 = 14`; and `2 * 9 - 6 * 4 + 8 = 2` of them have Fitch score
-- `2`.
example : persistentCount catFour = 14 := by
  have h := persistentCount_sackinIndex.2.2.2.2.2.1 catFourOn
  change (persistentCount catFour : ℤ) = 2 * (sackinIndex.1 (Quotient.mk rootedTreeSetoid
    (toRootedTreeRep catFour)) : ℤ) - 2 * 4 + 4 at h
  rw [sackinIndex_catFour] at h
  omega

example : persistentCount catFour = 14 :=
  (persistentCount_sackinIndex.2.2.2.2.2.2.2.2.1 catFourOn).1 (by
    simp [catFourOn, catFour, PlaneTree.shape, IsCaterpillar])

example : Nat.card {f : Fin 4 → Bool //
    IsPersistent f catFour ∧ (fitch f (unitTree (S := Bool) catFour)).2 = 2} = 2 := by
  have h := persistentCount_sackinIndex.2.2.2.2.1 catFourOn (by norm_num)
  change ((Nat.card {f : Fin 4 → Bool //
    IsPersistent f catFour ∧ (fitch f (unitTree (S := Bool) catFour)).2 = 2} : ℕ) : ℤ) =
      2 * (sackinIndex.1 (Quotient.mk rootedTreeSetoid (toRootedTreeRep catFour)) : ℤ) -
        6 * 4 + 8 at h
  rw [sackinIndex_catFour] at h
  omega

-- `twoPairs` is not a caterpillar, so it does not have `6 ^ 2 - 6 + 2 = 32` persistent
-- characters.
example : persistentCount twoPairs ≠ 32 := fun h =>
  (by simp [twoPairs, PlaneTree.shape, IsCaterpillar] : ¬ IsCaterpillar twoPairs.shape)
    ((persistentCount_sackinIndex.2.2.2.2.2.2.2.2.1 twoPairsOn).2 h)

-- The balanced tree `balFourOn` with the cherries `(0, 1)` and `(2, 3)` has a Sackin index at most
-- that of the caterpillar `catFour`.
example : sackinIndex.1 (Quotient.mk rootedTreeSetoid (toRootedTreeRep balFourOn.1)) ≤
    sackinIndex.1 (Quotient.mk rootedTreeSetoid (toRootedTreeRep catFourOn.1)) :=
  (persistentCount_sackinIndex.2.2.2.2.2.2.2.1 balFourOn catFourOn (by
    simp [catFourOn, catFour, PlaneTree.shape, IsCaterpillar])).1

-- The single leaf `0`, on one taxon, has `1 ^ 2 - 1 + 2 = 2` persistent characters, and the
-- cherry of the leaves `0` and `1`, on two taxa, has `2 ^ 2 - 2 + 2 = 4`, both as caterpillars.
example : persistentCount (.leaf 0 : PlaneTree (Fin 1)) = 2 :=
  (persistentCount_sackinIndex.2.2.2.2.2.2.2.2.1 ⟨.leaf 0, by decide⟩).1 trivial

example : persistentCount (.node (.leaf 0) (.leaf 1) : PlaneTree (Fin 2)) = 4 :=
  (persistentCount_sackinIndex.2.2.2.2.2.2.2.2.1 ⟨.node (.leaf 0) (.leaf 1), by decide⟩).1 (by
    simp [PlaneTree.shape, IsCaterpillar])

end DomainsTest.Biology.Phylogenetics.PersistentCharactersSackin
