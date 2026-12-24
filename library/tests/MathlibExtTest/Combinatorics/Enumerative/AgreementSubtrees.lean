/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.AgreementSubtrees
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for restrictions, agreement subtrees, relabellings and blobs

Restrictions of a concrete drawing (a leaf and its parent removed, a single leaf left, nothing
left), its clades, a relabelling that turns `((0, 1), 2)` into `((0, 2), 1)` and keeps the
shape, two shapes that differ, the two values `mast = 3` (a tree with itself) and `mast = 2`
(the two trees above), a `2`-blobification of a caterpillar with a cherry blob and an edge
blob, an edge blob made of a clade without one of its leaves, a set that is not a blob, and an
exchangeable and a non-exchangeable distribution.
-/

namespace MathlibExtTest.Biology.Phylogenetics.AgreementSubtrees

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree

/-- The drawing `((0, 1), 2)`. -/
private def d₁ : PlaneTree (Fin 3) := node (node (leaf 0) (leaf 1)) (leaf 2)

/-- The drawing `((0, 2), 1)`. -/
private def d₂ : PlaneTree (Fin 3) := node (node (leaf 0) (leaf 2)) (leaf 1)

-- Restricting to `{0, 2}` deletes the leaf `1` and suppresses its parent.
example : d₁.restrict {0, 2} = some (node (leaf 0) (leaf 2)) := by decide

-- Restricting to `{2}` leaves one leaf, and restricting to `∅` leaves nothing.
example : d₁.restrict {2} = some (leaf 2) := by decide
example : d₁.restrict ∅ = none := by decide

-- The clades: one label set for each of the five vertices.
example : d₁.clades = {{0, 1, 2}, {0, 1}, {0}, {1}, {2}} := by decide

/-- The tree `((0, 1), 2)` on the labels `{0, 1, 2}`. -/
private def T₁ : RootedBinaryTree (Finset.univ : Finset (Fin 3)) := ⟦⟨d₁, by decide⟩⟧

/-- The tree `((0, 2), 1)` on the labels `{0, 1, 2}`. -/
private def T₂ : RootedBinaryTree (Finset.univ : Finset (Fin 3)) := ⟦⟨d₂, by decide⟩⟧

-- Exchanging the labels `1` and `2` turns `T₁` into `T₂`.
example : Equiv.swap (1 : Fin 3) 2 • T₁ = T₂ :=
  congrArg (Quotient.mk _) (Subtype.ext (by decide))

-- Relabelling keeps the shape.
example : T₂.shape = T₁.shape := rfl

-- `T₁` and `T₂` are different trees: their clades differ.
private theorem T₁_ne_T₂ : T₁ ≠ T₂ := fun h => by
  have := congrArg RootedBinaryTree.clades h
  exact absurd this (by decide)

-- On the labels `{0, 1}` both trees restrict to the cherry `(0, 1)`.
private theorem restrict_01 : T₁.restrict {0, 1} = T₂.restrict {0, 1} := by
  change (d₁.restrict {0, 1}).map (Quot.mk _) = (d₂.restrict {0, 1}).map (Quot.mk _)
  rw [show d₁.restrict {0, 1} = d₂.restrict {0, 1} by decide]

-- On all three labels the restrictions are the trees themselves, which differ.
private theorem restrict_univ_ne : T₁.restrict Finset.univ ≠ T₂.restrict Finset.univ := by
  change (d₁.restrict Finset.univ).map (Quot.mk _) ≠ (d₂.restrict Finset.univ).map (Quot.mk _)
  rw [show d₁.restrict Finset.univ = some d₁ by decide,
    show d₂.restrict Finset.univ = some d₂ by decide]
  intro h
  have h' := congrArg (Option.map (Quot.lift PlaneTree.clades fun _ _ e => e.clades_eq)) h
  exact absurd h' (by decide)

-- A tree agrees with itself on all its labels.
example : T₁.mast T₁ = 3 := by
  classical
  unfold RootedBinaryTree.mast
  refine le_antisymm (Finset.sup_le fun Y _ => ?_) ?_
  · exact (Finset.card_le_univ Y).trans_eq (Fintype.card_fin 3)
  · refine Finset.le_sup_of_le (b := Finset.univ) ?_ (by simp)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩

-- `((0, 1), 2)` and `((0, 2), 1)` agree on `{0, 1}` but not on all three labels.
example : T₁.mast T₂ = 2 := by
  classical
  unfold RootedBinaryTree.mast
  refine le_antisymm (Finset.sup_le fun Y hY => ?_) ?_
  · rw [Finset.mem_filter] at hY
    by_contra h
    have hle : Y.card ≤ 3 := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin 3)
    have hY3 : Y = Finset.univ :=
      Finset.eq_univ_of_card Y (by rw [Fintype.card_fin]; omega)
    exact restrict_univ_ne (hY3 ▸ hY.2)
  · refine Finset.le_sup_of_le (b := {0, 1}) ?_ (by decide)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), restrict_01⟩

/-- The caterpillar `(((0, 1), 2), 3)`. -/
private def caterpillar : RootedBinaryTree (Finset.univ : Finset (Fin 4)) :=
  ⟦⟨node (node (node (leaf 0) (leaf 1)) (leaf 2)) (leaf 3), by decide⟩⟧

/-- The balanced tree `((0, 1), (2, 3))`. -/
private def balanced : RootedBinaryTree (Finset.univ : Finset (Fin 4)) :=
  ⟦⟨node (node (leaf 0) (leaf 1)) (node (leaf 2) (leaf 3)), by decide⟩⟧

-- The caterpillar and the balanced tree have different shapes: one Horton pruning leaves one
-- leaf of the caterpillar and two of the balanced tree.
example : caterpillar.shape ≠ balanced.shape := fun h => by
  have := congrArg (fun s => MathlibExt.Combinatorics.Horton.branchCount (some s) 2) h
  exact absurd this (by decide)

-- A `2`-blobification of the caterpillar: the cherry blob `{0, 1}` and the edge blob
-- `{2, 3} = {0, 1, 2, 3} \ {0, 1}`.
example : caterpillar.IsBlobification 2 {{0, 1}, {2, 3}} := by
  unfold RootedBinaryTree.IsBlobification RootedBinaryTree.IsBlob
  decide

-- `{0, 2} = {0, 1, 2} \ {1}` is an edge blob of the caterpillar, while `{0, 3}` is neither a
-- clade nor a difference of two clades.
example : caterpillar.IsBlob {0, 2} := by
  unfold RootedBinaryTree.IsBlob
  decide

example : ¬ caterpillar.IsBlob {0, 3} := by
  unfold RootedBinaryTree.IsBlob
  decide

/-- The uniform distribution on the trees on `{0, 1, 2}`. -/
private noncomputable def uniform₃ : PMF (RootedBinaryTree (Finset.univ : Finset (Fin 3))) :=
  letI := Fintype.ofFinite (RootedBinaryTree (Finset.univ : Finset (Fin 3)))
  haveI : Nonempty (RootedBinaryTree (Finset.univ : Finset (Fin 3))) := ⟨T₁⟩
  PMF.ofFintype (fun _ => (Fintype.card (RootedBinaryTree (Finset.univ : Finset (Fin 3))) :
      ENNReal)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

-- The uniform distribution is exchangeable.
example : RootedBinaryTree.IsExchangeable uniform₃ := fun _ _ => rfl

-- The point mass at `T₁` is not: relabelling `T₁` gives the different tree `T₂`.
example : ¬ RootedBinaryTree.IsExchangeable (PMF.pure T₁) := by
  intro h
  have h₁ := h (Equiv.swap 1 2) T₁
  rw [show Equiv.swap (1 : Fin 3) 2 • T₁ = T₂ from
    congrArg (Quotient.mk _) (Subtype.ext (by decide))] at h₁
  simp [PMF.pure_apply, T₁_ne_T₂.symm] at h₁

end MathlibExtTest.Biology.Phylogenetics.AgreementSubtrees
