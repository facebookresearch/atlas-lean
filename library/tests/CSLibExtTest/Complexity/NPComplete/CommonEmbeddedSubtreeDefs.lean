/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CommonEmbeddedSubtreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree

open UnorderedTreeEditDistance (LabeledForest ofList)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CommonEmbeddedSubtreeInstance) :
    commonEmbeddedSubtreeDec (bitEncode i) = true ↔
      WellFormed i ∧ CommonEmbeddedSubtreeFeasible i := by
  simp [commonEmbeddedSubtreeDec, bitDecode_bitEncode]

/-- `ofList` reads parent codes: `0` for a root, `k + 1` for the parent `k`. -/
example : (ofList [(0, 1), (1, 1)]).parent ⟨0, by decide⟩ = none ∧
    (ofList [(0, 1), (1, 1)]).parent ⟨1, by decide⟩ = some ⟨0, by decide⟩ := ⟨rfl, rfl⟩

/-- A one-node tree is a rooted tree. -/
private theorem single_isTree (a : ℕ) : (ofList [(0, a)]).IsTree := by
  refine ⟨fun x h => ?_, ⟨⟨0, Nat.one_pos⟩, rfl, fun y _ => Subsingleton.elim (α := Fin 1) _ _⟩⟩
  cases h with
  | single h => exact absurd h (by fin_cases x; simp [ofList])
  | tail _ h => simp [ofList] at h

/-- A forest of roots has no proper ancestors. -/
private theorem roots_not_ancestor (x y : Fin (ofList [(0, 1), (0, 1)]).n) :
    ¬ IsAncestor (ofList [(0, 1), (0, 1)]) x y := by
  have hp : ∀ a b : Fin (ofList [(0, 1), (0, 1)]).n,
      ¬ (ofList [(0, 1), (0, 1)]).parent a = some b := by
    intro a b h
    fin_cases a <;> simp [ofList] at h
  intro h
  cases h with
  | single h => exact hp _ _ h
  | tail _ h => exact hp _ _ h

/-- In the chain `0 ← 1` (node `1` the child of node `0`), node `0` is a proper ancestor of
node `1`. -/
private theorem chain_ancestor :
    IsAncestor (ofList [(0, 1), (1, 1)]) ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  .single rfl

/-- Ancestry must be preserved in both directions: two unrelated roots do not embed into a
chain, though both nodes have the same label, because the chain relates the images. -/
example : ¬ Embeds (ofList [(0, 1), (0, 1)]) (ofList [(0, 1), (1, 1)]) := by
  rintro ⟨f, hf, -, hanc⟩
  have hne : f ⟨0, by decide⟩ ≠ f ⟨1, by decide⟩ := fun h => absurd (hf h) (by decide)
  have h0 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by decide
  rcases h0 (f ⟨0, by decide⟩) with h | h <;> rcases h0 (f ⟨1, by decide⟩) with h' | h'
  · exact hne (h.trans h'.symm)
  · exact roots_not_ancestor _ _
      ((hanc ⟨0, by decide⟩ ⟨1, by decide⟩).2 (by rw [h, h']; exact chain_ancestor))
  · exact roots_not_ancestor _ _
      ((hanc ⟨1, by decide⟩ ⟨0, by decide⟩).2 (by rw [h, h']; exact chain_ancestor))
  · exact hne (h.trans h'.symm)

/-- A tree embeds into itself. -/
private theorem embeds_refl (F : LabeledForest) : Embeds F F :=
  ⟨id, Function.injective_id, fun _ => rfl, fun _ _ => Iff.rfl⟩

/-- Two equal one-node trees share their one node. -/
private theorem same_feasible : CommonEmbeddedSubtreeFeasible ([(0, 5)], [(0, 5)], 1) :=
  ⟨ofList [(0, 5)], single_isTree 5, le_rfl, embeds_refl _, embeds_refl _⟩

/-- An embedding preserves labels: one-node trees labeled `5` and `6` share no node. -/
private theorem differ_infeasible :
    ¬ CommonEmbeddedSubtreeFeasible ([(0, 5)], [(0, 6)], 1) := by
  rintro ⟨T, -, hn, ⟨f, -, hf, -⟩, ⟨g, -, hg, -⟩⟩
  have x : Fin T.n := ⟨0, by change 1 ≤ T.n at hn; omega⟩
  have a := hf x
  have b := hg x
  rw [show f x = ⟨0, by decide⟩ from Subsingleton.elim (α := Fin 1) _ _] at a
  rw [show g x = ⟨0, by decide⟩ from Subsingleton.elim (α := Fin 1) _ _] at b
  change T.label x = 5 at a
  change T.label x = 6 at b
  omega

/-- Two one-node trees with a positive bound form a well-formed instance. -/
private theorem wellFormed_single (a b K : ℕ) (hK : 0 < K) :
    WellFormed ([(0, a)], [(0, b)], K) :=
  ⟨⟨by simp, by simp, single_isTree a, single_isTree b⟩, hK⟩

/-- The decision problem accepts two equal one-node trees with bound `1`. -/
example : commonEmbeddedSubtreeDec
    (bitEncode (([(0, 5)], [(0, 5)], 1) : CommonEmbeddedSubtreeInstance)) = true := by
  simp [commonEmbeddedSubtreeDec, bitDecode_bitEncode, wellFormed_single 5 5 1 (by decide),
    same_feasible]

/-- It rejects two well-formed one-node trees with different labels. -/
example : WellFormed ([(0, 5)], [(0, 6)], 1) ∧ commonEmbeddedSubtreeDec
    (bitEncode (([(0, 5)], [(0, 6)], 1) : CommonEmbeddedSubtreeInstance)) = false :=
  ⟨wellFormed_single 5 6 1 (by decide), by
    simp [commonEmbeddedSubtreeDec, bitDecode_bitEncode, differ_infeasible]⟩

/-- Malformed but feasible: the bound `0` is met by any common subtree, but it is not
positive; the decision problem rejects the instance only through `WellFormed`. -/
example : CommonEmbeddedSubtreeFeasible ([(0, 5)], [(0, 5)], 0) ∧ commonEmbeddedSubtreeDec
    (bitEncode (([(0, 5)], [(0, 5)], 0) : CommonEmbeddedSubtreeInstance)) = false := by
  have hw : ¬ WellFormed ([(0, 5)], [(0, 5)], 0) := fun h => absurd h.2 (by decide)
  exact ⟨⟨ofList [(0, 5)], single_isTree 5, by decide, embeds_refl _, embeds_refl _⟩,
    by simp [commonEmbeddedSubtreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: two roots are a forest, not a tree. -/
example : ¬ WellFormed ([(0, 1), (0, 1)], [(0, 1)], 1) := by
  rintro ⟨⟨-, -, ⟨-, r, -, hr⟩, -⟩, -⟩
  have a := hr ⟨0, by decide⟩ rfl
  have b := hr ⟨1, by decide⟩ rfl
  exact absurd (a.trans b.symm) (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : commonEmbeddedSubtreeDec [true] = false := by
  have h : bitDecode (α := CommonEmbeddedSubtreeInstance) [true] = none := rfl
  simp [commonEmbeddedSubtreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree
