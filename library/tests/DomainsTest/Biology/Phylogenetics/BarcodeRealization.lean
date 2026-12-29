/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.BarcodeRealization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the tree realization number of a barcode

The barcode `{[0, ∞), [1, 5), [2, 4)}`: its indices are `1` and `2`, and the product of the left
inversion counts of its permutation type is `2`. Two realizations, the bar `[2, 4)` merging into
either older branch at height `4`, are generic merge trees with this barcode by the elder rule,
and they are not isomorphic. The strict barcode
`{[0, ∞), [1, 3), [3, 5)}` has a death equal to a birth, and no generic merge tree has it as
barcode. The first realization has `3` leaves. The trees with leaves at `0`, `1` merging at `2`
and at `3`, `5` merging at `7` are combinatorially equivalent; the tree with leaves at `1`, `2`
merging at `5` and its translate by `2` are combinatorially equivalent and not isomorphic; and the
two realizations above are not combinatorially equivalent.
-/

namespace Domains.Biology.Phylogenetics.BarcodeRealization.Tests

open Domains.Biology.Phylogenetics.BarcodeRealization MetaMathlibExt.LeftInversionVector

/-- The barcode `{[0, ∞), [1, 5), [2, 4)}`. -/
private noncomputable def nested : StrictBarcode 2 where
  birth := ![0, 1, 2]
  death := ![5, 4]
  birth_strictMono := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i <;> norm_num
  death_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  birth_lt_death := by
    intro i
    fin_cases i <;> norm_num

private theorem nested_index_zero : nested.index 0 = 1 := by
  simp only [StrictBarcode.index_def, nested]
  rw [Finset.card_eq_zero.mpr]
  ext k
  fin_cases k <;> simp

private theorem nested_index_one : nested.index 1 = 2 := by
  simp only [StrictBarcode.index_def, nested]
  rw [Finset.card_eq_one.mpr ⟨0, ?_⟩]
  ext k
  fin_cases k <;> norm_num

/-- The product of the indices of `{[0, ∞), [1, 5), [2, 4)}` is `2`. -/
example : ∏ j, nested.index j = 2 := by
  simp [Fin.prod_univ_two, nested_index_zero, nested_index_one]

/-- So is the product of the left inversion counts of its permutation type. -/
example : leftInversionProd nested.permType = 2 := by
  simp [← nested.prod_index_eq_leftInversionProd, Fin.prod_univ_two, nested_index_zero,
    nested_index_one]

/-- The bar `[2, 4)` merges into the branch born at `1`. -/
private def mergeIntoOne : MergeTree :=
  .node 5 (.node 4 (.leaf 1) (.leaf 2)) (.leaf 0)

/-- The bar `[2, 4)` merges into the branch born at `0`. -/
private def mergeIntoZero : MergeTree :=
  .node 5 (.leaf 1) (.node 4 (.leaf 0) (.leaf 2))

private theorem finiteBars_nested : nested.finiteBars = {(1, 5), (2, 4)} := by
  simp [StrictBarcode.finiteBars_def, nested, Fin.univ_val_map]
  rfl

/-- Both trees have the barcode `{[0, ∞), [1, 5), [2, 4)}` by the elder rule. -/
example : mergeIntoOne.elderBars = (0, {(2, 4), (1, 5)}) ∧
    mergeIntoZero.elderBars = (0, {(2, 4), (1, 5)}) := by
  norm_num [MergeTree.elderBars_node, MergeTree.elderBars_leaf, mergeIntoOne, mergeIntoZero]

private theorem realizes_mergeIntoOne : mergeIntoOne.Realizes nested := by
  refine (MergeTree.realizes_iff _ _).mpr ⟨(MergeTree.isGeneric_iff _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · norm_num [MergeTree.descending_node, MergeTree.descending_leaf, MergeTree.top_node,
      MergeTree.top_leaf, mergeIntoOne]
  · norm_num [MergeTree.heights_node, MergeTree.heights_leaf, mergeIntoOne]
  · norm_num [MergeTree.elderBars_node, MergeTree.elderBars_leaf, mergeIntoOne, nested]
  · rw [finiteBars_nested]
    norm_num [MergeTree.elderBars_node, MergeTree.elderBars_leaf, mergeIntoOne]
    exact Multiset.cons_swap _ _ _

private theorem realizes_mergeIntoZero : mergeIntoZero.Realizes nested := by
  refine (MergeTree.realizes_iff _ _).mpr ⟨(MergeTree.isGeneric_iff _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · norm_num [MergeTree.descending_node, MergeTree.descending_leaf, MergeTree.top_node,
      MergeTree.top_leaf, mergeIntoZero]
  · norm_num [MergeTree.heights_node, MergeTree.heights_leaf, mergeIntoZero]
  · norm_num [MergeTree.elderBars_node, MergeTree.elderBars_leaf, mergeIntoZero, nested]
  · rw [finiteBars_nested]
    norm_num [MergeTree.elderBars_node, MergeTree.elderBars_leaf, mergeIntoZero]
    exact Multiset.cons_swap _ _ _

/-- Isomorphic trees have the same top height. -/
private theorem top_eq_of_iso {T T' : MergeTree} (h : MergeTree.Iso T T') : T.top = T'.top := by
  cases h <;> simp only [MergeTree.top_leaf, MergeTree.top_node]

/-- The two realizations are not isomorphic. -/
example : ¬ MergeTree.Iso mergeIntoOne mergeIntoZero := by
  -- In one the leaf `0` hangs from the vertex at `5`, in the other from the vertex at `4`.
  intro h
  cases h with
  | node h₁ _ => cases h₁
  | swap _ h₂ =>
    have := top_eq_of_iso h₂
    norm_num [MergeTree.top_leaf] at this

/-- The strict barcode `{[0, ∞), [1, 3), [3, 5)}`, whose first death equals its last birth. -/
private noncomputable def touching : StrictBarcode 2 where
  birth := ![0, 1, 3]
  death := ![3, 5]
  birth_strictMono := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i <;> norm_num
  death_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  birth_lt_death := by
    intro i
    fin_cases i <;> norm_num

/-- It fails the counting formulas' hypothesis: a death equals a birth. -/
example : ¬ ∀ i j, touching.death i ≠ touching.birth j :=
  fun h => h 0 2 (by norm_num [touching])

/-- The heights of a merge tree are its oldest birth and the births and the deaths of its bars by
the elder rule. -/
private theorem heights_eq (T : MergeTree) :
    (T.heights : Multiset ℝ) =
      {T.elderBars.1} + (T.elderBars.2.map Prod.fst + T.elderBars.2.map Prod.snd) := by
  induction T with
  | leaf h => simp [MergeTree.heights_leaf, MergeTree.elderBars_leaf]
  | node h l r ihl ihr =>
    have hmm : ({min l.elderBars.1 r.elderBars.1} + {max l.elderBars.1 r.elderBars.1} :
        Multiset ℝ) = {l.elderBars.1} + {r.elderBars.1} := by
      rcases le_total l.elderBars.1 r.elderBars.1 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
    simp only [MergeTree.heights_node, MergeTree.elderBars_node, ← Multiset.coe_add,
      ← Multiset.cons_coe,
      ihl, ihr, Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add]
    calc _ = ({l.elderBars.1} + {r.elderBars.1}) +
          (l.elderBars.2.map Prod.fst + r.elderBars.2.map Prod.fst) +
          (l.elderBars.2.map Prod.snd + r.elderBars.2.map Prod.snd) + {h} := by abel
      _ = ({min l.elderBars.1 r.elderBars.1} + {max l.elderBars.1 r.elderBars.1}) +
          (l.elderBars.2.map Prod.fst + r.elderBars.2.map Prod.fst) +
          (l.elderBars.2.map Prod.snd + r.elderBars.2.map Prod.snd) + {h} := by rw [hmm]
      _ = _ := by abel

/-- Its tree realization number is `0`. -/
example : treeRealizationNumber touching = 0 := by
  suffices h : {c : Quot MergeTree.Iso | ∃ T, Quot.mk _ T = c ∧ T.Realizes touching} = ∅ by
    rw [treeRealizationNumber_def, h, Set.ncard_empty]
  refine Set.eq_empty_of_forall_notMem fun c ⟨T, _, hR⟩ => ?_
  obtain ⟨hgen, h0, hbars⟩ := (MergeTree.realizes_iff _ _).mp hR
  obtain ⟨-, hnd⟩ := (MergeTree.isGeneric_iff _).mp hgen
  have hfin : touching.finiteBars = {(1, 3), (3, 5)} := by
    simp [StrictBarcode.finiteBars_def, touching, Fin.univ_val_map]
    rfl
  have hh := heights_eq T
  rw [h0, hbars, hfin] at hh
  have := Multiset.coe_nodup.mpr hnd
  rw [hh] at this
  norm_num [touching, Multiset.nodup_cons, Multiset.insert_eq_cons] at this

/-- Both realize the barcode. -/
example : mergeIntoOne.Realizes nested ∧ mergeIntoZero.Realizes nested :=
  ⟨realizes_mergeIntoOne, realizes_mergeIntoZero⟩

/-! ### Combinatorial equivalence -/

-- Every merge tree is isomorphic to itself.
private theorem iso_refl : ∀ T : MergeTree, MergeTree.Iso T T
  | .leaf h => .leaf h
  | .node _ l r => .node (iso_refl l) (iso_refl r)

/-- The first realization has `3` leaves. -/
example : mergeIntoOne.numLeaves = 3 := by
  simp [mergeIntoOne, MergeTree.numLeaves_node, MergeTree.numLeaves_leaf]

/-- The trees with leaves at `0` and `1` merging at `2`, and with leaves at `3` and `5` merging at
`7`, are combinatorially equivalent; the first has `2` leaves. -/
example : MergeTree.CombinatoriallyEquivalent (.node 2 (.leaf 0) (.leaf 1))
      (.node 7 (.leaf 3) (.leaf 5)) ∧
    (MergeTree.node 2 (.leaf 0) (.leaf 1)).numLeaves = 2 := by
  refine ⟨(MergeTree.combinatoriallyEquivalent_iff _ _).mpr
    ⟨fun x => 2 * x + 3, fun x => x + 5, fun a b hab => by simp only; linarith,
      fun a b hab => by simp only; linarith, ?_⟩, ?_⟩
  · simp only [MergeTree.mapHeights_node, MergeTree.mapHeights_leaf]
    norm_num
    exact iso_refl _
  · simp [MergeTree.numLeaves_node, MergeTree.numLeaves_leaf]

-- Isomorphic leaves have equal heights.
private theorem height_eq_of_iso_leaf {h h' : ℝ} (hi : MergeTree.Iso (.leaf h) (.leaf h')) :
    h = h' := by
  cases hi; rfl

-- No internal vertex is isomorphic to a leaf.
private theorem not_iso_node_leaf {h h' : ℝ} {l r : MergeTree}
    (hi : MergeTree.Iso (.node h l r) (.leaf h')) : False := by
  cases hi

-- Isomorphic internal vertices match their subtrees in the same or in the exchanged order.
private theorem iso_node_cases {h h' : ℝ} {l r l' r' : MergeTree}
    (hi : MergeTree.Iso (.node h l r) (.node h' l' r')) :
    (MergeTree.Iso l l' ∧ MergeTree.Iso r r') ∨ (MergeTree.Iso l r' ∧ MergeTree.Iso r l') := by
  cases hi with
  | node a b => exact Or.inl ⟨a, b⟩
  | swap a b => exact Or.inr ⟨a, b⟩

/-- The tree with leaves at `1` and `2` merging at `5` and its translate by `2` are combinatorially
equivalent and not isomorphic. -/
example : MergeTree.CombinatoriallyEquivalent (.node 5 (.leaf 1) (.leaf 2))
      (.node 7 (.leaf 3) (.leaf 4)) ∧
    ¬ MergeTree.Iso (.node 5 (.leaf 1) (.leaf 2)) (.node 7 (.leaf 3) (.leaf 4)) := by
  refine ⟨(MergeTree.combinatoriallyEquivalent_iff _ _).mpr
    ⟨fun x => x + 2, fun x => x + 2, fun a b hab => by simp only; linarith,
      fun a b hab => by simp only; linarith, ?_⟩, fun h => ?_⟩
  · simp only [MergeTree.mapHeights_node, MergeTree.mapHeights_leaf]
    norm_num
    exact iso_refl _
  · -- Isomorphic trees have the same top height, and `5 ≠ 7`.
    have := top_eq_of_iso h
    norm_num [MergeTree.top_node] at this

/-- The two realizations of `{[0, ∞), [1, 5), [2, 4)}` are not combinatorially equivalent. -/
example : ¬ MergeTree.CombinatoriallyEquivalent mergeIntoOne mergeIntoZero := by
  -- An isomorphism would send a leaf to a leaf of a different height order.
  rw [MergeTree.combinatoriallyEquivalent_iff]
  rintro ⟨f, g, hf, -, h⟩
  simp only [mergeIntoOne, mergeIntoZero, MergeTree.mapHeights_node, MergeTree.mapHeights_leaf]
    at h
  rcases iso_node_cases h with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · exact not_iso_node_leaf h₁
  · have e₀ := height_eq_of_iso_leaf h₂
    rcases iso_node_cases h₁ with ⟨a, -⟩ | ⟨a, b⟩
    · have e₁ := height_eq_of_iso_leaf a
      have := hf (show (0 : ℝ) < 1 by norm_num)
      linarith
    · have e₁ := height_eq_of_iso_leaf a
      have e₂ := height_eq_of_iso_leaf b
      have := hf (show (1 : ℝ) < 2 by norm_num)
      linarith

end Domains.Biology.Phylogenetics.BarcodeRealization.Tests
