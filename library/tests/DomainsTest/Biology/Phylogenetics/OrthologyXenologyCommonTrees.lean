/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.OrthologyXenologyCommonTrees
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for common trees explaining orthology and xenology maps

Three genes on the tree `((0, 1), 2)`: a duplication at the cherry `{0, 1}` and a speciation at the
root explain the orthology map in which only `0` and `1` are paralogs, and one transfer, on the edge
into gene `1`, explains the xenology map in which gene `1` is xenologous to the two others. The star
tree on the same genes explains the same xenology map, and the binary tree, which refines it,
inherits its labels. Conditions (C) and (C1) hold for the speciations, and (C1) fails for the
duplications. On the tree `((0, 1), (2, 3))` with transfers on the two edges below the root, the
example of the source's Section 4 (not read; unverified), every gene has a sibling to which its
transfer map is empty, but condition (C) fails.

For the cost model: the input layout `Cost.input` for two genes and one colour, word by word; with
no genes, the input memory meets the output specification `Cost.Outputs`; and `Cost.Outputs`
forces word `0` to be `1` for one gene and `0` for two genes and a map to labels with
$\delta(0, 1) \ne \delta(1, 0)$, and, for two genes and a constant map to labels when the pair is
tree-like, word `1`, the number of clusters listed in the later blocks, to be `3`.
-/

namespace DomainsTest.Biology.Phylogenetics.OrthologyXenologyCommonTrees

open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.OrthologyXenologyCommonTrees
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children mem_children)

/-- Speciation and duplication events. -/
inductive Event
  | speciation
  | duplication
  deriving DecidableEq

/-- The tree `((0, 1), 2)` on three genes, by its clusters. -/
def tree : Finset (Finset (Fin 3)) := {Finset.univ, {0, 1}, {0}, {1}, {2}}

/-- The star tree on three genes, by its clusters. -/
def star : Finset (Finset (Fin 3)) := {Finset.univ, {0}, {1}, {2}}

theorem isHierarchy_tree : IsHierarchy Finset.univ tree :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- A duplication at the cherry `{0, 1}` and a speciation elsewhere. -/
def events : Finset (Fin 3) → Event := fun C => if C = {0, 1} then .duplication else .speciation

/-- Genes `0` and `1` are paralogs; every other pair is orthologous. -/
def orthology : Fin 3 → Fin 3 → Event :=
  fun x y => if ({x, y} : Finset (Fin 3)) = {0, 1} then .duplication else .speciation

theorem explainsSymbols_orthology : ExplainsSymbols tree events orthology := by
  unfold ExplainsSymbols
  decide

/-- One transfer, on the edge into gene `1`. -/
def transfers : Finset (Fin 3) → Finset Unit := fun C => if C = {1} then {()} else ∅

/-- Gene `1` is xenologous to the two other genes, seen from either of them. -/
def xenology : Fin 3 → Fin 3 → Finset Unit := fun _ y => if y = 1 then {()} else ∅

theorem explainsTransfers_xenology : ExplainsTransfers tree transfers xenology := by
  unfold ExplainsTransfers
  decide

example : IsTreeLike orthology xenology :=
  ⟨tree, events, transfers, isHierarchy_tree, explainsSymbols_orthology,
    explainsTransfers_xenology⟩

example : IsSymbolicUltrametric orthology := ⟨by decide, by decide, by decide⟩

/-- The map $x + y$ on three genes is not a symbolic ultrametric. -/
example : ¬IsSymbolicUltrametric fun x y : Fin 3 => x.val + y.val := fun h =>
  absurd (h.2.2 0 1 2 (by decide) (by decide) (by decide)) (by decide)

/-- The vertex label at the cherry is forced. -/
example (t : Finset (Fin 3) → Event) (h : ExplainsSymbols tree t orthology) :
    t {0, 1} = .duplication :=
  ExplainsSymbols.eq_of_two_le_card isHierarchy_tree h explainsSymbols_orthology (by decide)
    (by decide)

example : ExplainsTransfers star transfers xenology := by
  unfold ExplainsTransfers
  decide

/-- The binary tree refines the star tree and explains the xenology map with inherited labels. -/
example : ExplainsTransfers tree (fitchExtension star transfers) xenology :=
  explainsTransfers_fitchExtension (by decide) (by unfold ExplainsTransfers; decide)

/-- The star tree, a coarsening of the binary tree, cannot carry the duplication. -/
example : ¬∃ t : Finset (Fin 3) → Event, ExplainsSymbols star t orthology := by
  rintro ⟨t, h⟩
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have hl : ∀ x y : Fin 3, x ≠ y → Domains.Biology.Phylogenetics.RobinsonFouldsLCA.lcaCluster
      Finset.univ star {x, y} = Finset.univ := by decide
  rw [hl 0 1 (by decide)] at h01
  rw [hl 0 2 (by decide), h01] at h02
  exact absurd h02 (by decide)

/-- The edge labels of the example carry one colour in all. -/
example : labelWeight tree transfers = 1 := by decide

/-- The star tree with the same edge labels is refined by the binary tree. -/
example : LabelRefines star transfers tree transfers := by
  unfold LabelRefines
  decide

/-- Every inner vertex of the example has a child whose edge carries no transfer. -/
theorem satisfiesC_tree : SatisfiesC tree transfers := by
  simp only [SatisfiesC, mem_children]
  decide

/-- No transfer leaves a speciation. -/
theorem satisfiesC1_speciation : SatisfiesC1 tree events transfers {.speciation} := by
  simp only [SatisfiesC1, mem_children]
  decide

/-- The transfer into gene `1` leaves the duplication. -/
example : ¬SatisfiesC1 tree events transfers {.duplication} := by
  simp only [SatisfiesC1, mem_children]
  decide

example : IsConstrainedTreeLike {.speciation} orthology xenology :=
  ⟨tree, events, transfers, isHierarchy_tree, explainsSymbols_orthology,
    explainsTransfers_xenology, satisfiesC_tree, satisfiesC1_speciation⟩

/-- The tree `((0, 1), (2, 3))` on four genes, by its clusters. -/
def pairTree : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, Finset.univ}

/-- Transfers on the two edges below the root. -/
def rootTransfers : Finset (Fin 4) → Finset Unit :=
  fun C => if C = {0, 1} ∨ C = {2, 3} then {()} else ∅

/-- Every gene is xenologous to the two genes of the other cherry, seen from either side. -/
def pairXenology : Fin 4 → Fin 4 → Finset Unit :=
  fun x y => if (x.val < 2) = (y.val < 2) then ∅ else {()}

example : ExplainsTransfers pairTree rootTransfers pairXenology := by
  unfold ExplainsTransfers
  decide

/-- Each gene has a sibling to which its transfer map is empty. -/
example : ∀ x : Fin 4, ∃ y, y ≠ x ∧ pairXenology x y = ∅ := by decide

/-- Yet condition (C) fails for these edge labels. -/
example : ¬SatisfiesC pairTree rootTransfers := by
  simp only [SatisfiesC, mem_children]
  decide

/-- A map to labels on two genes. -/
def labels₂ : Fin 2 → Fin 2 → ℕ := fun x y => 10 * x.val + y.val + 7

/-- A map to sets of one colour on two genes: only the pair $(1, 0)$ carries the colour. -/
def colours₂ : Fin 2 → Fin 2 → Finset (Fin 1) := fun x y => if x = 1 ∧ y = 0 then {0} else ∅

/-- Words `0` and `1` of the input hold the numbers of genes and of colours. -/
example : Cost.input labels₂ colours₂ 0 = 2 ∧ Cost.input labels₂ colours₂ 1 = 1 := by
  simp [Cost.input_def]

/-- Words `2` to `5` hold the labels of the pairs $(0, 0)$, $(0, 1)$, $(1, 0)$ and $(1, 1)$. -/
example : Cost.input labels₂ colours₂ 2 = 7 ∧ Cost.input labels₂ colours₂ 3 = 8 ∧
    Cost.input labels₂ colours₂ 4 = 17 ∧ Cost.input labels₂ colours₂ 5 = 18 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Cost.input_def, Fin.sum_univ_two, labels₂, colours₂] <;>
    norm_num

/-- Words `6` to `9` hold the colour indicators of the four pairs: only word `8`, for the pair
$(1, 0)$, holds `1`. -/
example : Cost.input labels₂ colours₂ 6 = 0 ∧ Cost.input labels₂ colours₂ 7 = 0 ∧
    Cost.input labels₂ colours₂ 8 = 1 ∧ Cost.input labels₂ colours₂ 9 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Cost.input_def, Fin.sum_univ_two, labels₂, colours₂]
  decide

/-- With no genes no pair of maps is tree-like. -/
theorem not_isTreeLike_zero {c : ℕ} (δ : Fin 0 → Fin 0 → ℕ) (ε : Fin 0 → Fin 0 → Finset (Fin c)) :
    ¬IsTreeLike δ ε := by
  rintro ⟨H, t, l, hH, -, -⟩
  exact Finset.not_nonempty_empty ((hH.2.1 Finset.univ hH.1).1.mono (by simp))

/-- With no genes, the input memory meets the output specification. -/
example {c : ℕ} (δ : Fin 0 → Fin 0 → ℕ) (ε : Fin 0 → Fin 0 → Finset (Fin c)) :
    Cost.Outputs δ ε (Cost.input δ ε) := by
  refine Cost.outputs_iff.mpr ⟨Or.inl (by simp [Cost.input_def]),
    ⟨fun h => ?_, fun h => absurd h (not_isTreeLike_zero δ ε)⟩,
    fun h => absurd h (not_isTreeLike_zero δ ε)⟩
  simp [Cost.input_def] at h

/-- For one gene, a correct output has word `0` equal to `1`. -/
example {c : ℕ} (δ : Fin 1 → Fin 1 → ℕ) (ε : Fin 1 → Fin 1 → Finset (Fin c)) (mem : ℕ → ℝ)
    (h : Cost.Outputs δ ε mem) : mem 0 = 1 := by
  refine (Cost.outputs_iff.mp h).2.1.mpr ⟨{Finset.univ}, fun _ => 0, fun _ => ∅, ?_, ?_, ?_⟩
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · intro C hC
      simp only [Finset.mem_singleton] at hC
      subst hC
      exact ⟨Finset.univ_nonempty, le_rfl⟩
    · intro x _
      have hx : ({x} : Finset (Fin 1)) = Finset.univ := by
        ext y
        simp [Fin.fin_one_eq_zero y, Fin.fin_one_eq_zero x]
      simp [hx]
    · intro C hC D hD
      simp only [Finset.mem_singleton] at hC hD
      subst hC
      subst hD
      exact Or.inl le_rfl
  · intro x y hxy
    exact absurd (Subsingleton.elim x y) hxy
  · intro x y hxy
    exact absurd (Subsingleton.elim x y) hxy

/-- For two genes and a map $\delta$ to labels with $\delta(0, 1) \ne \delta(1, 0)$, a correct
output has word `0` equal to `0`. -/
example {c : ℕ} (δ : Fin 2 → Fin 2 → ℕ) (hδ : δ 0 1 ≠ δ 1 0) (ε : Fin 2 → Fin 2 → Finset (Fin c))
    (mem : ℕ → ℝ) (h : Cost.Outputs δ ε mem) : mem 0 = 0 := by
  have hn : ¬IsTreeLike δ ε := by
    rintro ⟨H, t, l, -, ht, -⟩
    have h01 := ht 0 1 (by decide)
    have h10 := ht 1 0 (by decide)
    have hsw : ({1, 0} : Finset (Fin 2)) = {0, 1} := by decide
    rw [hsw, h01] at h10
    exact hδ h10
  rcases (Cost.outputs_iff.mp h).1 with h0 | h1
  · exact h0
  · exact absurd ((Cost.outputs_iff.mp h).2.1.mp h1) hn

/-- The only hierarchy on two genes is that of the cherry. -/
theorem isHierarchy_two {H : Finset (Finset (Fin 2))} (hH : IsHierarchy Finset.univ H) :
    H = {Finset.univ, {0}, {1}} := by
  obtain ⟨hU, hne, hsing, -⟩ := hH
  have hemp : (∅ : Finset (Fin 2)) ∉ H := fun h => Finset.not_nonempty_empty (hne ∅ h).1
  ext C
  constructor
  · intro hC
    have key : ∀ D : Finset (Fin 2), D = ∅ ∨ D = {0} ∨ D = {1} ∨ D = Finset.univ := by decide
    rcases key C with rfl | rfl | rfl | rfl
    · exact absurd hC hemp
    all_goals simp
  · intro hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact hU
    · exact hsing 0 (Finset.mem_univ _)
    · exact hsing 1 (Finset.mem_univ _)

/-- For two genes and a constant map to labels, when the pair is tree-like, a correct output has
word `0` equal to `1` and word `1`, the number of clusters listed in the later blocks, equal to
`3`. -/
example {c : ℕ} (a : ℕ) (mem : ℕ → ℝ) (ε : Fin 2 → Fin 2 → Finset (Fin c))
    (h : Cost.Outputs (fun _ _ : Fin 2 => a) ε mem) (htl : IsTreeLike (fun _ _ : Fin 2 => a) ε) :
    mem 0 = 1 ∧ mem 1 = 3 := by
  have h' := Cost.outputs_iff.mp h
  refine ⟨h'.2.1.mpr htl, ?_⟩
  obtain ⟨H, t, l, hLR, m, f, hm, hf, himg, -⟩ := h'.2.2 htl
  have hcard : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  rw [himg, isHierarchy_two hLR.1] at hcard
  rw [hm, ← hcard]
  have h3 : ({Finset.univ, {0}, {1}} : Finset (Finset (Fin 2))).card = 3 := by decide
  rw [h3]
  norm_num

end DomainsTest.Biology.Phylogenetics.OrthologyXenologyCommonTrees
