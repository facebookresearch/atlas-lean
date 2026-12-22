/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted
import Mathlib.Tactic.NormNum

/-!
# Maximum character probability on the two-leaf tree

Both vertices are labelled, so the proof must allow a leaf as root. Distinct states force one
change on the unique edge, while equal states force none.
-/

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

example (χ : Fin 2 → Fin 2) :
    IsGreatest {P | ∃ p, InBox (S := Fin 2) (SimpleGraph.pathGraph 2) p ∧
      P = charProb (SimpleGraph.pathGraph 2) id p χ}
      (if χ 0 = χ 1 then (1 / 2 : ℝ) else 1 / 4) := by
  classical
  let T : UnrootedPhyloTree (Fin 2) := {
    V := Fin 2
    G := SimpleGraph.pathGraph 2
    isTree := SimpleGraph.isTree_pathGraph_add_one 1
    label := id
    label_injective := Function.injective_id
    degree_eq_one_iff := by
      intro v
      exact iff_of_true ((by decide : ∀ i, (SimpleGraph.pathGraph 2).degree i = 1) v) ⟨v, rfl⟩
    three_le_degree := fun v hv => (hv ⟨v, rfl⟩).elim }
  have he : ∀ σ : Fin 2 → Fin 2, IsExtension id χ σ ↔ σ = χ :=
    fun _ => funext_iff.symm
  have hedges (edges : Fintype (SimpleGraph.pathGraph 2).edgeSet) :
      @SimpleGraph.edgeFinset (Fin 2) (SimpleGraph.pathGraph 2) edges = {s(0, 1)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton]
      decide +revert
  have hlen : charLength (SimpleGraph.pathGraph 2) id χ =
      (if χ 0 = χ 1 then 0 else 1) := by
    unfold charLength
    simp only [he, exists_eq_left, Set.ofPred_eq_eq_singleton', csInf_singleton]
    unfold changeNumber
    rw [hedges, Finset.filter_singleton]
    by_cases h : χ 0 = χ 1 <;> simp [Changed, h]
  have hmax := isGreatest_charProb_unrooted (S := Fin 2) (by decide) T χ
  change IsGreatest _ (((Fintype.card (Fin 2) : ℝ) ^
    (charLength (SimpleGraph.pathGraph 2) id χ + 1))⁻¹) at hmax
  rw [hlen] at hmax
  split <;> rename_i h <;> norm_num [h] at hmax ⊢ <;> exact hmax
