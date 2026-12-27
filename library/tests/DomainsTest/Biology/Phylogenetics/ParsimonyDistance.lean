/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.ParsimonyDistance
import Mathlib.Tactic.NormNum

/-!
# Tests for maximum parsimony distance

Root position, a missing binary split, convexity on the lower-scoring tree, a zero-length
regraft path, and sharpness of the diameter bound on nine taxa.
-/

open Finset Phylogenetics.ParsimonySplits
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

private def parsimonyTestRoot (r : Fin 2) : RootedPhyloTree (Fin 2) where
  V := Fin 2
  G := SimpleGraph.pathGraph 2
  isTree := SimpleGraph.isTree_pathGraph_add_one 1
  root := r
  label := id
  label_injective := Function.injective_id
  degree_label := by decide
  three_le_degree v hv := (hv ⟨v, rfl⟩).elim
  two_le_degree_root hv := (hv ⟨r, rfl⟩).elim

example : parsimonyTestRoot 0 ≠ parsimonyTestRoot 1 ∧
    maximumParsimonyDistance (ofRootedPhyloTree (parsimonyTestRoot 0))
      (ofRootedPhyloTree (parsimonyTestRoot 1)) = 0 := by
  constructor
  · intro h
    have hroot := congrArg (fun T : RootedPhyloTree (Fin 2) => T.label 0 = T.root) h
    exact (by decide : (0 : Fin 2) ≠ 1) (hroot.mp rfl)
  · obtain ⟨S, f, -, hf⟩ := exists_convex_maximiser (ofRootedPhyloTree (parsimonyTestRoot 0))
      (ofRootedPhyloTree (parsimonyTestRoot 1))
    have : Nonempty S := ⟨f 0⟩
    rw [← hf, (splitParsimony_models f).1, (splitParsimony_models f).1]
    exact Nat.dist_self _

example : ∃ T U : ParsimonyTopology (Fin 6), 1 ≤ maximumParsimonyDistance T U ∧
    1 ≤ splitRegraftDistance T U ∧ ∃ f : Fin 6 → Bool,
      IsConvexCharacter T f ∧ splitParsimony T f = 1 ∧ 2 ≤ splitParsimony U f := by
  obtain ⟨T, U, hu, ht, h₂, h₃, -⟩ := parsimony_six_taxa
  have hm : ({0, 1} : Finset (Fin 6)) ∉ U.val := by rw [hu]; decide
  have ht' : ({0, 1} : Finset (Fin 6)) ∈ T.val := by rw [ht]; simp
  obtain ⟨h₁, hle⟩ := parsimony_of_missing_split ht' hm
  have hc : IsConvexCharacter T (fun x => decide (x ∈ ({0, 1} : Finset (Fin 6)))) := by
    rw [isConvexCharacter_iff, h₁, ← Fintype.coe_image_univ, Set.ncard_coe_finset]
    decide
  have h := score_gap_le_maximumParsimonyDistance T U
    (fun x => decide (x ∈ ({0, 1, 4} : Finset (Fin 6))))
  rw [h₂, h₃] at h
  have bound : 1 ≤ maximumParsimonyDistance T U := h
  exact ⟨T, U, bound, (ENat.natCast_le_natCast.mpr bound).trans (parsimony_spr_bound T U).2,
    _, hc, h₁, hle⟩

example {X : Type} [Fintype X] [DecidableEq X] (T : ParsimonyTopology X) :
    splitRegraftDistance T T = 0 := by
  exact le_antisymm (splitRegraftDistance_le_of_path (k := 0) (fun _ => T)
    (fun i => Fin.elim0 i)) bot_le

example : ∃ T U : ParsimonyTopology (Fin 3 × Fin 3), maximumParsimonyDistance T U = 4 := by
  obtain ⟨V, Z, f, -, hf, -⟩ := parsimony_state_gap 2 (by decide)
  let T := ofBinaryRestriction V (Function.Embedding.refl _)
  let U := ofBinaryRestriction Z (Function.Embedding.refl _)
  refine ⟨T, U, le_antisymm ?_ (hf.trans (score_gap_le_maximumParsimonyDistance T U f))⟩
  have h := parsimony_diameter_bound T U
  have hs : Real.sqrt 9 = 3 := by norm_num [Real.sqrt_eq_iff_eq_sq]
  norm_num [Fintype.card_prod, hs] at h
  exact_mod_cast h
