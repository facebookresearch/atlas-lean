/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BinaryBestMatches

/-!
# Tests for extended informative triples

Vertex zero has either one best match or two tied best matches of the other colour.
-/

namespace DomainsTest.Biology.Phylogenetics.BinaryBestMatches

open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.BinaryBestMatches
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open WantedExt.Biology.AhoTreeCharacterizationWanted

private def twoTargetColor (i : Fin 3) : Bool := i == 0

private def twoTargetGraph (tie : Bool) : Digraph (Fin 3) where
  Adj x y := twoTargetColor x ≠ twoTargetColor y ∧ (tie = true ∨ y ≠ 2)

example : (⟨0, 1, 2⟩ : Triplet (Fin 3)) ∈
    extendedInformativeTriples (twoTargetGraph false) twoTargetColor := by
  left
  simp [informativeTriples, twoTargetGraph, twoTargetColor]

example :
    (⟨0, 1, 2⟩ : Triplet (Fin 3)) ∈ forbiddenTriples (twoTargetGraph true) twoTargetColor ∧
    (⟨0, 1, 2⟩ : Triplet (Fin 3)) ∉
      extendedInformativeTriples (twoTargetGraph true) twoTargetColor ∧
    (⟨1, 2, 0⟩ : Triplet (Fin 3)) ∈
      extendedInformativeTriples (twoTargetGraph true) twoTargetColor := by
  simp [extendedInformativeTriples, informativeTriples, forbiddenTriples, twoTargetGraph,
    twoTargetColor]

-- Even though the tied graph has no informative triples, its binary explanations group 1 and 2.
example {H : Finset (Finset (Fin 3))} (hH : IsBinaryHierarchy Finset.univ H)
    (h : Explains H (twoTargetGraph true) twoTargetColor) : DisplaysTriplet H ⟨1, 2, 0⟩ := by
  apply ((binary_explains_iff_extendedTriples hH).mp h).2
  right
  simp [forbiddenTriples, twoTargetGraph, twoTargetColor]

example : IsBinaryExplainable (twoTargetGraph true) twoTargetColor := by
  have hs : IsSinkFreeColored (twoTargetGraph true) twoTargetColor := by
    unfold IsSinkFreeColored twoTargetGraph
    decide
  have hH := isHierarchy_completion (S := (Finset.univ : Finset (Fin 3))) (F := {{1, 2}})
    (by simp) (by simp) (by simp)
  have hp : ∀ a b c : Fin 3,
      (⟨a, b, c⟩ : Triplet _) ∈ extendedInformativeTriples (twoTargetGraph true) twoTargetColor →
      a ∈ ({1, 2} : Finset (Fin 3)) ∧ b ∈ ({1, 2} : Finset (Fin 3)) ∧
      c ∉ ({1, 2} : Finset (Fin 3)) := by
    simp [extendedInformativeTriples, informativeTriples, forbiddenTriples, twoTargetGraph]
    decide
  apply isBinaryExplainable_iff_extendedTriples.mpr
  exact ⟨hs, _, hH, fun t ht => ⟨{1, 2}, by simp, hp t.x t.y t.z ht⟩⟩

-- Without sink-freeness even an empty triple set need not give an explanation.
example : ¬ IsBinaryExplainable (⊥ : Digraph (Fin 3)) twoTargetColor := by
  intro he
  obtain ⟨y, _, hy⟩ := (isBinaryExplainable_iff_extendedTriples.mp he).1.2 0 1 (by decide)
  exact hy

example (G : Digraph (Fin 0)) (σ : Fin 0 → Bool) : ¬ IsBinaryExplainable G σ := by
  intro he
  obtain ⟨_, H, hH, _⟩ := isBinaryExplainable_iff_extendedTriples.mp he
  obtain ⟨x, _⟩ := (hH.2.1 _ hH.1).1
  exact Fin.elim0 x

end DomainsTest.Biology.Phylogenetics.BinaryBestMatches
