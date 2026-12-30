/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.QuasiBestMatchGraph

/-!
# Tests for quasi-best matches

Check the opposite extreme to root truncation, and distinguish a tie from a preference
between two leaves of the same colour.
-/

namespace DomainsTest.Biology.Phylogenetics.QuasiBestMatch

open _root_.Biology.Phylogenetics.QuasiBestMatch
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted

example {α S : Type*} [Fintype α] [DecidableEq α] (σ : α → S)
    {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H) :
    QuasiExplains H (Digraph.emptyDigraph α) σ := by
  classical
  refine ⟨hH, fun x _ => {x}, ⟨fun x _ => ⟨hH.2.2.1 x (Finset.mem_univ _),
    Finset.mem_singleton_self _⟩, fun _ => rfl⟩, ?_⟩
  apply Digraph.ext
  funext x y
  apply propext
  refine ⟨fun h => ?_, False.elim⟩
  have hy : y ∈ lcaCluster H x y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ hmem => hmem⟩
  exact h.1.1 (congrArg σ (Finset.mem_singleton.mp (h.2 hy)).symm)

private def colour (x : Fin 3) : Bool := decide (x = 0)

private def tied : Digraph (Fin 3) := ⟨fun x y => x = 0 ∧ y ≠ 0⟩

private def prefersOne : Digraph (Fin 3) := ⟨fun x y => x = 0 ∧ y = 1⟩

example : (⟨0, 1, 2⟩ : Triplet (Fin 3)) ∈ forbiddenTriples tied colour ∧
    (⟨0, 2, 1⟩ : Triplet (Fin 3)) ∈ forbiddenTriples tied colour ∧
    (⟨0, 1, 1⟩ : Triplet (Fin 3)) ∉ forbiddenTriples tied colour := by
  simp [forbiddenTriples, tied, colour]

example : (⟨0, 1, 2⟩ : Triplet (Fin 3)) ∉ forbiddenTriples prefersOne colour ∧
    (⟨0, 1, 2⟩ : Triplet (Fin 3)) ∈ informativeTriples prefersOne colour := by
  simp [forbiddenTriples, informativeTriples, prefersOne, colour]

end DomainsTest.Biology.Phylogenetics.QuasiBestMatch
