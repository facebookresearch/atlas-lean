/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.AnchoredQuartetModel

/-! # Tests of the anchored quartet sampling model -/

open Domains.Biology.Phylogenetics.AnchoredQuartet
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Phylogenetics.Supertree

example : internalSides (⟨0, by simp⟩ : SplitTree (Fin 4)) = ∅ := by
  simp [internalSides]

-- Ignore the fifth label and distinguish the two pairings of the same four leaves.
example : geneQuartet (2 : Fin 5) 3 0 1 {{0, 1, 4}} ∧
    ¬ geneQuartet (1 : Fin 5) 3 0 2 {{0, 1, 4}} := by
  unfold geneQuartet DisplaysSplit
  decide

example (sample : Fin 0 → Finset (Finset (Fin 4))) :
    logAnchor (quartetFrequency sample) 2 3 0 1 = 0 := by
  simp [logAnchor, quartetFrequency]

example (G : Finset (Finset (Fin 4))) (h : geneQuartet 2 3 0 1 G) :
    quartetFrequency (fun _ : Fin 1 => G) 2 3 0 1 = 1 := by
  simp [quartetFrequency, h]
