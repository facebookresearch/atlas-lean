/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.AnchoredQuartet
import Domains.Biology.PopulationGenetics.MultispeciesCoalescent

/-! # Anchored quartet distance tests -/

open Domains.Biology.Phylogenetics.AnchoredQuartet
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Phylogenetics.Supertree Finset

-- Both shapes of four-species tree, with matching and discordant gene quartets.
example (x y : ℝ) (hy : 0 ≤ y) :
    -Real.log (geneTreeProb (caterpillar x y) (DisplaysSplit 0 1)) =
      Real.log 3 - mscTransform y ∧
    -Real.log (geneTreeProb (caterpillar x y) (DisplaysSplit 0 2)) = Real.log 3 + y := by
  rw [geneTreeProb_caterpillar_split_01, geneTreeProb_caterpillar_split_02]
  exact neg_log_quartet y hy

example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -Real.log (geneTreeProb (balanced x y) (DisplaysSplit 0 1)) =
      Real.log 3 - mscTransform (x + y) ∧
    -Real.log (geneTreeProb (balanced x y) (DisplaysSplit 0 3)) = Real.log 3 + (x + y) := by
  rw [geneTreeProb_balanced_split_01, geneTreeProb_balanced_split_03]
  exact neg_log_quartet (x + y) (add_nonneg hx hy)

-- No matching discount remains when the internal path collapses.
example : mscTransform 0 = 0 := by norm_num [mscTransform]

example (T : SplitTree (Fin 4)) : anchorEntry T 1 (Real.log 3) mscTransform 2 3 0 0 = 0 := by
  simp [anchorEntry]

-- The only two ordered anchor pairs on four leaves contribute once each.
example (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    allAnchorSum D 0 1 = D 3 2 0 1 + D 2 3 0 1 := by
  have h : (univ \ {0, 1} : Finset (Fin 4)) = {2, 3} := by decide
  have h₂ : (univ \ {0, 1, 2} : Finset (Fin 4)) = {3} := by decide
  have h₃ : (univ \ {0, 1, 3} : Finset (Fin 4)) = {2} := by decide
  rw [allAnchorSum, h, sum_insert (by decide), sum_singleton]
  simp only [anchorSum, h₂, h₃, sum_singleton]

-- A star has no positive internal split, so only the offset contributes.
example : anchorEntry (⟨0, by simp⟩ : SplitTree (Fin 4)) 1 5 mscTransform 2 3 0 1 = 5 := by
  simp [anchorEntry, quartetSpan, SplitTree.restrict, SplitTree.traceLength]

-- With one possible unordered pair, the maximum normalizes rather than sums its entries.
example : anchorMax 2 3 (fun _ _ _ _ : Fin 4 => 7) 0 1 = 2 := by
  have h : (univ \ {0, 1} : Finset (Fin 4)).offDiag = {(2, 3), (3, 2)} := by decide
  norm_num [anchorMax, h]

-- A lone possible anchor cannot be used twice in the maximum.
example (D : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : anchorMax 1 2 D 0 1 = 0 := by
  have h : (univ \ {0, 1} : Finset (Fin 3)).offDiag = ∅ := by decide
  simp [anchorMax, h]
