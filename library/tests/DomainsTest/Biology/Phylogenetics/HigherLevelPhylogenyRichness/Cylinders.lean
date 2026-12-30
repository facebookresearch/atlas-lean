/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness.Cylinders

/-! # Repeated age tests and zero-length cylinders -/

open MeasureTheory WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

example {k : ℕ} (S : Skyline k) (x t : ℝ) (hs : ValidSkyline S x) (ht : 0 ≤ t)
    (J : Set ℝ) (hJ : MeasurableSet J) :
    noiseLaw {u | hits [J, J] (reconstructedTree S t u)} =
      ENNReal.ofReal (S.tip t * S.mass J t ^ 2) := by
  rw [cylinder_law hs ht _ (by simpa using hJ)]
  simp [boxes, sq]

example {k : ℕ} (S : Skyline k) (x : ℝ) (hs : ValidSkyline S x) :
    survivingLineageLaw S 0 {u | speciesCount (reconstructedTree S 0 u) = 1} = 1 := by
  simpa [Skyline.ratio, Skyline.scale] using (count_law hs le_rfl).2.2 1 le_rfl
