/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SemigroupPrimes.Hyperbola

/-! # Logarithmic weights on the geometric cover -/

open Finset Real MetaMathlibExt.SemigroupPrimes

example {z T : ℝ} (hz : 0 ≤ z) (hT : 0 < T) :
    pairs z T ⊆ cover z T 1 ∧ cover z T 1 ⊆ pairs z (2 * T) := by
  refine ⟨pairs_subset hz hT one_pos, ?_⟩
  convert cover_subset hz hT.le one_pos using 2
  norm_num

example (z T : ℝ) :
    (∑ x ∈ pairs z T, (ArithmeticFunction.vonMangoldt x.1 : ℂ)) =
      (∑ n ∈ sifted z ⌊T⌋₊, (log n : ℂ)) -
        ∑ n ∈ sifted z ⌊T⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) := by
  simpa [pairWeight] using sum_pairs z T (fun _ => 1)
