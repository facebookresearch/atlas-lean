/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.VariationPreservingTestLabels
import Mathlib.Tactic

/-! # Simultaneous lossless labeling for statistical distance

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3(5),(7), p. 169. Vadhan defines statistical distance, identifies the half-norm and gives data processing. The cancellation identity and simultaneous labeling criterion are proved here. -/

open MathlibExt.Probability.VariationPreservingTestLabels Finset
namespace VariationPreservingTestLabelsTest

-- The three directed comparisons put an edge between every pair of observations. Keeping two
-- labels can preserve any one comparison but cannot preserve them all simultaneously.
private def delta (j i : Fin 3) : ℝ := if i=j then 1 else if i=j+1 then -1 else 0
example : ¬ ∃ f : Fin 3 → Bool, ∀ j, pos univ (delta j) =
    pos univ (fun y ↦ ∑ x with f x = y, delta j x) := by
  rintro ⟨f,h⟩; have c := (simultaneous f delta).mp h
  have edge (j : Fin 3) : f j ≠ f (j+1) := by
    apply c j <;> fin_cases j <;> norm_num [delta]
  have impossible : ∀ g : Fin 3 → Bool, ¬ (∀ j, g j ≠ g (j+1)) := by decide +kernel
  exact impossible f edge

-- Opposite signs can share a label without losing *all* of their mass: only the smaller
-- side cancels, here two of the three positive units.
example : pos (univ : Finset (Fin 2)) (![3,-2] : Fin 2 → ℝ) -
    pos (univ : Finset Unit) (fun _ ↦ (1:ℝ)) = 2 := by norm_num [pos,Fin.sum_univ_succ]

end VariationPreservingTestLabelsTest
