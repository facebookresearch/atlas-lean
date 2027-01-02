/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TribonacciCanonizationTermination

/-!
# Zero padding for improper Tribonacci numerals

A long prefix of ones before the separating zero increases the digit sum but not the
improper weight. Six trailing zeros therefore suffice for every word of the form $1^j02$.
The concrete input $312$ with eighteen zeros exercises the leftmost carry and both boundary
updates in three steps.
-/

namespace MathlibExtTest.TribonacciCanonizationTermination

open MetaMathlibExt

private lemma weight (j : ℕ) : tribonacciImproperWeight (List.replicate j 1 ++ [0, 2]) = 2 := by
  let p := 0 :: List.replicate j 1 ++ [0]
  have e : 0 :: (List.replicate j 1 ++ [0, 2]) = p ++ [2] := by simp [p]
  have h : p.findIdx (fun d => 2 ≤ d) = p.length := by
    apply List.findIdx_eq_length.mpr; intro a ha; simp [p] at ha; simp; omega
  have pos : (p ++ [2]).findIdx (fun d => 2 ≤ d) = p.length := by
    simp [List.findIdx_append, h, List.findIdx_cons]
  simp only [tribonacciImproperWeight, e, pos, List.take_left, List.drop_left]
  simp [p]

example (j : ℕ) : ∃ n v, tribonacciCanonizationRun n
    ((List.replicate j 1 ++ [0, 2]) ++ List.replicate 6 0) = some v ∧
    (∀ d ∈ v, d ≤ 1) ∧ ¬ [1, 1, 1] <:+: v := by
  apply tribonacciCanonizationRun_terminates _ ⟨2, by simp, le_rfl⟩; rw [weight]

example : tribonacciImproperWeight [3, 1, 2] = 6 ∧
    tribonacciCanonizationRun 3 ([3, 1, 2] ++ List.replicate 18 0) =
      some ([0, 1, 0, 0, 1, 0, 1, 0, 1] ++ List.replicate 15 0) := by decide

end MathlibExtTest.TribonacciCanonizationTermination
