/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # SAT reduces to CLIQUE on unit 2-interval graphs: tests -/

namespace CSLibExtTest.Complexity.NPComplete.CliqueUnitTwoIntervalHardness

open MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval
open MetaMathlibExt.BitstringEncoding

-- No edge: the complement of two isolated vertices, with the bound unchanged.
example : target 2 [] 1 = (2, [(0, 1)], 1) := by decide

-- One edge: the complement of the path `0, 2, 3, 4, 5, 1`, with the bound raised by two.
example : target 2 [(0, 1)] 1 = (6, [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4),
    (2, 4), (2, 5), (3, 5)], 3) := by decide

/-- The decision on the target instance: does the graph have `k` independent vertices? -/
private theorem dec_target {n k : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hnd : es.Nodup) (hk : 0 < k) (hkn : k ≤ n) :
    cliqueUnitTwoIntervalDec (bitEncode (target n es k)) = true ↔
      ∃ X : Finset ℕ, (∀ x ∈ X, x < n) ∧ k ≤ X.card ∧ ∀ e ∈ es, ¬(e.1 ∈ X ∧ e.2 ∈ X) := by
  simp only [cliqueUnitTwoIntervalDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (target_wellFormed hes hnd hk hkn), target_feasible_iff_nat hes, shift_iff hes]

-- An edge has one independent vertex, but not two.
example : cliqueUnitTwoIntervalDec (bitEncode (target 2 [(0, 1)] 1)) = true :=
  (dec_target (by decide) (by decide) (by decide) (by decide)).mpr
    ⟨{0}, by decide, by decide, by decide⟩

example : cliqueUnitTwoIntervalDec (bitEncode (target 2 [(0, 1)] 2)) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_target (by decide) (by decide) (by decide) (by decide)]
  rintro ⟨X, hX, hk, h⟩
  obtain rfl : X = {0, 1} := Finset.eq_of_subset_of_card_le
    (fun v hv => by have := hX v hv; simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hk
  exact h (0, 1) (by decide) (by decide)

-- The ends of a path with two edges are independent.
example : cliqueUnitTwoIntervalDec (bitEncode (target 3 [(0, 1), (1, 2)] 2)) = true :=
  (dec_target (by decide) (by decide) (by decide) (by decide)).mpr
    ⟨{0, 2}, by decide, by decide, by decide⟩

example : Cslib.Complexity.NPHard cliqueUnitTwoIntervalDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_cliqueUnitTwoInterval

end CSLibExtTest.Complexity.NPComplete.CliqueUnitTwoIntervalHardness
