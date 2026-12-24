/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumCardinalityKeyMemNP

/-!
# Tests for MINIMUM CARDINALITY KEY in NP

The theorem as stated, and what the polynomial bound `p` and the verifier `R` that it provides do
on two small instances and on an undecodable bit string: within the bound, `R` accepts some
certificate for the yes-instance and none for the no-instance or for `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCardinalityKey

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey

-- The theorem, in the form stated for the problem.
example : minimumCardinalityKeyDec ∈ Cslib.Complexity.NP := minimumCardinalityKey_mem_NP

-- The two instances below are those of the tests of the definitions,
-- `CSLibExtTest/Complexity/NPComplete/MinimumCardinalityKeyDefs.lean`.

/-- Under `0 → {1, 2}` the single attribute `0` is a key of the three attributes. -/
private abbrev yesInstance : MinimumCardinalityKeyInstance := (3, [([0], [1, 2])], 1)

/-- Under `0 → 1` every key of the three attributes contains `0` and `2`. -/
private abbrev noInstance : MinimumCardinalityKeyInstance := (3, [([0], [1])], 1)

/-- The answers of the decision problem: yes on `yesInstance`, and no on `noInstance` and on the bit
string `[true]`, which decodes to no instance. -/
private theorem answers :
    minimumCardinalityKeyDec (bitEncode yesInstance) = true ∧
      minimumCardinalityKeyDec (bitEncode noInstance) = false ∧
      minimumCardinalityKeyDec [true] = false := by
  have hno : ¬ MinimumCardinalityKeyFeasible noInstance := by
    rintro ⟨K, hK, hsk⟩
    revert hsk
    revert K
    decide
  have hd : bitDecode (α := MinimumCardinalityKeyInstance) [true] = none := rfl
  refine ⟨?_, by simp [minimumCardinalityKeyDec, bitDecode_bitEncode, hno],
    by simp [minimumCardinalityKeyDec, hd]⟩
  simp only [minimumCardinalityKeyDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, {0}, by decide, by decide⟩

-- The bound `p` and the verifier `R` of the theorem: within `p (|x|)`, `R` accepts some
-- certificate for the yes-instance, and none for the no-instance or for `[true]`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInstance).length ∧
      R (bitEncode yesInstance, w) = true) ∧
    (¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode noInstance).length ∧
      R (bitEncode noInstance, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval [true].length ∧ R ([true], w) = true := by
  obtain ⟨p, R, -, h⟩ := minimumCardinalityKey_mem_NP
  obtain ⟨hy, hn, hb⟩ := answers
  refine ⟨p, R, (h _).1 hy, fun hw => ?_, fun hw => ?_⟩
  · simpa [hn] using (h _).2 hw
  · simpa [hb] using (h _).2 hw

end CSLibExtTest.Complexity.NPComplete.MinimumCardinalityKey
