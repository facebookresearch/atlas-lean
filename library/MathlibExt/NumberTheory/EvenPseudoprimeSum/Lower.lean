/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Upper
import Mathlib.Tactic.NormNum

/-!
# Three terms for the lower bound

Verify the defining congruences for 161038, 215326 and 2568226.
Their reciprocal sum exceeds the required lower bound. Summability
allows comparison with the full sum.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset

/-- The real sum of the reciprocals of the even pseudoprimes is
strictly greater than `11 / 1000000`. -/
theorem lower : 11 / 1000000 < ∑' n : evenPseudoprimes, 1 / (n.val : ℝ) := by
  have ha : IsEvenPseudoprime 161038 := ⟨by decide, by decide, by decide +kernel⟩
  have hb : IsEvenPseudoprime 215326 := ⟨by decide, by decide, by decide +kernel⟩
  have hc : IsEvenPseudoprime 2568226 := ⟨by decide, by decide, by decide +kernel⟩
  let a : evenPseudoprimes := ⟨161038, ha⟩
  let b : evenPseudoprimes := ⟨215326, hb⟩
  let c : evenPseudoprimes := ⟨2568226, hc⟩
  have hab : a ≠ b := fun h => by simpa [a, b] using congrArg Subtype.val h
  have hac : a ≠ c := fun h => by simpa [a, c] using congrArg Subtype.val h
  have hbc : b ≠ c := fun h => by simpa [b, c] using congrArg Subtype.val h
  refine lt_of_lt_of_le ?_ (summable.sum_le_tsum {a, b, c} (fun _ _ => by positivity))
  rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
  norm_num [a, b, c]

end MathlibExt.NumberTheory.EvenPseudoprimeSum
