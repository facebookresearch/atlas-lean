/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2MemNP

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] NP membership tests

The tests decide four bit strings: the encoding of a system over four variables with a term of
three variables and a common zero; the encoding of a system over two variables with no common zero;
a bit string that writes the number of variables `2` with the code `[false]`, which decodes to `2`,
followed by the equation `x₁ + 1 = 0`; and a bit string whose only term names `x₄` twice, with the
codes `[false, false, true]` and `[false, false]` of `4`. With the bound and the
verifier that `algebraicEquationsOverGF2_mem_NP` provides, of the first two encodings exactly the
first has a certificate within the bound.
-/

namespace CSLibExtTest.Complexity.NPComplete.AlgebraicEquationsOverGF2MemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

-- `x₀x₁x₂ + x₃ = 0` and `x₀ + 1 = 0` over four variables, with the common zero `x₀ = 1`,
-- `x₁ = x₂ = x₃ = 0`.
private def mixed : AlgebraicEquationsOverGF2Instance := (4, [[[0, 1, 2], [3]], [[0], []]])

private theorem mixed_yes : algebraicEquationsOverGF2Dec (bitEncode mixed) = true := by
  have hw : WellFormed mixed := by unfold mixed WellFormed; decide
  have hf : AlgebraicEquationsOverGF2Feasible mixed := by
    unfold mixed
    exact ⟨fun x => if (x : ℕ) = 0 then 1 else 0, by simp [poly, term, var]; decide⟩
  simp [algebraicEquationsOverGF2Dec, bitDecode_bitEncode, hw, hf]

-- `x₀ + x₁ = 0` and `x₀ + x₁ + 1 = 0` over two variables have no common zero.
private def split : AlgebraicEquationsOverGF2Instance := (2, [[[0], [1]], [[0], [1], []]])

private theorem split_no : algebraicEquationsOverGF2Dec (bitEncode split) = false := by
  have hf : ¬ AlgebraicEquationsOverGF2Feasible split := by
    unfold split
    rintro ⟨u, hu⟩
    have h₁ := hu [[0], [1]] (by simp)
    have h₂ := hu [[0], [1], []] (by simp)
    simp [poly, term, var] at h₁ h₂
    rw [← add_assoc, h₁, zero_add] at h₂
    exact absurd h₂ (by decide)
  simp [algebraicEquationsOverGF2Dec, bitDecode_bitEncode, hf]

-- The number of variables `2` written as `[false]`, and the equation `x₁ + 1 = 0`, solved by
-- `x₁ = 1`.
example : algebraicEquationsOverGF2Dec
    (delimit [false] ++ bitEncode ([[[1], []]] : List (List (List ℕ)))) = true := by
  have hd : bitDecode (α := AlgebraicEquationsOverGF2Instance)
      (delimit [false] ++ bitEncode ([[[1], []]] : List (List (List ℕ)))) =
        some (2, [[[1], []]]) := by
    decide
  have hw : WellFormed ((2, [[[1], []]]) : AlgebraicEquationsOverGF2Instance) := by
    unfold WellFormed; decide
  have hf :
      AlgebraicEquationsOverGF2Feasible ((2, [[[1], []]]) : AlgebraicEquationsOverGF2Instance) :=
    ⟨fun _ => 1, by simp [poly, term, var]; decide⟩
  simp [algebraicEquationsOverGF2Dec, hd, hw, hf]

-- Five variables and the single term `x₄x₄`, whose two variables are written with the codes
-- `[false, false, true]` and `[false, false]` of `4`: the instance is malformed.
example : algebraicEquationsOverGF2Dec (delimit (Computability.encodeNat 5) ++
    delimit (delimit (delimit [false, false, true] ++ delimit [false, false]))) = false := by
  have hd : bitDecode (α := AlgebraicEquationsOverGF2Instance)
      (delimit (Computability.encodeNat 5) ++
        delimit (delimit (delimit [false, false, true] ++ delimit [false, false]))) =
        some (5, [[[4, 4]]]) := by
    decide
  have hw : ¬ WellFormed ((5, [[[4, 4]]]) : AlgebraicEquationsOverGF2Instance) := by
    unfold WellFormed; decide
  simp [algebraicEquationsOverGF2Dec, hd, hw]

-- With the bound and the verifier that NP membership provides, of the encodings of `mixed` and
-- `split` exactly the first has a certificate within the bound.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ x ∈ [bitEncode mixed, bitEncode split],
      (∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ↔ x = bitEncode mixed := by
  obtain ⟨p, R, hR, h⟩ := algebraicEquationsOverGF2_mem_NP
  have hne : bitEncode split ≠ bitEncode mixed := by decide
  refine ⟨p, R, hR, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, iff_true,
    hne, iff_false]
  exact ⟨(h _).mp mixed_yes, fun hw => by simpa [split_no] using (h _).mpr hw⟩

end CSLibExtTest.Complexity.NPComplete.AlgebraicEquationsOverGF2MemNP
