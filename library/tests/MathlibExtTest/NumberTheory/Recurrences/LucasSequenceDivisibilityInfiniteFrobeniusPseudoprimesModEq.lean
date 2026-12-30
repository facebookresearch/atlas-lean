/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityInfiniteFrobeniusPseudoprimesModEq

/-! # Examples of Frobenius pseudoprimes in arithmetic progressions -/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasSequenceDivisibilityInfiniteFrobeniusPseudoprimesModEq

open MetaMathlibExt

private lemma discriminant_five (L : LucasSequenceParams) (h : L.p ^ 2 - 4 * L.q = 5) :
    IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, fun α β hs hp hf => ?_⟩
  have cases := lucas_degenerate_cases L.p L.q α β hs hp (lucasU L) (lucasV L)
    ⟨lucasU_zero L, lucasU_one L, lucasU_add_two L⟩ (lucasV_zero L) (lucasV_one L)
    (lucasV_add_two L) (.inr hf)
  obtain ⟨M, _, hM⟩ := cases.resolve_left fun hq => L.q_ne_zero hq.1
  rcases hM with hM | hM | hM | hM | hM
  · exact (by decide : (5 : ℤ) ≠ 0) (h.symm.trans hM.2.2.2)
  · have := hM.2.2.2
    omega
  all_goals nlinarith [sq_nonneg M, hM.2.2.2]

private def normOne : LucasSequenceParams := ⟨3, 1, by decide⟩

example : {N : ℕ | N ≡ 7 [MOD 20] ∧ IsLucasFrobeniusPseudoprime normOne N}.Infinite :=
  infinite_frobenius_pseudoprimes_modEq normOne (discriminant_five normOne (by decide))
    (Or.inl rfl) 20 7 (by decide) (by decide) (by decide)

example (B : ℕ) :
    ∃ N > B, N ≡ 3 [MOD 20] ∧ IsLucasFrobeniusPseudoprime fibonacciLucasParams N := by
  have h := infinite_frobenius_pseudoprimes_modEq fibonacciLucasParams
    (discriminant_five fibonacciLucasParams (by decide))
    (Or.inr rfl) 20 3 (by decide) (by decide) (by decide)
  obtain ⟨N, hN, hB⟩ := Set.infinite_iff_exists_gt.mp h B
  exact ⟨N, hB, hN⟩

end LucasSequenceDivisibilityInfiniteFrobeniusPseudoprimesModEq
end MathlibExtTest.NumberTheory.Recurrences
