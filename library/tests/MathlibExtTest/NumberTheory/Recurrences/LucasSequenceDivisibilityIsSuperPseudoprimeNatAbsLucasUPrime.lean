/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsSuperPseudoprimeNatAbsLucasUPrime

open MetaMathlibExt

private theorem nondegenerate (L : LucasSequenceParams) (hp : L.p ≠ 0)
    (hd : 0 < L.p ^ 2 - 4 * L.q) : IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, ?_⟩
  intro α β hs hm hf
  rcases lucas_degenerate_cases L.p L.q α β hs hm (lucasU L) (lucasV L)
    ⟨rfl, rfl, lucasU_add_two L⟩ rfl rfl (lucasV_add_two L) (Or.inr hf) with
    ⟨hz, _⟩ | ⟨m, _, h⟩
  · exact L.q_ne_zero hz
  have := sq_nonneg m
  rcases h with h | h | h | h | h <;> obtain ⟨_, h₁, _, h₂⟩ := h <;> omega

private def pell : LucasSequenceParams := ⟨2, -1, by decide⟩

private def evenFibonacci : LucasSequenceParams := ⟨3, 1, by decide⟩

example : IsSuperPseudoprime evenFibonacci (IsLucasFrobeniusPseudoprime evenFibonacci) 377 := by
  exact (isSuperPseudoprime_natAbs_lucasU_prime evenFibonacci
    (nondegenerate evenFibonacci (by decide) (by decide)) (by decide)
    7 (by decide) (by decide) (by decide) (by decide)
    (by change ¬ Nat.Prime 377; norm_num)).2 (Or.inl rfl)

example : IsSuperPseudoprime pell (IsStrongLucasPseudoprime pell) 169 ∧
    IsSuperPseudoprime pell (IsLucasFrobeniusPseudoprime pell) 169 := by
  have h := isSuperPseudoprime_natAbs_lucasU_prime pell
    (nondegenerate pell (by decide) (by decide)) (by decide)
    7 (by decide) (by decide) (by decide) (by decide)
    (by change ¬ Nat.Prime 169; norm_num)
  exact ⟨h.1, h.2 (Or.inr rfl)⟩
