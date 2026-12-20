/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityInfiniteLucasUTwoMulDivFrobeniusAndNot

/-! # Tests for Frobenius and non-Frobenius pseudoprimes of the form `U_{2m}/P`

The theorem is applied to the Fibonacci parameters `(1, -1)`, to `(3, 1)` (`Q = 1`, `P` odd)
and to `(2, -1)` (`P` even). Both conjuncts give arbitrarily large Lucas pseudoprimes that are,
respectively, Frobenius and not Frobenius pseudoprimes.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.11.
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasSequenceDivisibilityInfiniteLucasUTwoMulDivFrobeniusAndNot

open MetaMathlibExt

private theorem nondegenerate_of_positive_discriminant (L : LucasSequenceParams)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) :
    IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, fun α β hsum hprod hfin => ?_⟩
  have hu : IsLucasSequenceFirstKind L.p L.q (lucasU L) :=
    ⟨rfl, rfl, lucasU_add_two L⟩
  have h := lucas_degenerate_cases L.p L.q α β hsum hprod (lucasU L) (lucasV L)
    hu rfl rfl (fun _ => rfl) (Or.inr hfin)
  rcases h with ⟨hq, _⟩ | ⟨M, _, h⟩
  · exact L.q_ne_zero hq
  · rcases h with ⟨_, _, _, hd⟩ | ⟨_, hp, _⟩ | ⟨_, _, _, hd⟩ |
      ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
    · omega
    · exact hP hp
    · nlinarith [sq_nonneg M]
    · nlinarith [sq_nonneg M]
    · nlinarith [sq_nonneg M]

/-- The Fibonacci parameters `(1, -1)`. -/
private abbrev fib : LucasSequenceParams := ⟨1, -1, by decide⟩

/-- The parameters `(3, 1)`, with `Q = 1` and `P` odd. -/
private abbrev threeOne : LucasSequenceParams := ⟨3, 1, by decide⟩

/-- The parameters `(2, -1)`, with `P` even. -/
private abbrev twoNegOne : LucasSequenceParams := ⟨2, -1, by decide⟩

/-- Frobenius conjunct, Fibonacci parameters: there are arbitrarily large Fibonacci numbers
`|F_{2m}|`, with `m` admissible, that are Lucas and Frobenius pseudoprimes. -/
example (B : ℕ) : ∃ N m : ℕ, B < N ∧ ((m.Prime ∧ Odd m) ∨ IsLucasPseudoprime fib m) ∧
    N = (lucasU fib (2 * m)).natAbs ∧ IsLucasPseudoprime fib N ∧
      IsLucasFrobeniusPseudoprime fib N := by
  have h := (infinite_lucasU_two_mul_div_frobenius_and_not fib
    (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num)) (Or.inr rfl)
    (fun h => absurd h (by decide))).1
  obtain ⟨N, ⟨m, hm, hN, hL, hF⟩, hB⟩ := h.exists_gt B
  exact ⟨N, m, hB, hm, by simpa using hN, hL, hF⟩

/-- Non-Frobenius conjunct, Fibonacci parameters: there are arbitrarily large Fibonacci
numbers `|F_{2m}|`, with `m` admissible, that are Lucas but not Frobenius pseudoprimes. -/
example (B : ℕ) : ∃ N m : ℕ, B < N ∧ ((m.Prime ∧ Odd m) ∨ IsLucasPseudoprime fib m) ∧
    N = (lucasU fib (2 * m)).natAbs ∧ IsLucasPseudoprime fib N ∧
      ¬ IsLucasFrobeniusPseudoprime fib N := by
  have h := (infinite_lucasU_two_mul_div_frobenius_and_not fib
    (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num)) (Or.inr rfl)
    (fun h => absurd h (by decide))).2
  obtain ⟨N, ⟨m, hm, hN, hL, hF⟩, hB⟩ := h.exists_gt B
  exact ⟨N, m, hB, hm, by simpa using hN, hL, hF⟩

/-- Both conjuncts for `(P, Q) = (3, 1)`: there are infinitely many Frobenius pseudoprimes and
infinitely many Lucas pseudoprimes that are not Frobenius pseudoprimes. -/
example : {N : ℕ | IsLucasFrobeniusPseudoprime threeOne N}.Infinite ∧
    {N : ℕ | IsLucasPseudoprime threeOne N ∧ ¬ IsLucasFrobeniusPseudoprime threeOne N}.Infinite := by
  obtain ⟨h1, h2⟩ := infinite_lucasU_two_mul_div_frobenius_and_not threeOne
    (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num)) (Or.inl rfl)
    (fun _ => by decide)
  refine ⟨h1.mono ?_, h2.mono ?_⟩
  · rintro N ⟨m, -, -, -, hF⟩
    exact hF
  · rintro N ⟨m, -, -, hL, hF⟩
    exact ⟨hL, hF⟩

/-- Both conjuncts for `(P, Q) = (2, -1)`, where `P` is even: the Lucas pseudoprimes are
unbounded among both the Frobenius and the non-Frobenius pseudoprimes. -/
example (B : ℕ) : (∃ N, B < N ∧ IsLucasPseudoprime twoNegOne N ∧
      IsLucasFrobeniusPseudoprime twoNegOne N) ∧
    ∃ N, B < N ∧ IsLucasPseudoprime twoNegOne N ∧
      ¬ IsLucasFrobeniusPseudoprime twoNegOne N := by
  obtain ⟨h1, h2⟩ := infinite_lucasU_two_mul_div_frobenius_and_not twoNegOne
    (nondegenerate_of_positive_discriminant _ (by norm_num) (by norm_num)) (Or.inr rfl)
    (fun h => absurd h (by decide))
  obtain ⟨N, ⟨-, -, -, hL, hF⟩, hB⟩ := h1.exists_gt B
  obtain ⟨N', ⟨-, -, -, hL', hF'⟩, hB'⟩ := h2.exists_gt B
  exact ⟨⟨N, hB, hL, hF⟩, ⟨N', hB', hL', hF'⟩⟩

end LucasSequenceDivisibilityInfiniteLucasUTwoMulDivFrobeniusAndNot
end MathlibExtTest.NumberTheory.Recurrences
