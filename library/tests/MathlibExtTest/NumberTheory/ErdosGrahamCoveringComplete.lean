/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosGrahamCoveringComplete
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.ErdosGrahamCoveringWanted

namespace MathlibExtTest.NumberTheory.ErdosGrahamCoveringComplete

/-- Positive test for `tendsto_coveredCount_div_of_coprimeDisjoint` on `{0 (mod 2), 0 (mod 3)}`. -/
example :
    Filter.Tendsto
      (fun N : ℕ => ((((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ i : Fin 2, (x : ℤ) ≡ (![0, 0] : Fin 2 → ℤ) i [ZMOD ((![2, 3] : Fin 2 → ℕ) i : ℤ)]).card :
          ℕ) : ℝ) / N)
      Filter.atTop
      (nhds (∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset.filter (fun S =>
          S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            Nat.Coprime ((![2, 3] : Fin 2 → ℕ) i) ((![2, 3] : Fin 2 → ℕ) j)),
        (-1 : ℝ) ^ (S.card + 1) / ∏ i ∈ S, ((![2, 3] : Fin 2 → ℕ) i : ℝ))) := by
  refine tendsto_coveredCount_div_of_coprimeDisjoint ![2, 3] ![0, 0]
    (fun i => by fin_cases i <;> decide) fun i j hij _ => ?_
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Positive test for `isNonIntersecting_prime_mul_prime_pow_iff_and_density` at
`p = 3, q = 2, k = 2` (`18 = 2 * 3 ^ 2` is non-intersecting). -/
example : IsNonIntersecting (2 * 3 ^ 2) := by
  have h := (isNonIntersecting_prime_mul_prime_pow_iff_and_density 3 2 2
    Nat.prime_three Nat.prime_two (by decide) (by omega)).1
  exact h.mpr (Or.inr (by omega))

/-- Positive test for `isNonIntersecting_prime_mul_prime_pow_iff_and_density` at
`p = 2, q = 3, k = 2` (`12 = 3 * 2 ^ 2` is not non-intersecting). -/
example : ¬ IsNonIntersecting (3 * 2 ^ 2) := by
  have h := (isNonIntersecting_prime_mul_prime_pow_iff_and_density 2 3 2
    Nat.prime_two Nat.prime_three (by decide) (by omega)).1
  intro hni
  have hbad := h.mp hni
  omega

/-- Positive test for the density part of `isNonIntersecting_prime_mul_prime_pow_iff_and_density`
at `p = 2, q = 3, k = 1` (`6 = 3 * 2`) with the concrete CD congruence set
`a 2 = 0, a 3 = 0, a 6 = 1`, whose density is `1 / 3 + 1 / 2 = 5 / 6`. -/
example :
    let a : ℕ → ℤ := fun d => if d = 6 then 1 else 0
    Filter.Tendsto
      (fun N : ℕ => (((@Finset.filter ℕ
        (fun x : ℕ => ∃ d ∈ (3 * 2 ^ 1 : ℕ).divisors,
          1 < d ∧ (x : ℤ) ≡ a d [ZMOD (d : ℤ)])
        (fun _ => Finset.decidableExistsAndFinset)
        (Finset.Icc 1 N)).card : ℕ) : ℝ) / N)
      Filter.atTop (nhds (5 / 6 : ℝ)) := by
  intro a
  have hCD : IsCDCongruenceSetOf (3 * 2 ^ 1) a := by
    intro d₁ hd₁ d₂ hd₂ hd₁_gt hd₂_gt hne hex
    have hdiv : (3 * 2 ^ 1 : ℕ).divisors = {1, 2, 3, 6} := by decide
    rw [hdiv] at hd₁ hd₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl | rfl <;>
      first
      | omega
      | decide
      | (obtain ⟨x, hx1, hx2⟩ := hex
         have h1 : x % 2 = 0 := by simpa [a, Int.ModEq] using hx1
         have h2 : x % 2 = 1 := by
           have h6 : x % 6 = 1 := by simpa [a, Int.ModEq] using hx2
           omega
         omega)
      | (obtain ⟨x, hx1, hx2⟩ := hex
         have h1 : x % 2 = 1 := by
           have h6 : x % 6 = 1 := by simpa [a, Int.ModEq] using hx1
           omega
         have h2 : x % 2 = 0 := by simpa [a, Int.ModEq] using hx2
         omega)
      | (obtain ⟨x, hx1, hx2⟩ := hex
         have h1 : x % 3 = 0 := by simpa [a, Int.ModEq] using hx1
         have h2 : x % 3 = 1 := by
           have h6 : x % 6 = 1 := by simpa [a, Int.ModEq] using hx2
           omega
         omega)
      | (obtain ⟨x, hx1, hx2⟩ := hex
         have h1 : x % 3 = 1 := by
           have h6 : x % 6 = 1 := by simpa [a, Int.ModEq] using hx1
           omega
         have h2 : x % 3 = 0 := by simpa [a, Int.ModEq] using hx2
         omega)
  have h := (isNonIntersecting_prime_mul_prime_pow_iff_and_density 2 3 1
    Nat.prime_two Nat.prime_three (by decide) (by omega)).2 a hCD
  have hval :
      (1 / ((3 : ℕ) : ℝ) +
        (((2 : ℕ) : ℝ) ^ 1 - 1) / (((2 : ℕ) : ℝ) ^ 1 * (((2 : ℕ) : ℝ) - 1))) = 5 / 6 := by
    norm_num
  rw [hval] at h
  exact h.congr fun N => by congr 3

/-- Negative boundary test: dropping the coprime-disjoint hypothesis `hCD` in
`tendsto_coveredCount_div_of_coprimeDisjoint` causes the formula to fail. For `d = ![2, 2]` and
`a = ![0, 0]`, the two classes coincide (both cover even integers, density `1 / 2`), whereas the
pairwise-coprime inclusion-exclusion sum equals `1 / 2 + 1 / 2 = 1 ≠ 1 / 2`. -/
example :
    let d : Fin 2 → ℕ := ![2, 2]
    let a : Fin 2 → ℤ := ![0, 0]
    (∀ i, 0 < d i) ∧
      ¬ Filter.Tendsto
        (fun N : ℕ => ((((Finset.Icc 1 N).filter fun x : ℕ =>
          ∃ i, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]).card : ℕ) : ℝ) / N)
        Filter.atTop
        (nhds (∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset.filter (fun S =>
            S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j)),
          (-1 : ℝ) ^ (S.card + 1) / ∏ i ∈ S, (d i : ℝ))) := by
  intro d a
  refine ⟨fun i => by fin_cases i <;> decide, ?_⟩
  intro hlim
  -- Compute the actual density via `tendsto_coveredCount_div_of_coprimeDisjoint` on `![2]`
  have hactual : Filter.Tendsto
      (fun N : ℕ => ((((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ i, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)]).card : ℕ) : ℝ) / N)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h1 := tendsto_coveredCount_div_of_coprimeDisjoint (![2] : Fin 1 → ℕ) (![0] : Fin 1 → ℤ)
      (fun i => by fin_cases i; decide)
      (fun i j hij _ => by fin_cases i; fin_cases j; exact absurd rfl hij)
    have hsum1 : (∑ S ∈ (Finset.univ : Finset (Fin 1)).powerset.filter (fun S =>
        S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          Nat.Coprime ((![2] : Fin 1 → ℕ) i) ((![2] : Fin 1 → ℕ) j)),
        (-1 : ℝ) ^ (S.card + 1) / ∏ i ∈ S, ((![2] : Fin 1 → ℕ) i : ℝ)) = 1 / 2 := by
      have hf : (Finset.univ : Finset (Fin 1)).powerset.filter (fun S =>
          S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            Nat.Coprime ((![2] : Fin 1 → ℕ) i) ((![2] : Fin 1 → ℕ) j)) =
          {(Finset.univ : Finset (Fin 1))} := by
        decide
      rw [hf, Finset.sum_singleton]
      norm_num
    rw [hsum1] at h1
    refine h1.congr fun N => ?_
    congr 3
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, i, hi⟩
      fin_cases i
      exact ⟨hx, 0, by simpa [a, d] using hi⟩
    · rintro ⟨hx, i, hi⟩
      fin_cases i <;> exact ⟨hx, 0, by simpa [a, d] using hi⟩
  -- Compute the pairwise-coprime sum for `d = ![2, 2]`: only `{0}` and `{1}`, sum = 1
  have hformula : (∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset.filter (fun S =>
      S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j)),
      (-1 : ℝ) ^ (S.card + 1) / ∏ i ∈ S, (d i : ℝ)) = 1 := by
    have hf : (Finset.univ : Finset (Fin 2)).powerset.filter (fun S =>
        S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (d i) (d j)) =
        {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
      decide
    rw [hf, Finset.sum_pair (by decide)]
    norm_num [d]
  rw [hformula] at hlim
  have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique hactual hlim
  norm_num at heq

end MathlibExtTest.NumberTheory.ErdosGrahamCoveringComplete
