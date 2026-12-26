/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.NumberTheory.KFull
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.QuadraticForms.PellTypeSolutionMulUnit

/-!
# Walker's theorem on consecutive powerful numbers

We construct arbitrarily large consecutive powerful natural numbers, neither of which
is a square. We use positive solutions of $8x^2 - 23^3 y^2 = 1$, starting at $(39,1)$
and composing with the norm-one unit $(24335,78)$ for $8 \cdot 23^3 = 46^3$.

## References

- David T. Walker, *Consecutive integer pairs of powerful numbers and related Diophantine
  equations*, The Fibonacci Quarterly **14** (1976), no. 2, 111–116. We use the Pell unit
  from §2, Example (1) (with the second coordinate rescaled), and the composition step of
  §3, Lemma 3.3. The infinitude assertion is a consequence of the Type II construction
  in §3, Theorem 3.5 and the example following it.
  https://www.fq.math.ca/Scanned/14-2/walker.pdf
- The Lean composition step uses `MetaMathlibExt.pellType_solution_mul_unit` from
  `MathlibExt.NumberTheory.QuadraticForms.PellTypeSolutionMulUnit`.
-/

namespace MathlibExt.NumberTheory.WalkerPowerfulPairsWanted

private theorem prime_cube_mul_sq_properties {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    Nat.IsKFull 2 (p ^ 3 * x ^ 2) ∧ ¬ IsSquare (p ^ 3 * x ^ 2) := by
  have hne : p ^ 3 * x ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hx)
  have hfac (q : ℕ) :
      (p ^ 3 * x ^ 2).factorization q = (if p = q then 3 else 0) + 2 * x.factorization q := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hx),
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    simp only [eq_comm]
  refine ⟨(Nat.isKFull_iff_factorization hne).mpr ?_, ?_⟩
  · intro q hq hd
    have hpos := hq.factorization_pos_of_dvd hne hd
    rw [hfac] at hpos ⊢
    split_ifs at hpos ⊢ <;> omega
  · intro hsq
    have heven := Nat.isSquare_iff_even_factorization.mp hsq p hp
    rw [hfac, ite_eq_left rfl] at heven
    obtain ⟨a, ha⟩ := heven
    omega

private theorem exists_pell_pair_above (bound : ℕ) :
    ∃ x y : ℕ, 0 < x ∧ bound < y ∧ 2 ^ 3 * x ^ 2 = 23 ^ 3 * y ^ 2 + 1 := by
  induction bound with
  | zero => exact ⟨39, 1, by decide, by decide, by decide⟩
  | succ bound ih =>
    obtain ⟨x, y, hx, hy, heq⟩ := ih
    refine ⟨x * 24335 + 23 ^ 3 * y * 78, 2 ^ 3 * x * 78 + y * 24335, ?_, ?_, ?_⟩
    · omega
    · omega
    · have hsol : (2 : ℤ) ^ 3 * (x : ℤ) ^ 2 - 23 ^ 3 * (y : ℤ) ^ 2 = 1 :=
        sub_eq_iff_eq_add'.mpr (by exact_mod_cast heq)
      have hstep := MetaMathlibExt.pellType_solution_mul_unit
        (2 ^ 3) (23 ^ 3) 1 x y 24335 78 hsol (by norm_num)
      exact_mod_cast (sub_eq_iff_eq_add'.mp hstep)

/--
Walker's theorem: there are infinitely many pairs of consecutive powerful
numbers, neither of which is a perfect square.

Source: David T. Walker, Consecutive integer pairs of powerful numbers and
related Diophantine equations, Fibonacci Quart. 14 (1976), 111–116. Walker
classifies all such pairs (his TYPE II) via solutions of a Diophantine
equation; the Pell-equation families give infinitely many. This answers the
first question of Erdős Problem 365 in the negative: it is not the case that
one of two consecutive powerful numbers must be a square.
-/
public theorem infinite_consecutive_powerful_pairs_neither_square :
    Set.Infinite {n : ℕ | Nat.IsKFull 2 n ∧ Nat.IsKFull 2 (n + 1) ∧
      ¬ IsSquare n ∧ ¬ IsSquare (n + 1)} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro bound
  obtain ⟨x, y, hx, hy, heq⟩ := exists_pell_pair_above bound
  have hy0 : y ≠ 0 := by omega
  obtain ⟨hfull, hnsq⟩ := prime_cube_mul_sq_properties (p := 23) (by norm_num) hy0
  obtain ⟨hfull', hnsq'⟩ := prime_cube_mul_sq_properties Nat.prime_two hx.ne'
  refine ⟨23 ^ 3 * y ^ 2, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, ← heq]
    exact ⟨hfull, hfull', hnsq, hnsq'⟩
  · calc
      bound < y := hy
      _ ≤ y ^ 2 := le_self_pow₀ (by omega) (by decide)
      _ ≤ 23 ^ 3 * y ^ 2 := Nat.le_mul_of_pos_left _ (by decide)

end MathlibExt.NumberTheory.WalkerPowerfulPairsWanted
