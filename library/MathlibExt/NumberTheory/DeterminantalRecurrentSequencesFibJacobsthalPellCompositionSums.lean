/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.PellNumberRecurrence
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence

/-!
# Composition-sum formulas for Fibonacci, Jacobsthal and Pell numbers

For $n \ge 1$, weighted sums over the compositions of $n$ give $F_{n+3}$, $2 F_{3n+1}$,
$J_{n+3}$, $J_{2n}$ and $2 P_{2n}$, where $F_k$ are the Fibonacci numbers, $J_k$ the Jacobsthal
numbers (the Lucas sequence $U(1, -2)$) and $P_k$ the Pell numbers. Each sum equals its
target sequence by `horadam_eq_composition_sum` at the matching Horadam parameters.

## References

* Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Corollary 3, equations (13) and (15)-(18).
  https://math.colgate.edu/~integers/z97/z97.pdf
* `MathlibExt.NumberTheory.HoradamCompositionSumRecurrence` supplies the recurrence from
  Goy and Shattuck's Theorem 1.
-/

namespace MetaMathlibExt

open scoped BigOperators

@[expose] public section

/-! Sums `∑_{α} m_n(α) a_1^{α_1} ⋯ a_n^{α_n}` over `α_1 + 2α_2 + ⋯ + nα_n = n`, with
`m_n(α)` the multinomial coefficient of `(α_1, …, α_n)`, are written below as sums over
the compositions of `n` of the product of `a` over the parts, which is the same number. -/


/-- **Composition-sum formulas for $F_{n+3}$, $F_{3n+1}$ and Jacobsthal and Pell numbers.** Let
$F_k$ be the Fibonacci numbers, $P_k$ the Pell numbers and $J_k$ the Jacobsthal numbers, that is,
the Lucas sequence $U(1, -2)$, with $J_0 = 0$, $J_1 = 1$ and $J_{k+2} = J_{k+1} + 2 J_k$. For
every $n \ge 1$, with each sum running over all compositions $(c_1, \dots, c_r)$ of $n$ (tuples
of positive integers with $c_1 + \dots + c_r = n$),
$\sum \prod_{i=1}^{r} (-1)^{c_i - 1} (c_i + 2) = F_{n+3}$,
$\sum \prod_{i=1}^{r} (-1)^{c_i - 1} (4 c_i + 2) = 2 F_{3n+1}$,
$\sum \prod_{i=1}^{r} (-2)^{c_i - 1} (2 c_i + 3) = J_{n+3}$,
$\sum \prod_{i=1}^{r} c_i 2^{c_i - 1} = J_{2n}$ and
$\sum \prod_{i=1}^{r} 4 c_i = 2 P_{2n}$.

Identity (14) of the source is not included.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Corollary 3, equations (13) and
(15)-(18). -/
public theorem fib_jacobsthal_pell_composition_sums (n : ℕ) (hn : 1 ≤ n) :
    ∑ c : Composition n, ∏ i : Fin c.length,
        (-1 : ℚ) ^ (c.blocksFun i - 1) * ((c.blocksFun i : ℚ) + 2) = Nat.fib (n + 3) ∧
      ∑ c : Composition n, ∏ i : Fin c.length,
        (-1 : ℚ) ^ (c.blocksFun i - 1) * (4 * (c.blocksFun i : ℚ) + 2) =
          2 * Nat.fib (3 * n + 1) ∧
      ∑ c : Composition n, ∏ i : Fin c.length,
        (-2 : ℚ) ^ (c.blocksFun i - 1) * (2 * (c.blocksFun i : ℚ) + 3) =
          lucasU ⟨1, -2, by decide⟩ (n + 3) ∧
      ∑ c : Composition n, ∏ i : Fin c.length,
        (c.blocksFun i : ℚ) * 2 ^ (c.blocksFun i - 1) = lucasU ⟨1, -2, by decide⟩ (2 * n) ∧
      ∑ c : Composition n, ∏ i : Fin c.length, 4 * (c.blocksFun i : ℚ) =
          2 * (pellNumber (2 * n) : ℚ)
    := by
  let S (w : ℕ → ℚ) (m : ℕ) := ∑ c : Composition m, ∏ i : Fin c.length, w (c.blocksFun i)
  have shape (x : ℚ) (t : ℕ → ℚ) (m : ℕ) :
      S (fun j => x ^ (j - 1) * t j) m =
        ∑ c : Composition m, x ^ (m - c.length) * ∏ i : Fin c.length, t (c.blocksFun i) := by
    unfold S
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsum : ∑ i : Fin c.length, (c.blocksFun i - 1) = m - c.length := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => c.one_le_blocksFun i), c.sum_blocksFun]
      simp
    change (∏ i : Fin c.length, x ^ (c.blocksFun i - 1) * t (c.blocksFun i)) = _
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have fibStep (k : ℕ) : (Nat.fib (k + 2) : ℂ) = Nat.fib (k + 1) + Nat.fib k := by
    exact_mod_cast (Nat.fib_add_two (n := k)).trans (Nat.add_comm _ _)
  have fibStrideThree (k : ℕ) : (Nat.fib (k + 6) : ℂ) = 4 * Nat.fib (k + 3) + Nat.fib k := by
    linear_combination fibStep (k + 4) + fibStep (k + 3) + 2 * fibStep (k + 2) -
      fibStep (k + 1) + fibStep k
  have hJrec (t : ℕ) : lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (t + 2) =
      lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (t + 1) +
        2 * lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) t := by
    simpa using lucasU_add_two (⟨1, -2, by decide⟩ : LucasSequenceParams) t
  have hJstride (j : ℕ) :
      lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (2 * j + 4) =
        5 * lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (2 * j + 2) -
          4 * lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (2 * j) := by
    have e1 := hJrec (2 * j + 2)
    have e2 := hJrec (2 * j + 1)
    have e3 := hJrec (2 * j)
    rw [show 2 * j + 2 + 2 = 2 * j + 4 by omega, show 2 * j + 2 + 1 = 2 * j + 3 by omega] at e1
    rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega, show 2 * j + 1 + 1 = 2 * j + 2 by omega] at e2
    linear_combination e1 + e2 - 2 * e3
  have hPstride (j : ℕ) : ((pellNumber (2 * j + 4) : ℕ) : ℂ) =
      6 * ((pellNumber (2 * j + 2) : ℕ) : ℂ) - ((pellNumber (2 * j) : ℕ) : ℂ) := by
    have e1 := pellNumber_succ_succ (2 * j + 2)
    have e2 := pellNumber_succ_succ (2 * j + 1)
    have e3 := pellNumber_succ_succ (2 * j)
    rw [show 2 * j + 2 + 2 = 2 * j + 4 by omega, show 2 * j + 2 + 1 = 2 * j + 3 by omega] at e1
    rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega, show 2 * j + 1 + 1 = 2 * j + 2 by omega] at e2
    have c1 : ((pellNumber (2 * j + 4) : ℕ) : ℂ) =
        2 * ((pellNumber (2 * j + 3) : ℕ) : ℂ) + ((pellNumber (2 * j + 2) : ℕ) : ℂ) := by
      exact_mod_cast e1
    have c2 : ((pellNumber (2 * j + 3) : ℕ) : ℂ) =
        2 * ((pellNumber (2 * j + 2) : ℕ) : ℂ) + ((pellNumber (2 * j + 1) : ℕ) : ℂ) := by
      exact_mod_cast e2
    have c3 : ((pellNumber (2 * j + 2) : ℕ) : ℂ) =
        2 * ((pellNumber (2 * j + 1) : ℕ) : ℂ) + ((pellNumber (2 * j) : ℕ) : ℂ) := by
      exact_mod_cast e3
    linear_combination c1 + 2 * c2 - c3
  have e₁ : S (fun j => (-1 : ℚ) ^ (j - 1) * ((j : ℚ) + 2)) n = (Nat.fib (n + 3) : ℚ) := by
    simp only [shape]
    apply (show Function.Injective (Rat.castHom ℂ) from Rat.cast_injective)
    simp only [map_sum, map_prod, map_natCast, map_mul, map_add, map_pow, map_neg, map_one,
      map_ofNat]
    have h := horadam_eq_composition_sum 2 3 1 1 (by norm_num) (by norm_num)
      (fun i => ((Nat.fib (i + 3) : ℕ) : ℂ))
      (by norm_num [show Nat.fib 3 = 2 by decide])
      (by norm_num [show Nat.fib 4 = 3 by decide]) (fun j => by
        simp only [show j + 2 + 3 = (j + 3) + 2 by omega,
          show j + 1 + 3 = (j + 3) + 1 by omega, one_mul]
        exact fibStep _) n hn
    norm_num at h ⊢
    exact h.symm
  have e₂ : S (fun j => (-1 : ℚ) ^ (j - 1) * (4 * (j : ℚ) + 2)) n =
      2 * (Nat.fib (3 * n + 1) : ℚ) := by
    simp only [shape]
    apply (show Function.Injective (Rat.castHom ℂ) from Rat.cast_injective)
    simp only [map_sum, map_prod, map_natCast, map_mul, map_add, map_pow, map_neg, map_one,
      map_ofNat]
    have h := horadam_eq_composition_sum 2 6 4 1 (by norm_num) (by norm_num)
      (fun i => 2 * ((Nat.fib (3 * i + 1) : ℕ) : ℂ))
      (by norm_num [show Nat.fib 1 = 1 by decide])
      (by norm_num [show Nat.fib 4 = 3 by decide]) (fun j => by
        simp only [show 3 * (j + 2) + 1 = (3 * j + 1) + 6 by omega,
          show 3 * (j + 1) + 1 = (3 * j + 1) + 3 by omega, one_mul]
        linear_combination 2 * fibStrideThree (3 * j + 1)) n hn
    norm_num at h ⊢
    exact h.symm
  have e₃ : S (fun j => (-2 : ℚ) ^ (j - 1) * (2 * (j : ℚ) + 3)) n =
      ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (n + 3) : ℤ) : ℚ) := by
    simp only [shape]
    apply (show Function.Injective (Rat.castHom ℂ) from Rat.cast_injective)
    simp only [map_sum, map_prod, map_natCast, map_mul, map_add, map_pow, map_neg,
      map_ofNat]
    have h := horadam_eq_composition_sum 3 5 1 2 (by norm_num) (by norm_num)
      (fun i => ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (i + 3) : ℤ) : ℂ))
      (by norm_num [show lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) 3 = 3 by decide])
      (by norm_num [show lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) 4 = 5 by decide])
      (fun j => by
        simp only [show j + 2 + 3 = (j + 3) + 2 by omega,
          show j + 1 + 3 = (j + 3) + 1 by omega, one_mul]
        have hc : ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) ((j + 3) + 2) : ℤ) : ℂ) =
            ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) ((j + 3) + 1) : ℤ) : ℂ) +
              2 * ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (j + 3) : ℤ) : ℂ) := by
          exact_mod_cast hJrec (j + 3)
        linear_combination hc) n hn
    norm_num at h ⊢
    exact h.symm
  have e₄ : S (fun j => (j : ℚ) * 2 ^ (j - 1)) n =
      ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (2 * n) : ℤ) : ℚ) := by
    have w4 : (fun j : ℕ => (j : ℚ) * 2 ^ (j - 1)) =
        fun (j : ℕ) => (2 : ℚ) ^ (j - 1) * (j : ℚ) := by
      funext j
      ring
    simp only [w4, shape]
    apply (show Function.Injective (Rat.castHom ℂ) from Rat.cast_injective)
    simp only [map_sum, map_prod, map_natCast, map_mul, map_pow, map_ofNat]
    have h := horadam_eq_composition_sum 0 1 5 (-4) (by norm_num) (by norm_num)
      (fun i => ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (2 * i) : ℤ) : ℂ))
      (by norm_num [show lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) 0 = 0 by decide])
      (by norm_num [show lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) 2 = 1 by decide])
      (fun j => by
        simp only [show 2 * (j + 2) = 2 * j + 4 by omega,
          show 2 * (j + 1) = 2 * j + 2 by omega]
        have hc : ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (2 * j + 4) : ℤ) : ℂ) =
            5 * ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (2 * j + 2) : ℤ) : ℂ) -
              4 * ((lucasU (⟨1, -2, by decide⟩ : LucasSequenceParams) (2 * j) : ℤ) : ℂ) := by
          exact_mod_cast hJstride j
        linear_combination hc) n hn
    norm_num at h ⊢
    exact h.symm
  have e₅ : S (fun j => 4 * (j : ℚ)) n = 2 * ((pellNumber (2 * n) : ℕ) : ℚ) := by
    apply (show Function.Injective (Rat.castHom ℂ) from Rat.cast_injective)
    simp only [S, map_sum, map_prod, map_natCast, map_mul, map_ofNat]
    have h := horadam_eq_composition_sum 0 4 6 (-1) (by norm_num) (by norm_num)
      (fun i => 2 * ((pellNumber (2 * i) : ℕ) : ℂ))
      (by norm_num [show pellNumber 0 = 0 by decide])
      (by norm_num [show pellNumber 2 = 2 by decide]) (fun j => by
        simp only [show 2 * (j + 2) = 2 * j + 4 by omega,
          show 2 * (j + 1) = 2 * j + 2 by omega]
        linear_combination 2 * hPstride j) n hn
    norm_num at h ⊢
    exact h.symm
  exact ⟨e₁, e₂, e₃, e₄, e₅⟩

end

end MetaMathlibExt
