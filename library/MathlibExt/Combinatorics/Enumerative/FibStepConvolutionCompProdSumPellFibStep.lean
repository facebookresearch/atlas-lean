/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.Tactic.LinearCombination

/-!
# Triple convolution of Pell numbers with two consecutive Fibonacci step sequences

The Pell generating function `P = ∑ₙ Pₙ Xⁿ` satisfies `(1 - 2X - X²) P = X`, and the
Fibonacci step generating functions satisfy `(1 - ∑_{j=1}^{s} X^j) F^{(s)} = X`. Since
`∑_{j=1}^{k+1} X^j = X + X ∑_{j=1}^{k} X^j`, these give, for every natural number `k`,
`X P F^{(k)} F^{(k+1)} = F^{(k)} (P - F^{(k+1)}) - X P F^{(k+1)}`; it is used with
`k = m - 1`. Writing the sum over the compositions `K(3, n - 1)` as the coefficient of `X^(n-1)`
in `P F^{(m-1)} F^{(m)}` and comparing the coefficients of `X^n` proves
`compProdSum_pell_fibStep`.

## References

* Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci `m`-Step
  Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8
  (<https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.tex>), Theorem 21.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma sum_Icc_X_pow_succ (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (k + 1), (X : PowerSeries ℚ) ^ j =
      X + X * ∑ j ∈ Finset.Icc 1 k, X ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1) fun j => (X : PowerSeries ℚ) ^ j
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1), h]
    rw [h] at ih
    linear_combination ih

-- `P` is the generating function of the Pell numbers; its denominator is `1 - 2X - X²`.
private lemma pell_fibStepGF_triple (k : ℕ) :
    let P : PowerSeries ℚ := PowerSeries.mk fun n => (MetaMathlibExt.pellNumber n : ℚ)
    X * (P * fibStepGF k * fibStepGF (k + 1)) =
      fibStepGF k * (P - fibStepGF (k + 1)) - X * (P * fibStepGF (k + 1)) := by
  intro P
  have hP : (1 - 2 * X - X ^ 2) * P = X := by
    ext n
    rcases n with _ | _ | n
    · simp [P, MetaMathlibExt.pellNumber]
    · simp [P, sub_mul, mul_assoc, coeff_X_pow_mul', MetaMathlibExt.pellNumber]
    · simp [P, sub_mul, mul_assoc, coeff_X_pow_mul', MetaMathlibExt.pellNumber, coeff_X]
  have hk := one_sub_sum_X_pow_mul_fibStepGF k
  have hs := one_sub_sum_X_pow_mul_fibStepGF (k + 1)
  rw [sum_Icc_X_pow_succ] at hs
  apply X_mul_cancel
  linear_combination (fibStepGF k * P) * hs - (fibStepGF k * fibStepGF (k + 1)) * hP -
    (X * P * fibStepGF (k + 1)) * hk

private lemma cast_compProdSum {r : ℕ} (seqs : Fin r → ℕ → ℤ) (n : ℕ) :
    ((compProdSum seqs n : ℤ) : ℚ) =
      coeff n (∏ i, PowerSeries.mk fun k => (seqs i k : ℚ)) := by
  rw [coeff_prod, compProdSum]
  push_cast
  symm
  refine Finset.sum_bij'
    (fun l hl i => ⟨l i, Nat.lt_succ_of_le ?_⟩)
    (fun k _ => Finsupp.equivFunOnFinite.symm fun i => (k i).val) ?_ ?_ ?_ ?_ ?_
  · rw [Finset.mem_finsuppAntidiag] at hl
    rw [← hl.1]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    simpa [Finset.mem_filter] using hl.1
  · intro k hk
    rw [Finset.mem_filter] at hk
    simpa [Finset.mem_finsuppAntidiag] using hk.2
  · intro l hl
    ext i
    simp
  · intro k hk
    funext i
    simp
  · intro l hl
    simp

/-- **Triple convolution of Pell numbers with two consecutive Fibonacci step sequences.** Write
$P_k$ for the Pell numbers ($P_0 = 0$, $P_1 = 1$, $P_{k+2} = 2P_{k+1} + P_k$), $F^{(s)}_k$ for
the Fibonacci $s$-step numbers, and $\sum_{K(3,N)}$ for a sum over all
$(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = N$. For all natural numbers $m \ge 2$
and $n \ge 1$,
$$
\sum_{K(3, n - 1)} P_{k_1} F^{(m-1)}_{k_2} F^{(m)}_{k_3} =
\sum_{j=0}^{n} F^{(m-1)}_j \left(P_{n-j} - F^{(m)}_{n-j}\right) -
\sum_{j=0}^{n-1} P_j F^{(m)}_{n-1-j}.
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 21. -/
public theorem compProdSum_pell_fibStep (m n : ℕ)
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    compProdSum
        (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ),
          fibStep (m - 1), fibStep m] i k) (n - 1) =
      ∑ j ∈ Finset.range (n + 1), fibStep (m - 1) j *
          ((MetaMathlibExt.pellNumber (n - j) : ℤ) -
            fibStep m (n - j)) -
        ∑ j ∈ Finset.range n,
          (MetaMathlibExt.pellNumber j : ℤ) * fibStep m (n - 1 - j)
    := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply Int.cast_injective (α := ℚ)
  rw [cast_compProdSum, Fin.prod_univ_three]
  have h := congrArg (coeff (t + 1)) (pell_fibStepGF_triple k)
  rw [coeff_succ_X_mul, map_sub, coeff_succ_X_mul] at h
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sub, fibStepGF,
    coeff_mk] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk]
  push_cast
  exact h

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
