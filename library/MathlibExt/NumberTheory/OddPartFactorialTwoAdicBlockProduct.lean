/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OddPartFactorialTwoAdic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The odd part of a dyadic factorial as a product of odd blocks

For every natural number $e$, the odd part of $(2^e)!$ equals $\prod_{m=2}^{e} h(m)^{e+1-m}$, where
$h(m)$ is the product of the odd integers $j$ with $2^{m-1}+1 \le j \le 2^m-1$. Davis states this
for $e \ge 1$.

## Implementation notes

The proof is by induction on $e$. Splitting $(2^{e+1})!$ at $2^e$ and applying the odd-part
bijection of Lemma 5 to the upper factors multiplies the odd part by the product of the odd
numbers below $2^{e+1}$, which is the product of the blocks $h(m)$ with $2 \le m \le e + 1$.
The splitting step is adapted from the private `oddFactorial_succ` of
`MathlibExt.NumberTheory.OddPartFactorialTwoAdicBitOffset`.

## References

- [Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!* (Proposition 3, p. 3;
  Lemma 5, p. 4)][davis2026oddpart]
-/

namespace MetaMathlibExt

open Finset

namespace oddPart_factorial_two_pow_eq_prod_oddProductBlock

/-- Splitting `(2^(e+1))!` at `2^e` multiplies its odd part by the product of the odd numbers
below `2^(e+1)`. -/
private theorem oddPart_factorial_two_pow_succ (e : ℕ) :
    oddPart (Nat.factorial (2 ^ (e + 1))) =
      oddPart (Nat.factorial (2 ^ e)) * oddDoubleFactorial (e + 1) := by
  let od : ℕ →* ℕ :=
    { toFun := oddPart
      map_one' := by simp [oddPart_eq]
      map_mul' := fun a b ↦ Nat.ordCompl_mul a b 2 }
  have hle : 2 ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ e)
  have hupper : Ico (2 ^ e + 1) (2 ^ (e + 1) + 1) = dyadicUpperHalf (e + 1) := by
    ext i
    rw [mem_Ico, mem_dyadicUpperHalf, Nat.add_sub_cancel]
    omega
  have hfac : Nat.factorial (2 ^ (e + 1)) =
      Nat.factorial (2 ^ e) * ∏ i ∈ dyadicUpperHalf (e + 1), i := by
    rw [← prod_Ico_id_eq_factorial (2 ^ (e + 1)), ← prod_Ico_id_eq_factorial (2 ^ e), ← hupper]
    exact (prod_Ico_consecutive id (by omega) (Nat.succ_le_succ hle)).symm
  have hbij := oddPart_bijOn_upperHalf_oddSet (e + 1) (by omega)
  have hodd : ∏ i ∈ dyadicUpperHalf (e + 1), oddPart i = oddDoubleFactorial (e + 1) := by
    have hpos : 0 < 2 ^ (e + 1) := Nat.two_pow_pos (e + 1)
    rw [oddDoubleFactorial_eq, oddRangeProduct_eq,
      Icc_sub_one_right_eq_Ico_of_not_isMin hpos.not_isMin]
    exact prod_nbij oddPart (fun _ hi ↦ hbij.mapsTo hi) hbij.injOn hbij.surjOn fun _ _ ↦ rfl
  calc
    oddPart (Nat.factorial (2 ^ (e + 1)))
        = oddPart (Nat.factorial (2 ^ e)) * ∏ i ∈ dyadicUpperHalf (e + 1), oddPart i := by
      change od (Nat.factorial (2 ^ (e + 1))) = _
      rw [hfac, map_mul, map_prod]
      rfl
    _ = oddPart (Nat.factorial (2 ^ e)) * oddDoubleFactorial (e + 1) := by rw [hodd]

/-- The odd numbers below `2^(k+2)` are those below `2^(k+1)` and those of the block `h(k+2)`. -/
private theorem oddDoubleFactorial_succ_succ (k : ℕ) :
    oddDoubleFactorial (k + 2) = oddDoubleFactorial (k + 1) * oddProductBlock (k + 2) := by
  have hA : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  have hB : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [oddDoubleFactorial_eq, oddDoubleFactorial_eq, oddProductBlock_eq, oddRangeProduct_eq,
    oddRangeProduct_eq, oddRangeProduct_eq, show k + 2 - 1 = k + 1 by omega, ← prod_union]
  · congr 1
    ext j
    simp only [mem_union, mem_filter, mem_Icc, Nat.odd_iff]
    omega
  · rw [disjoint_left]
    intro j hj hj'
    simp only [mem_filter, mem_Icc] at hj hj'
    omega

/-- The product of the odd numbers below `2^k` is the product of the blocks `h(m)`, `2 ≤ m ≤ k`. -/
private theorem oddDoubleFactorial_eq_prod_oddProductBlock :
    ∀ k : ℕ, oddDoubleFactorial k = ∏ m ∈ Icc 2 k, oddProductBlock m
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    rw [oddDoubleFactorial_succ_succ, oddDoubleFactorial_eq_prod_oddProductBlock (k + 1)]
    exact (prod_Icc_succ_top (show 2 ≤ k + 1 + 1 by omega) oddProductBlock).symm

end oddPart_factorial_two_pow_eq_prod_oddProductBlock

open oddPart_factorial_two_pow_eq_prod_oddProductBlock in
/--
**Odd part of a dyadic factorial as a product of odd blocks, for every exponent.** For every
natural number $e$,
$$\mathrm{od}((2^e)!) = \prod_{m=2}^{e} h(m)^{e+1-m},$$
where $\mathrm{od}((2^e)!)$ is the odd part of $(2^e)!$, its quotient by the largest power of $2$
dividing it, and $h(m)$ is the product of the odd integers $j$ with $2^{m-1}+1 \le j \le 2^m-1$.
For $e \le 1$ the product is empty, so its value is $1$.

Source: [Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!* (Proposition 3,
p. 3)][davis2026oddpart], stated there for $e \ge 1$; the case $e = 0$ is derived here.
-/
public theorem oddPart_factorial_two_pow_eq_prod_oddProductBlock (e : ℕ) :
    oddPart (Nat.factorial (2 ^ e)) =
      ∏ m ∈ Finset.Icc 2 e, oddProductBlock m ^ (e + 1 - m) := by
  induction e with
  | zero => simp [oddPart_eq]
  | succ e ih =>
    -- The new top block `h(e+1)` enters with exponent `0`.
    have htop : ∏ m ∈ Icc 2 e, oddProductBlock m ^ (e + 1 - m) =
        ∏ m ∈ Icc 2 (e + 1), oddProductBlock m ^ (e + 1 - m) := by
      refine prod_subset (Icc_subset_Icc_right (Nat.le_succ e)) fun m hm hm' ↦ ?_
      rw [mem_Icc] at hm hm'
      rw [show e + 1 - m = 0 by omega, pow_zero]
    rw [oddPart_factorial_two_pow_succ, ih, htop, oddDoubleFactorial_eq_prod_oddProductBlock,
      ← prod_mul_distrib]
    refine prod_congr rfl fun m hm ↦ ?_
    rw [mem_Icc] at hm
    rw [← pow_succ, show e + 1 - m + 1 = e + 1 + 1 - m by omega]

-- The hypothesis `he` is not needed: `oddPart_factorial_two_pow_eq_prod_oddProductBlock` drops it.
set_option linter.unusedVariables false in
/--
**Odd part of a dyadic factorial as a product of odd blocks.** For every natural number
$e \ge 1$,
$$\mathrm{od}((2^e)!) = \prod_{m=2}^{e} h(m)^{e+1-m},$$
where $\mathrm{od}(n)$ is the odd part of $n$ and $h(m)$ is the product of the odd numbers from
$2^{m-1}+1$ to $2^m-1$.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Proposition 3.
-/
@[nolint unusedArguments]
public theorem oddPart_factorial_eq_prod_h (e : ℕ) (he : 1 ≤ e) :
    oddPart (Nat.factorial (2 ^ e)) =
      ∏ m ∈ Finset.Icc 2 e, oddProductBlock m ^ (e + 1 - m) :=
  oddPart_factorial_two_pow_eq_prod_oddProductBlock e

end MetaMathlibExt
