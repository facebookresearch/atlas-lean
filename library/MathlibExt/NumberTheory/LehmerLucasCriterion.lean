/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Lehmer's separate-witness version of the Lucas criterion

## References

* C. Caldwell, *Primality Proving*, §3.1, Theorem 1.
-/

namespace Nat

/-- **Lucas–Kraitchik–Lehmer criterion.** An integer $n>1$ is prime if and only if each prime
factor $p$ of $n-1$ admits a base $a_p$ modulo $n$ satisfying $a_p^{n-1}=1$ but
$a_p^{(n-1)/p}\ne1$. The bases need not coincide, and the second test needs only inequality,
not a gcd computation.

Source: C. Caldwell, [*Primality Proving*, §3.1](https://t5k.org/prove/prove3_1.html), Theorem 1 (sufficiency); necessity already follows from the ordinary Lucas witness. -/
public theorem prime_iff_lucas_separate {n : ℕ} (hn : 1 < n) :
    n.Prime ↔ ∀ p ∈ (n - 1).primeFactors, ∃ a : ZMod n,
      a ^ (n - 1) = 1 ∧ a ^ ((n - 1) / p) ≠ 1 := by
  have : NeZero n := ⟨by omega⟩
  have hn₀ : n - 1 ≠ 0 := by omega
  constructor
  · intro hp
    obtain ⟨a, hf, h⟩ := reverse_lucas_primality n hp
    intro p hmem
    exact ⟨a, hf, h p (prime_of_mem_primeFactors hmem) (dvd_of_mem_primeFactors hmem)⟩
  · intro h
    rw [Nat.prime_iff_card_units]
    apply (Nat.card_units_zmod_lt_sub_one hn).antisymm
    apply Nat.le_of_dvd Fintype.card_pos
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hpe
    cases e with
    | zero => simp
    | succ e =>
      obtain ⟨a, hf, hnot⟩ := h p (Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (Nat.succ_ne_zero e)).trans hpe, hn₀⟩)
      obtain ⟨k, hk⟩ : ∃ k, n-1 = k * p^(e+1) := ⟨_, (Nat.div_mul_cancel hpe).symm⟩
      let u : (ZMod n)ˣ := Units.mkOfMulEqOne a (a ^ (n - 2)) (by
        rw [← _root_.pow_succ', show n - 2 + 1 = n - 1 by omega]; exact hf)
      let b := u ^ k
      have hb : b ^ (p^(e+1)) = 1 := Units.ext (by simpa [b, u, ← pow_mul, ← hk] using hf)
      have hbp : b ^ (p^e) ≠ 1 := by
        intro h'
        apply hnot
        have hdiv : (n-1)/p = k * p^e := by
          rw [hk, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
        have hv : (u : ZMod n) = a := rfl
        simpa only [b, ← pow_mul, ← hdiv, Units.val_pow_eq_pow_val, Units.val_one, hv] using
          congrArg Units.val h'
      have : Fact p.Prime := ⟨hp⟩
      rw [← orderOf_eq_prime_pow hbp hb]
      exact orderOf_dvd_card

end Nat
