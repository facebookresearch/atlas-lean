/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite local test for consecutive prime values of a quadratic

## References

* B. Green, *Algebraic Number Theory*, Oxford B3.4 (Hilary 2020), §11.4.
-/

namespace Nat

/-- **Testing an entire quadratic run for primality by small prime moduli.**
Let $a$ be an integer at least two. The integer $k^2+k+a$ is prime for every integer
$0\le k\le a-2$ if and only if $X^2+X+a$ has no root in $\mathbb F_p$ for every prime
$p<a$. Both endpoints of the run are included, and the criterion includes $a=2$.

Source: B. Green, [*Algebraic Number Theory*](https://people.maths.ox.ac.uk/greenbj/papers/ANT-web.pdf), Oxford B3.4 (Hilary 2020), §11.4, proof of Proposition 11.4.1, pp. 68–69. The purely local equivalence for all $a\ge2$ is derived here. -/
public theorem quadratic_prime_run_iff_small_prime_root_free (a : ℕ) (ha : 2 ≤ a) :
    (∀ k : ℕ, k ≤ a - 2 → (k ^ 2 + k + a).Prime) ↔
      ∀ p : ℕ, p.Prime → p < a → ∀ x : ZMod p, x ^ 2 + x + a ≠ 0 := by
  constructor
  · intro run p hp hpa x hx
    let : NeZero p := ⟨hp.ne_zero⟩
    have hv := x.val_lt
    let n := x.val ^ 2 + x.val + a
    have hn : n.Prime := run _ (by omega)
    have hd : p ∣ n := (ZMod.natCast_eq_zero_iff ..).mp (by simp [n,hx])
    have eq := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
    dsimp [n] at eq; omega
  · intro test k hk
    let n := k^2+k+a
    have hn : 1 < n := by dsimp [n]; omega
    by_contra h
    have hfac := Nat.minFac_sq_le_self hn.le (show ¬n.Prime from h)
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have he : k+2 ≤ a := by omega
    have hsmall : n.minFac < a := by
      by_contra! hh
      have e := Nat.mul_self_le_mul_self hh
      have e' := Nat.mul_self_le_mul_self (show k+2 ≤ a from he)
      dsimp only [n] at hfac ⊢; nlinarith
    apply test _ hp hsmall (k : ZMod n.minFac)
    have hz := (ZMod.natCast_eq_zero_iff n n.minFac).mpr (Nat.minFac_dvd n)
    simpa [n] using hz

end Nat
