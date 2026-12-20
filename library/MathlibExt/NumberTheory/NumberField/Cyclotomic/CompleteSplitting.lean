/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Complete splitting of primes in cyclotomic fields

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (July 19, 2020), Theorem 3.34, p. 59,
  and the paragraph following (8.17) and Example 8.18, pp. 142–143.
  https://www.jmilne.org/math/CourseNotes/ANT.pdf
-/

public section

namespace IsCyclotomicExtension.Rat

open Ideal NumberField

variable {n p : ℕ} [NeZero n] [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K]

local notation "𝒑" => (span {(p : ℤ)} : Ideal ℤ)

private theorem ncard_mul_orderOf (hp : ¬ p ∣ n) :
    (𝒑.primesOver (𝓞 K)).ncard * orderOf (p : ZMod n) = n.totient := by
  have : IsGalois ℚ K := isGalois {n} ℚ K
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝒑 (𝓞 K) Gal(K/ℚ)
  rwa [ramificationIdxIn_eq_of_not_dvd p K hp, inertiaDegIn_eq_of_not_dvd p K hp, one_mul,
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, finrank n K] at h

/-- **Number of primes over an unramified rational prime in a cyclotomic field.** For a positive
integer $n$ and a prime $p$ not dividing $n$, the number of prime ideals above $p$ in the ring
of integers of $\mathbb Q(\zeta_n)$ is $\varphi(n)/\operatorname{ord}_n(p)$, where $\zeta_n$
is a primitive $n$th root of unity. Derived here from Milne, *Algebraic Number Theory*,
Theorem 3.34, p. 59, and Example 8.18, p. 143. -/
theorem ncard_primesOver_eq_totient_div_orderOf (hp : ¬ p ∣ n) :
    (𝒑.primesOver (𝓞 K)).ncard = n.totient / orderOf (p : ZMod n) := by
  have h := ncard_mul_orderOf K hp
  have hpos : 0 < orderOf (p : ZMod n) :=
    Nat.pos_of_ne_zero fun h0 ↦ (Nat.totient_pos.mpr (NeZero.pos n)).ne'
      (by simpa [h0] using h.symm)
  rw [← h, Nat.mul_div_cancel _ hpos]

/-- **Complete splitting in a cyclotomic field.** Let $K=\mathbb Q(\zeta_n)$ with $\zeta_n$ a
primitive $n$th root of unity and $n>0$. A prime $p$ not dividing $n$ splits completely in $K$
(there are $[K:\mathbb Q]$ prime ideals above $p$) if and only if $p\equiv1\pmod n$.
Derived here from Milne, *Algebraic Number Theory*, after (8.17) and Example 8.18, pp. 142–143. -/
theorem ncard_primesOver_eq_finrank_iff_modEq_one (hp : ¬ p ∣ n) :
    (𝒑.primesOver (𝓞 K)).ncard = Module.finrank ℚ K ↔ p ≡ 1 [MOD n] := by
  rw [finrank n K, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, ← orderOf_eq_one_iff]
  have h := ncard_mul_orderOf K hp
  constructor
  · intro hs
    rw [hs] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos n)) (h.trans (mul_one _).symm)
  · intro h₁
    simpa [h₁] using h

end IsCyclotomicExtension.Rat
