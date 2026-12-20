/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-!
# Coprime abc triples with unbounded radical ratio

Euler's theorem modulo a prime square forces a repeated prime divisor in one less than
a suitable power of two. The missing prime factor in the radical grows without bound.

## References

* A. Granville and T. J. Tucker, *It's as easy as abc*, Notices AMS 49 (2002), p. 1227,
  counterexample following (9), <https://dms.umontreal.ca/~andrew/PDF/abc.pdf>.
-/

namespace Nat

open UniqueFactorizationMonoid

/-- **A prime-square family of abc triples.**
For an odd prime $p$, set $c=2^{p(p-1)}$ and $b=c-1$. Then $p^2$ divides $b$, and
$p\operatorname{rad}(bc)\le 2b$. Here the radical is the product of distinct prime factors.

Source: A. Granville and T. J. Tucker, *It's as easy as abc*, p. 1227, after (9),
<https://dms.umontreal.ca/~andrew/PDF/abc.pdf>. -/
public theorem prime_square_abc_family {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    let c := 2^(p*(p-1)); let b := c-1
    p^2 ∣ b ∧ p * radical (b*c) ≤ 2*b := by
  intro c b
  have he : 0 < p*(p-1) := Nat.mul_pos hp.pos (by have := hp.two_le; omega)
  have hc : 1 < c := Nat.one_lt_pow he.ne' (by decide)
  have hcop : Coprime 2 (p^2) := ((Nat.coprime_primes Nat.prime_two hp).mpr ho.symm).pow_right _
  have hm := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime_pow_succ hp 1,pow_one] at hm
  have hd : p^2 ∣ b := (Nat.modEq_iff_dvd' (by omega : 1 ≤ c)).mp hm.symm
  refine ⟨hd,?_⟩
  obtain ⟨k,hk⟩ := hd
  have hkpos : k ≠ 0 := by intro hz; rw [hz,mul_zero] at hk; dsimp [b] at hk; omega
  have rp : radical (p^2) = p := by
    simpa using radical_pow_of_prime (Nat.prime_iff.mp hp) (by decide : (2 : ℕ) ≠ 0)
  have rc : radical c = 2 := by
    simpa [c] using radical_pow_of_prime (Nat.prime_iff.mp Nat.prime_two) he.ne'
  have aux {a b : ℕ} : radical (a*b) ≤ radical a * radical b :=
    Nat.le_of_dvd (Nat.mul_pos (radical_pos _) (radical_pos _)) radical_mul_dvd
  calc p * radical (b*c) ≤ p*(radical b * radical c) := Nat.mul_le_mul_left _ aux
       _ ≤ p*((p*k)*2) := by
          rw [rc,hk]; gcongr
          exact aux.trans (by rw [rp]; gcongr; exact radical_le_self_iff.mpr hkpos)
       _ = 2*b := by rw [hk]; ring

/-- **No constant multiple of the radical bounds every abc triple.**
For every natural number $M$, there are positive consecutive integers $b,c$ such that
$c=1+b$ and $M\operatorname{rad}(bc)<c$. Thus the positive triple $(1,b,c)$ is pairwise
coprime and violates the exponent-one inequality with constant $M$.

Source: A. Granville and T. J. Tucker, *It's as easy as abc*, p. 1227, after (9),
<https://dms.umontreal.ca/~andrew/PDF/abc.pdf>. -/
public theorem exists_consecutive_gt_mul_radical (M : ℕ) :
    ∃ b : ℕ, 0 < b ∧ M * radical (b*(b+1)) < b+1 := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (2*M+3)
  let c := 2^(p*(p-1)); let b := c-1
  have hc : 1 < c := Nat.one_lt_pow (Nat.mul_ne_zero h.ne_zero (by omega)) (by decide)
  have hbc : b+1 = c := by dsimp [b]; omega
  have hh := (prime_square_abc_family h (by omega : p ≠ 2)).2
  change p*radical (b*c) ≤ 2*b at hh
  refine ⟨b,by dsimp [b]; omega,?_⟩
  rw [hbc]; have hle := Nat.mul_le_mul_right (radical (b*c)) (show 2*M ≤ p by omega)
  nlinarith [hle,hh]

end Nat
