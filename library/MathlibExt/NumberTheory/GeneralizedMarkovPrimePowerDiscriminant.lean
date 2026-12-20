/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Int
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation

/-!
# The discriminant of a prime-power generalized Markov number

For an odd prime $p$ and $m \ge 2$, suppose a $k$-generalized Markov number is $p^m$ or $2p^m$.
If $p$ divides $k^2-4$, the Markov equation modulo $p^2$ and pairwise coprimality force $p^2$
to divide $k+2$ or $k-2$. When $k$ is even and at least $4$, the factor of $2$ can be canceled,
so the obstruction is divisibility of $k/2+1$ or $k/2-1$ by $p^2$.

The Markov-number hypothesis is essential to the argument as given in Proposition 4.16.
Without it the printed conditions fail to imply the conclusion: for $k=4$ and $p=3$,
$9$ divides neither $3$ nor $1$, but $3$ divides $12$.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, pp. 1–27, Proposition 4.16 and its proof
  (pp. 24–25), and Proposition 2.3 (p. 8) for pairwise coprimality.
* Yasuaki Gyoda and Kodai Matsushita, *Generalization of Markov Diophantine Equation via
  Generalized Cluster Algebra*, The Electronic Journal of Combinatorics 30 (2023), no. 4,
  Article P4.10, pp. 1–20, Corollary 8 (p. 8), cited for pairwise coprimality.
-/

namespace MetaMathlibExt

/-- **Discriminant condition for prime-power generalized Markov numbers.** Let $p$ be an odd
prime and $m \ge 2$, and suppose that some $k$-generalized Markov number $b$ equals $p^m$ or
$2p^m$. Suppose moreover that either $k \ge 4$ is even and $p^2$ divides neither $k/2 + 1$ nor
$k/2 - 1$, or $k$ is odd and $p^2$ divides neither $k + 2$ nor $k - 2$. Then $p$ does not
divide $k^2 - 4$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 4.16 and its proof. -/
public theorem not_dvd_sq_sub_four_of_genMarkovNumber_prime_pow {k p m b : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m) (hb : IsGenMarkovNumber k b)
    (hbp : b = p ^ m ∨ b = 2 * p ^ m)
    (hk : (4 ≤ k ∧ Even k ∧ ¬ p ^ 2 ∣ k / 2 + 1 ∧ ¬ p ^ 2 ∣ k / 2 - 1) ∨
      (Odd k ∧ ¬ (p : ℤ) ^ 2 ∣ (k : ℤ) + 2 ∧ ¬ (p : ℤ) ^ 2 ∣ (k : ℤ) - 2)) :
    ¬ (p : ℤ) ∣ (k : ℤ) ^ 2 - 4 := by
  intro hdisc
  have hb₂ : p ^ 2 ∣ b := by
    rcases hbp with rfl | rfl
    · exact pow_dvd_pow p hm
    · exact dvd_mul_of_dvd_right (pow_dvd_pow p hm) 2
  obtain ⟨a, c, ht, hcop₀⟩ := isGenMarkovNumber_iff_exists_coprime_triple.mp hb
  have hcop : IsCoprime ((p : ℤ) ^ 2) ((a : ℤ) * c) := by
    exact_mod_cast hcop₀.of_dvd_left hb₂
  have heq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + k * (b * (c : ℤ) + c * a + a * b) =
      (3 + 3 * (k : ℤ)) * a * b * c := by
    exact_mod_cast (isGenMarkovTriple_iff.mp ht).2.2.2
  have hb₂' : (p : ℤ) ^ 2 ∣ (b : ℤ) := by exact_mod_cast hb₂
  have hform : (p : ℤ) ^ 2 ∣ (a : ℤ) ^ 2 + (c : ℤ) ^ 2 + k * a * c := by
    calc
      (p : ℤ) ^ 2 ∣ (b : ℤ) * ((3 + 3 * (k : ℤ)) * a * c - b - k * (c + (a : ℤ))) :=
        dvd_mul_of_dvd_left hb₂' _
      _ = (a : ℤ) ^ 2 + (c : ℤ) ^ 2 + k * a * c := by linear_combination -heq
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hp₁ : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ (by decide)
  -- Each linear factor that vanishes modulo p then vanishes modulo p².
  have liftFactor {u t : ℤ} (ht : (p : ℤ) ∣ t)
      (h : (a : ℤ) ^ 2 + (c : ℤ) ^ 2 + k * a * c = u ^ 2 + t * ((a : ℤ) * c)) :
      (p : ℤ) ^ 2 ∣ t := by
    have hf : (p : ℤ) ^ 2 ∣ u ^ 2 + t * ((a : ℤ) * c) := h ▸ hform
    have hu : (p : ℤ) ∣ u ^ 2 := by
      simpa only [add_sub_cancel_right] using
        dvd_sub (hp₁.trans hf) (dvd_mul_of_dvd_left ht ((a : ℤ) * c))
    have hu₂ := pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow hu) 2
    apply hcop.dvd_of_dvd_mul_right
    simpa only [add_sub_cancel_left] using dvd_sub hf hu₂
  rw [show (4 : ℤ) = 2 ^ 2 by decide, sq_sub_sq] at hdisc
  have hfactor : (p : ℤ) ^ 2 ∣ (k : ℤ) + 2 ∨ (p : ℤ) ^ 2 ∣ (k : ℤ) - 2 :=
    (hp'.dvd_or_dvd hdisc).imp
      (fun h => liftFactor (u := (a : ℤ) - c) h (by ring))
      (fun h => liftFactor (u := (a : ℤ) + c) h (by ring))
  rcases hk with ⟨hk₄, ⟨s, rfl⟩, hplus, hminus⟩ | ⟨_, hplus, hminus⟩
  · have htwo : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
      (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
    have hcancel : IsCoprime ((p : ℤ) ^ 2) (2 : ℤ) := by
      exact_mod_cast htwo.pow_left (n := 2)
    have hhalf : (s + s) / 2 = s := by omega
    rcases hfactor with h | h
    · apply hplus
      rw [hhalf]
      have hd := hcancel.dvd_of_dvd_mul_left
        (show (p : ℤ) ^ 2 ∣ (2 : ℤ) * ((s : ℤ) + 1) by convert h using 1; push_cast; ring)
      exact_mod_cast hd
    · apply hminus
      rw [hhalf]
      have hs : 1 ≤ s := by omega
      have hd := hcancel.dvd_of_dvd_mul_left
        (show (p : ℤ) ^ 2 ∣ (2 : ℤ) * ((s : ℤ) - 1) by convert h using 1; push_cast; ring)
      exact Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow, Int.natCast_sub hs,
        Int.natCast_one] using hd)
  · exact hfactor.elim hplus hminus

end MetaMathlibExt
