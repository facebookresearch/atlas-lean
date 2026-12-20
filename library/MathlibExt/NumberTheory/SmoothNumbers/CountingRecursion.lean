/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The Buchstab–de Bruijn identity

Each smooth number other than one is recovered uniquely by multiplying its largest prime factor
by a smaller number all of whose prime factors are at most that prime.

## References

* A. Granville, *Smooth numbers: computational number theory and beyond*, MSRI Publications 44
  (2008), §3.5, p. 285, equation (3.10).
-/

open Finset

namespace Nat

private lemma prime_factor_le {p m q : ℕ} (hp : p.Prime) (hm : m ∈ smoothNumbers (p + 1))
    (hq : q.Prime) (hd : q ∣ p * m) : q ≤ p := by
  rcases hq.dvd_mul.mp hd with h | h
  · exact (prime_dvd_prime_iff_eq hq hp).mp h |>.le
  · exact Nat.le_of_lt_succ (mem_smoothNumbers'.mp hm q hq h)

private lemma smooth_count_rec (N Y : ℕ) (hN : 1 ≤ N) :
    #(smoothNumbersUpTo N (Y + 1)) =
      1 + ∑ p ∈ (min N Y).primesLE, #(smoothNumbersUpTo (N / p) (p + 1)) := by
  let S := smoothNumbersUpTo N (Y + 1)
  let P := (min N Y).primesLE
  let C (p : ℕ) := smoothNumbersUpTo (N / p) (p + 1)
  have hone : 1 ∈ S := mem_smoothNumbersUpTo.mpr ⟨hN, by simp [mem_smoothNumbers]⟩
  have heq : #(P.sigma C) = #(S.erase 1) := by
    apply card_bij (fun (a : Σ _ : ℕ, ℕ) _ => a.1 * a.2)
    · rintro ⟨p, m⟩ h
      obtain ⟨hp, hm⟩ := mem_sigma.mp h
      obtain ⟨hle, hprime⟩ := mem_primesLE.mp hp
      obtain ⟨hN', hs⟩ := mem_smoothNumbersUpTo.mp hm
      have hm₀ := ne_zero_of_mem_smoothNumbers hs
      refine mem_erase.mpr ⟨fun h1 => hprime.not_dvd_one (h1 ▸ dvd_mul_right p m),
        mem_smoothNumbersUpTo.mpr ⟨?_, mem_smoothNumbers'.mpr ?_⟩⟩
      · simpa [mul_comm] using (le_div_iff_mul_le hprime.pos).mp hN'
      · intro q hq hd
        exact lt_succ_of_le ((prime_factor_le hprime hs hq hd).trans ((le_min_iff.mp hle).2))
    · rintro ⟨p, m⟩ h ⟨q, k⟩ h' he
      obtain ⟨hp, hm⟩ := mem_sigma.mp h
      obtain ⟨hq, hk⟩ := mem_sigma.mp h'
      have hp' := (mem_primesLE.mp hp).2
      have hq' := (mem_primesLE.mp hq).2
      change p * m = q * k at he
      have hpq : p = q := le_antisymm
        (prime_factor_le hq' (mem_smoothNumbersUpTo.mp hk).2 hp' (he ▸ dvd_mul_right p m))
        (prime_factor_le hp' (mem_smoothNumbersUpTo.mp hm).2 hq' (he.symm ▸ dvd_mul_right q k))
      subst q
      exact congrArg (Sigma.mk p) (Nat.eq_of_mul_eq_mul_left hp'.pos he)
    · intro n hn
      obtain ⟨hn1, hns⟩ := mem_erase.mp hn
      obtain ⟨hnN, hny⟩ := mem_smoothNumbersUpTo.mp hns
      have hn₀ := ne_zero_of_mem_smoothNumbers hny
      have hne : n.primeFactors.Nonempty := nonempty_primeFactors.mpr (by omega)
      let p := n.primeFactors.max' hne
      have hp := mem_primeFactors.mp (n.primeFactors.max'_mem hne)
      have hpmax {q} (hq : q.Prime) (hd : q ∣ n) : q ≤ p :=
        le_max' _ _ (mem_primeFactors.mpr ⟨hq, hd, hn₀⟩)
      refine ⟨⟨p, n / p⟩, mem_sigma.mpr ⟨mem_primesLE.mpr ⟨le_min ?_ ?_, hp.1⟩,
        mem_smoothNumbersUpTo.mpr ⟨Nat.div_le_div_right hnN, mem_smoothNumbers'.mpr ?_⟩⟩,
        Nat.mul_div_cancel' hp.2.1⟩
      · exact (le_of_dvd (Nat.pos_of_ne_zero hn₀) hp.2.1).trans hnN
      · exact Nat.le_of_lt_succ (mem_smoothNumbers'.mp hny p hp.1 hp.2.1)
      · intro q hq hd
        exact lt_succ_of_le (hpmax hq (hd.trans (div_dvd_of_dvd hp.2.1)))
  rw [Finset.card_sigma] at heq
  change #S = 1 + ∑ p ∈ P, #(C p)
  rw [heq, add_comm, card_erase_add_one hone]

/-- **Smooth-number counting recursion.** For real $x \ge 1$ and $y \in \mathbb{R}$, let
$\Psi(x,y)$ count the positive integers at most $x$ all of whose prime factors are at most $y$,
including $1$. Then $\Psi(x,y)=1+\sum_{p\le\min(x,y)}\Psi(x/p,p)$, with the sum over primes.
Granville's equation (3.10) assumes $y \ge 1$; the statement for arbitrary $y \in \mathbb{R}$ is
proved here.

Source: A. Granville, *Smooth numbers: computational number theory and beyond*, §3.5, p. 285,
equation (3.10). -/
public theorem card_smoothNumbersUpTo_eq_one_add_sum (x y : ℝ) (hx : 1 ≤ x) :
    #(smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)) = 1 + ∑ p ∈ (min ⌊x⌋₊ ⌊y⌋₊).primesLE,
      #(smoothNumbersUpTo ⌊x / p⌋₊ (p + 1)) := by
  simpa only [floor_div_natCast] using smooth_count_rec ⌊x⌋₊ ⌊y⌋₊ (by simpa)

end Nat
