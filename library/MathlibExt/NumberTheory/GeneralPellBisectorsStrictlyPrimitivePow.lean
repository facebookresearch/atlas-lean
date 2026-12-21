/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Powers of strictly primitive solutions

For a square-free integer `d > 1`, an odd prime `p`, and positive natural numbers `m` and `n`,
`strictlyPrimitive_pow` preserves coprimality of the real coordinate and `d` times the imaginary
coordinate when the absolute starting norm is `p ^ m`. The resulting absolute norm is
`p ^ (m * n)`. The proof uses the real-coordinate recurrence modulo the odd prime and the
norm homomorphism.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, Proposition 3(b).
-/

namespace MetaMathlibExt

private theorem re_pow_succ_succ (d : ℤ) (a : ℤ√d) (n : ℕ) :
    (a ^ (n + 2)).re = 2 * a.re * (a ^ (n + 1)).re - a.norm * (a ^ n).re := by
  simp only [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def]
  ring

/-- **Powers of strictly primitive solutions.** Let $d > 1$ be a square-free integer, $p$ an odd
prime, and $m, n > 0$ natural numbers. Write elements of $\mathbb{Z}[\sqrt{d}]$ as $u + v\sqrt{d}$
with integers $u, v$, and let $N(u + v\sqrt{d}) = u^2 - d v^2$ be the norm. If
$a = u + v\sqrt{d}$ satisfies $|N(a)| = p^m$ with $u$ and $d v$ coprime, then
$a^n = u' + v'\sqrt{d}$ satisfies $|N(a^n)| = p^{mn}$ with $u'$ and $d v'$ coprime; that is, $a^n$
gives a strictly primitive solution of $|x^2 - d y^2| = p^{mn}$.

The source states this without $p \ne 2$, and it fails for $p = 2$: for $d = 3$ and
$a = 1 + \sqrt{3}$ we have $N(a) = -2$, but $a^2 = 4 + 2\sqrt{3}$ and $\gcd(4, 6) = 2$. The sign
$\pm$ in the source's equation (14) is dropped.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Proposition 3(b)
(`integers-2024-A111-prop-3`). -/
public theorem strictlyPrimitive_pow (d : ℤ) (hd : 1 < d) (hsq : Squarefree d) (p : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (a : ℤ√d)
    (ha : IsCoprime a.re (d * a.im)) (hN : |a.norm| = (p : ℤ) ^ m) :
    IsCoprime (a ^ n).re (d * (a ^ n).im) ∧ |(a ^ n).norm| = (p : ℤ) ^ (m * n) := by
  obtain ⟨_, _⟩ := And.intro hd hsq
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnorm : (a ^ n).norm = a.norm ^ n := map_pow Zsqrtd.normMonoidHom a n
  have habs : a.norm.natAbs = p ^ m := by
    rw [← Int.natCast_natAbs] at hN
    exact_mod_cast hN
  have hpn : (p : ℤ) ∣ a.norm := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast, habs] using dvd_pow_self p (by omega : m ≠ 0)
  have hu : ¬(p : ℤ) ∣ a.re := by
    intro h
    have hv : (p : ℤ) ∣ d * a.im := by
      have hvv : (p : ℤ) ∣ d * a.im * a.im := by
        convert dvd_sub (dvd_mul_of_dvd_left h a.re) hpn using 1
        rw [Zsqrtd.norm_def]
        ring
      rcases hpz.dvd_or_dvd hvv with hv | hv
      · exact hv
      · exact dvd_mul_of_dvd_right hv d
    exact hpz.not_isUnit (ha.isUnit_of_dvd' h hv)
  have htwo : ¬(p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    exact hp2 (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (by simpa using h' : p ∣ 2 ^ 1))
  have hreal : ∀ k : ℕ, 0 < k → ¬(p : ℤ) ∣ (a ^ k).re := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => intro hk; omega
    | one => simpa only [pow_one] using fun (_ : 0 < (1 : ℕ)) ↦ hu
    | more k _ ih =>
      intro _ hk
      have hmul : (p : ℤ) ∣ 2 * a.re * (a ^ (k + 1)).re := by
        rw [re_pow_succ_succ] at hk
        convert dvd_add hk (dvd_mul_of_dvd_left hpn (a ^ k).re) using 1
        ring
      rcases hpz.dvd_or_dvd hmul with h | h
      · rcases hpz.dvd_or_dvd h with h | h
        · exact htwo h
        · exact hu h
      · exact ih (by omega) h
  refine ⟨?_, ?_⟩
  · apply IsRelPrime.isCoprime
    intro k hre him
    by_contra hk
    obtain ⟨q, hq, hqk⟩ := Int.exists_prime_and_dvd
      (fun h ↦ hk (Int.isUnit_iff_natAbs_eq.mpr h))
    have hqre : q ∣ (a ^ n).re := dvd_trans hqk hre
    have hqim : q ∣ d * (a ^ n).im := dvd_trans hqk him
    have hqnorm : q ∣ (a ^ n).norm := by
      rw [Zsqrtd.norm_def]
      exact dvd_sub (dvd_mul_of_dvd_left hqre _) (dvd_mul_of_dvd_left hqim _)
    rw [hnorm] at hqnorm
    have hqp : q.natAbs = p := Nat.prime_eq_prime_of_dvd_pow
      (Int.prime_iff_natAbs_prime.mp hq) hp
      (by simpa only [habs] using Int.natAbs_dvd_natAbs.mpr (hq.dvd_of_dvd_pow hqnorm))
    apply hreal n hn
    rw [← hqp]
    exact Int.natAbs_dvd.mpr hqre
  · rw [hnorm, abs_pow, hN, ← pow_mul]

end MetaMathlibExt
