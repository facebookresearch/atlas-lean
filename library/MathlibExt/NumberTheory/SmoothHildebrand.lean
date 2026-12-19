/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

/-!
# The Chebyshev–Hildebrand identity for smooth numbers
-/

namespace Nat
open Finset ArithmeticFunction

private lemma fiber (N Y d : ℕ) (hd : d ∈ smoothNumbers Y) :
    ((smoothNumbersUpTo N Y).filter (d ∣ ·)).card = (smoothNumbersUpTo (N/d) Y).card := by
  have hpos := Nat.pos_of_ne_zero (ne_zero_of_mem_smoothNumbers hd)
  let S := smoothNumbersUpTo (N/d) Y
  have he : (smoothNumbersUpTo N Y).filter (d ∣ ·) = S.image (· * d) := by
    ext n; simp only [mem_filter, mem_image, mem_smoothNumbersUpTo]; constructor
    · rintro ⟨⟨hle,hn⟩,⟨m,rfl⟩⟩
      refine ⟨m,mem_smoothNumbersUpTo.mpr ⟨(Nat.le_div_iff_mul_le hpos).mpr ?_,
        mem_smoothNumbers_of_dvd hn (dvd_mul_left ..)⟩,mul_comm ..⟩
      simpa only [mul_comm] using hle
    · rintro ⟨m,hm,rfl⟩; obtain ⟨hle,hs⟩ := mem_smoothNumbersUpTo.mp hm
      exact ⟨⟨(Nat.le_div_iff_mul_le hpos).mp hle, mul_mem_smoothNumbers hs hd⟩,dvd_mul_left ..⟩
  rw [he, Finset.card_image_of_injOn]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hpos h

/-- **Logarithmic sum over smooth integers.**
For positive $n\le N$ whose prime divisors are less than $Y$, the sum of $\log n$ equals
$\sum_d\Lambda(d)\Psi(\lfloor N/d\rfloor,Y)$ over the same smooth set of $d$. Here $\Psi$
uses the strict prime cutoff $p<Y$; the von Mangoldt weight restricts $d$ to prime powers.

Source: A. Granville, [*Smooth numbers: computational number theory and beyond*](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf), §3.6, p. 286, divisor-sum proof of (3.12). -/
public theorem smooth_log_sum (N Y : ℕ) :
    ∑ n ∈ smoothNumbersUpTo N Y, Real.log n = ∑ d ∈ smoothNumbersUpTo N Y,
      vonMangoldt d * (smoothNumbersUpTo (N / d) Y).card := by
  let S := smoothNumbersUpTo N Y
  have he (n : ℕ) (hn : n ∈ S) : n.divisors = S.filter (· ∣ n) := by
    obtain ⟨h₀,h₁⟩ := mem_smoothNumbersUpTo.mp hn; ext d
    rw [mem_divisors,mem_filter]; constructor
    · intro h; exact ⟨mem_smoothNumbersUpTo.mpr ⟨(le_of_dvd (pos_of_ne_zero h.2) h.1).trans h₀,
        mem_smoothNumbers_of_dvd h₁ h.1⟩, h.1⟩
    · intro h; exact ⟨h.2, ne_zero_of_mem_smoothNumbers h₁⟩
  change ∑ n ∈ S, _ = ∑ d ∈ S, _
  calc _ = ∑ n ∈ S, ∑ d ∈ S, if d ∣ n then vonMangoldt d else 0 := by
         apply sum_congr rfl; intro n hn; rw [← sum_filter, ← he n hn, vonMangoldt_sum]
       _ = _ := by
         rw [sum_comm]; apply sum_congr rfl; intro d hd
         rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm,
           fiber N Y d (mem_smoothNumbersUpTo.mp hd).2]

/-- **Discrete Chebyshev–Hildebrand identity.**
For the smooth counting function $S(k)=\#\{n\le k:n>0,\ p\mid n\Rightarrow p<Y\}$,
$S(N)\log N$ equals the sum of $S(k)(\log(k+1)-\log k)$ for $0\le k<N$ plus the
prime-power sum $\sum_{d\le N,\ d\text{ smooth}}\Lambda(d)S(\lfloor N/d\rfloor)$.

Source: A. Granville, [*Smooth numbers: computational number theory and beyond*](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf), §3.6, (3.12), p. 286. The integral of the step counting function is expressed here as a finite sum. -/
public theorem smooth_count_log_identity (N Y : ℕ) :
    (smoothNumbersUpTo N Y).card * Real.log N =
      (∑ k ∈ range N, (smoothNumbersUpTo k Y).card * (Real.log (k+1 : ℕ) - Real.log k)) +
      ∑ d ∈ smoothNumbersUpTo N Y, vonMangoldt d * (smoothNumbersUpTo (N / d) Y).card := by
  rw [← smooth_log_sum]
  induction N with
  | zero =>
    have he : smoothNumbersUpTo 0 Y = ∅ := eq_empty_of_forall_notMem fun n h =>
      (ne_zero_of_mem_smoothNumbers (mem_smoothNumbersUpTo.mp h).2)
        (Nat.eq_zero_of_le_zero (mem_smoothNumbersUpTo.mp h).1)
    simp [he]
  | succ N ih =>
    rw [sum_range_succ]
    have hnot : N+1 ∉ smoothNumbersUpTo N Y := fun h => (Nat.not_succ_le_self _)
      (mem_smoothNumbersUpTo.mp h).1
    by_cases h : N+1 ∈ smoothNumbers Y
    · have he : smoothNumbersUpTo (N+1) Y = insert (N+1) (smoothNumbersUpTo N Y) := by
        ext n; simp only [mem_insert, mem_smoothNumbersUpTo]; grind
      rw [he, sum_insert hnot, card_insert_of_notMem hnot, Nat.cast_add_one]; linarith
    · have he : smoothNumbersUpTo (N+1) Y = smoothNumbersUpTo N Y := by
        ext n; simp only [mem_smoothNumbersUpTo]; grind
      rw [he]; linarith

end Nat
