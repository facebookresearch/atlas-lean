/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Fermat
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# Counting primes using the Fermat numbers

## References

* K.-D. Crisman, *Number Theory: In Context and Interactive*, §21.1.2, Fact 21.1.5,
  <https://math.gordon.edu/ntic/ntic2019/section-first-prime-pi.html>.
-/

namespace MetaMathlibExt

open Finset

private lemma count_fermat (m : ℕ) : m+2 ≤ (Nat.fermatNumber m).primeCounting := by
  let f (i : ℕ) := (Nat.fermatNumber i).minFac
  have hprime i : (f i).Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one _)
  have hinj : Function.Injective f := by
    intro i j h; by_contra hij
    apply (Nat.Prime.not_coprime_iff_dvd.mpr ⟨f i,hprime i,Nat.minFac_dvd _,h ▸ Nat.minFac_dvd _⟩)
      (Nat.coprime_fermatNumber_fermatNumber hij)
  let S := (range (m+1)).image f
  have h₂ : 2 ∉ S := by
    intro h; obtain ⟨j,_,hj⟩ := mem_image.mp h
    have H := Nat.minFac_dvd (Nat.fermatNumber j)
    change f j ∣ _ at H; rw [hj,Nat.fermatNumber] at H
    have hd : 2 ∣ 2^(2^j) := dvd_pow_self _ (by positivity)
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right hd).mp H)
  have sub : insert 2 S ⊆ (Nat.fermatNumber m).primesLE := by
    intro p h; rcases mem_insert.mp h with rfl | hp
    · exact Nat.mem_primesLE.mpr ⟨by have := Nat.three_le_fermatNumber m; omega,Nat.prime_two⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.minFac_le (by have := Nat.three_le_fermatNumber j; omega)).trans
        (Nat.fermatNumber_mono (by have := mem_range.mp hj; omega)),hprime j⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem h₂,Nat.primesLE_card_eq_primeCounting] at h
  change (Finset.image f _).card + 1 ≤ _ at h
  rw [card_image_of_injective _ hinj,card_range] at h; omega

/-- **Double-exponential bound on the $n$th prime.** With the primes indexed starting at zero,
the prime of index $n$ is at most $2^{2^n}$. Equivalently the usual $n$th prime, counted from
one, is at most $2^{2^{n-1}}$.

Source: K.-D. Crisman, *Number Theory: In Context and Interactive*, §21.1.2, Fact 21.1.5 and its
proof, <https://math.gordon.edu/ntic/ntic2019/section-first-prime-pi.html>. The index is shifted here so the first prime has index zero. -/
public theorem nth_prime_le_two_pow_two_pow (n : ℕ) : Nat.nth Nat.Prime n ≤ 2^(2^n) := by
  cases n with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ m =>
    have hcount := count_fermat m
    have h := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := Nat.fermatNumber m + 1)
      (k := m+1) hcount
    have he : 2^(2^m)+1 ≤ 2^(2^(m+1)) := by
      have hh : 2^(2^m) < 2^(2^(m+1)) := Nat.pow_lt_pow_right (by decide)
        (Nat.pow_lt_pow_right (by decide) (by omega))
      omega
    exact (Nat.lt_succ_iff.mp h).trans he

/-- **Double-logarithmic lower bound on prime counting.** For every integer $x>1$, strictly
more than $\log_2(\log_2 x)$ primes are at most $x$.

Source: K.-D. Crisman, *Number Theory: In Context and Interactive*, §21.1.2, Fact 21.1.5 and its
proof, <https://math.gordon.edu/ntic/ntic2019/section-first-prime-pi.html>. The source's integer lower bound $\lfloor\log_2(\log_2 x)\rfloor+1$ is
written here as the equivalent strict inequality. -/
public theorem logb_logb_lt_primeCounting {x : ℕ} (hx : 1 < x) :
    Real.logb 2 (Real.logb 2 x) < x.primeCounting := by
  have hnext : x+1 ≤ Nat.nth Nat.Prime x.primeCounting :=
    (Nat.gc_count_nth Nat.infinite_setOfPred_prime _ _).mp le_rfl
  have hh : x < 2^(2^x.primeCounting) :=
    lt_of_lt_of_le (by omega : x < Nat.nth Nat.Prime x.primeCounting)
      (nth_prime_le_two_pow_two_pow _)
  have h₁ := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<x)
    (by exact_mod_cast hh : (x:ℝ)<(2:ℝ)^(2^x.primeCounting))
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h₁
  push_cast at h₁
  have H := Real.logb_lt_logb (by norm_num : (1:ℝ)<2)
    (Real.logb_pos (by norm_num) (by exact_mod_cast hx)) h₁
  simpa [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using H

end MetaMathlibExt
