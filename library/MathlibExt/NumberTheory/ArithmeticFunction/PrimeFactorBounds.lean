/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! # Bounds from a lower cutoff on prime divisors -/

namespace ArithmeticFunction

/-- If `y` is nonnegative and every prime divisor of a nonzero natural number `n` is at least `y`,
then `y ^ cardFactors n ≤ n`, with prime factors counted with multiplicity.

The proof is adapted from an earlier formalization of A. Granville, D. Koukoulopoulos,
and K. Matomäki, *When the sieve works* (2012), arXiv:1205.0413. -/
public theorem pow_cardFactors_le_of_le_prime_dvd {n : ℕ} (hn : n ≠ 0) {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → y ≤ (p : ℝ)) : y ^ cardFactors n ≤ (n : ℝ) := by
  have hfactor : ∀ p ∈ n.primeFactorsList, y ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hprime, hdvd⟩ := (Nat.mem_primeFactorsList hn).mp hp
    exact h p hprime hdvd
  simpa only [List.map_const', List.prod_replicate, ← Nat.cast_list_prod,
    Nat.prod_primeFactorsList hn, cardFactors_apply] using
    List.prod_map_le_prod_map₀ (s := n.primeFactorsList) (fun _ => y) (fun p => (p : ℝ))
      (fun _ _ => hy) hfactor

private theorem length_filter_add_length_filter_compl {α : Type*} (f : α → Bool)
    (l : List α) : (l.filter f).length + (l.filter fun p => !(f p)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : f a <;> simp [h] <;> omega

/-- **Bounding the number of prime factors from two cutoffs.** Let $n$ be a positive integer,
$s$ and $t$ nonnegative integers, and $1 \le z \le y$ real numbers. Suppose each prime divisor
of $n$ is at least $z$, and at most $s$ prime factors of $n$ are strictly below $y$.
If $n < z^s y^t$, then $n$ has fewer than $s+t$ prime factors. Both counts include multiplicity. -/
public theorem cardFactors_lt_add_of_two_cutoffs {n s t : ℕ} {z y : ℝ} (hn : n ≠ 0)
    (hz : 1 ≤ z) (hzy : z ≤ y) (hlower : ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ))
    (hsmall : (n.primeFactorsList.filter fun p : ℕ => decide ((p : ℝ) < y)).length ≤ s)
    (hupper : (n : ℝ) < z ^ s * y ^ t) : cardFactors n < s + t := by
  let l := n.primeFactorsList
  let f : ℕ → Bool := fun p => decide ((p : ℝ) < y)
  let u := (l.filter f).length
  let v := (l.filter fun p => !(f p)).length
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hy₁ : 1 ≤ y := hz.trans hzy
  have hy₀ : 0 ≤ y := zero_le_one.trans hy₁
  have hu : u ≤ s := hsmall
  have huv : u + v = cardFactors n := by
    simpa only [cardFactors_apply, l, u, v] using length_filter_add_length_filter_compl f l
  have hleft : z ^ u ≤ ((l.filter f).map fun p : ℕ => (p : ℝ)).prod := by
    simpa only [u, List.map_const', List.prod_replicate] using
      List.prod_map_le_prod_map₀ (s := l.filter f) (fun _ => z) (fun p => (p : ℝ))
        (fun _ _ => hz₀) (fun p hp => by
          obtain ⟨hprime, hdvd⟩ := (Nat.mem_primeFactorsList hn).mp (List.mem_filter.mp hp).1
          exact hlower p hprime hdvd)
  have hright : y ^ v ≤ ((l.filter fun p => !(f p)).map fun p : ℕ => (p : ℝ)).prod := by
    simpa only [v, List.map_const', List.prod_replicate] using
      List.prod_map_le_prod_map₀ (s := l.filter fun p => !(f p)) (fun _ => y)
        (fun p => (p : ℝ)) (fun _ _ => hy₀) (fun p hp => by
          have hp' := (List.mem_filter.mp hp).2
          simpa [f, not_lt] using hp')
  have hsize : z ^ u * y ^ v ≤ (n : ℝ) := by
    calc
      _ ≤ ((l.filter f).map fun p : ℕ => (p : ℝ)).prod *
          ((l.filter fun p => !(f p)).map fun p : ℕ => (p : ℝ)).prod :=
        mul_le_mul hleft hright (pow_nonneg hy₀ _) ((pow_nonneg hz₀ _).trans hleft)
      _ = (l.map fun p : ℕ => (p : ℝ)).prod := by
        have hcompl : (fun p : ℕ => !(f p)) =
            (fun p : ℕ => decide (¬ ((p : ℝ) < y))) := by
          funext p
          by_cases hp : (p : ℝ) < y <;> simp [f, hp]
        rw [hcompl]
        exact List.prod_map_filter_mul_prod_map_filter_not
          (fun p : ℕ => (p : ℝ) < y) (fun p : ℕ => (p : ℝ)) l
      _ = (l.prod : ℝ) := (Nat.cast_list_prod l).symm
      _ = (n : ℝ) := congrArg (fun q : ℕ => (q : ℝ)) (Nat.prod_primeFactorsList hn)
  refine lt_of_not_ge ?_
  intro hlarge
  have hv : s - u + t ≤ v := by omega
  apply (not_le_of_gt hupper)
  calc
    z ^ s * y ^ t = z ^ u * (z ^ (s - u) * y ^ t) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hu]
    _ ≤ z ^ u * (y ^ (s - u) * y ^ t) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₀ hzy _) (pow_nonneg hy₀ _))
        (pow_nonneg hz₀ _)
    _ = z ^ u * y ^ (s - u + t) := by rw [pow_add]
    _ ≤ z ^ u * y ^ v :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy₁ hv) (pow_nonneg hz₀ _)
    _ ≤ (n : ℝ) := hsize

end ArithmeticFunction
