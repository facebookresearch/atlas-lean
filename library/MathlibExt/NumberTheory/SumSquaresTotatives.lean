/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic

/-!
# The second moment of the reduced residues

## References

* A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 6](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset6sol/),
  MIT OpenCourseWare, Spring 2012, problem 9(b–e), pp. 4–5.
-/

open Finset UniqueFactorizationMonoid

namespace Nat

private def sift (s : Finset ℕ) (n : ℕ) := (range n).filter fun j ↦ ∀ p ∈ s, ¬p ∣ j
private def squares (s : Finset ℕ) (n : ℕ) : ℤ := ∑ j ∈ sift s n, (j : ℤ) ^ 2

-- After excluding a new prime p, its multiples contribute p² times the previous sum.
private theorem remove_prime (s : Finset ℕ) {p : ℕ} (hp : p.Prime) (hps : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) (n : ℕ) :
    squares (insert p s) (p * n) = squares s (p * n) - (p : ℤ) ^ 2 * squares s n := by
  have same (x : ℕ) : (∀ q ∈ s, ¬q ∣ p * x) ↔ ∀ q ∈ s, ¬q ∣ x := by
    constructor
    · exact fun h q hq hx ↦ h q hq (dvd_mul_of_dvd_right hx p)
    · intro h q hq hd
      rcases (hs q hq).dvd_mul.mp hd with hd | hd
      · exact hps (((prime_dvd_prime_iff_eq (hs q hq) hp).mp hd) ▸ hq)
      · exact h q hq hd
  have M : ((sift s (p * n)).filter (p ∣ ·)) = (sift s n).image (p*·) := by
    ext x; simp only [sift, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨⟨hN, hc⟩, y, rfl⟩
      exact ⟨y, ⟨(Nat.mul_lt_mul_left hp.pos).mp hN, (same y).mp hc⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
      exact ⟨⟨(Nat.mul_lt_mul_left hp.pos).mpr hy, (same y).mpr hc⟩, dvd_mul_right p y⟩
  have R : ((sift s (p * n)).filter (fun i ↦ ¬p ∣ i)) = sift (insert p s) (p * n) := by
    ext x; simp [sift, and_comm, and_left_comm]
  have H := (sift s (p * n)).sum_filter_add_sum_filter_not (p ∣ ·) (fun j ↦ (j : ℤ) ^ 2)
  rw [M, R, sum_image (by intro x hx y hy h; exact Nat.eq_of_mul_eq_mul_left hp.pos h)] at H
  simp only [Nat.cast_mul, mul_pow, ← mul_sum] at H
  unfold squares; linarith only [H]

private theorem sum_sq_range (n : ℕ) :
    6 * (∑ j ∈ range n, (j : ℤ) ^ 2) = 2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.cast_succ]; linear_combination ih

private abbrev D (s : Finset ℕ) := ∏ p ∈ s, p
private abbrev T (s : Finset ℕ) : ℤ := ∏ p ∈ s, ((p : ℤ) - 1)

-- k is the number of complete blocks of length D(s). Keeping it arbitrary lets us
-- remove p below p*k*D(s), without any restriction on the multiplicity of p in k.
private theorem sift_formula (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) :
    6 * squares s (k * D s) = 2 * ((k : ℤ) * D s) ^ 2 * (k : ℤ) * T s +
      (-1:ℤ) ^ s.card * ((k : ℤ) * D s) * T s - (if s=∅ then 3 * ((k : ℤ) * D s) ^ 2 else 0) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp [squares, sift, D, T]; linear_combination sum_sq_range k
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (mem_insert_of_mem hq)
    rw [show D (insert p s) = p * D s from prod_insert hps,
      show T (insert p s) = ((p : ℤ) - 1) * T s from prod_insert hps, card_insert_of_notMem hps,
      show k * (p * D s) = p * (k * D s) by ring, remove_prime s hp hps hs', mul_sub]
    rw [← Nat.mul_assoc, ih hs' (p * k)]
    have h := ih hs' k
    simp only [Nat.cast_mul]
    simp only [Finset.insert_ne_empty, ite_false, sub_zero, pow_succ]
    split_ifs at h ⊢ <;> linear_combination -(p : ℤ) ^ 2 * h

/-- **Sum of the squares of the reduced residues.** For $n>1$ the sum of $j^2$ over the
positive integers $j<n$ coprime to $n$, multiplied by six, is
$2n^2\varphi(n)+(-1)^{\omega(n)}\varphi(n)\operatorname{rad}(n)$.
Here $\omega(n)$ is the number of distinct prime divisors. The index $0$ in the range
contributes nothing.

Source: A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 6](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset6sol/),
MIT OCW, Spring 2012, problem 9(b–e), pp. 4–5. -/
public theorem sum_sq_totatives {n : ℕ} (hn : 1 < n) :
    6 * (∑ j ∈ range n with j.Coprime n, (j : ℤ) ^ 2) =
      2 * (n : ℤ) ^ 2 * n.totient + (-1:ℤ) ^ n.primeFactors.card * n.totient * (radical n : ℕ) := by
  let s := n.primeFactors
  have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ prime_of_mem_primeFactors hp
  have hd : D s ∣ n := prod_primeFactors_dvd n
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < D s := prod_pos fun p hp ↦ (hs p hp).pos
  have he : k * D s = n := by simpa [Nat.mul_comm] using hk.symm
  have hA : n.totient * D s = n * ∏ p ∈ s, (p - 1) := totient_mul_prod_primeFactors n
  have phi : n.totient = k * (∏ p ∈ s, (p - 1)) := Nat.eq_of_mul_eq_mul_right hpos (by
    rw [hA,← he]; ring)
  have phi' : (n.totient:ℤ) = k * T s := by
    rw [phi]; push_cast; congr 1; apply prod_congr rfl
    intro p hp; exact Nat.cast_sub (hs p hp).one_le
  have hsne : s ≠ ∅ := (Nat.nonempty_primeFactors.mpr hn).ne_empty
  have H := sift_formula s hs k
  rw [he, ite_eq_right hsne] at H
  have hc : ((k : ℤ) * D s) = (n : ℤ) := by exact_mod_cast he
  rw [hc] at H
  have ident : sift s n = (range n).filter (fun j ↦ j.Coprime n) := by
    ext j; simp only [sift, mem_filter, mem_range]; apply and_congr_right; intro _
    constructor
    · intro h; by_contra hh; obtain ⟨p, hp, hpj, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩) hpj
    · intro h p hp hpj
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hs p hp, hpj, Nat.dvd_of_mem_primeFactors hp⟩) h
  unfold squares at H; rw [ident] at H
  rw [Nat.radical_eq_prod_primeFactors, phi']; change _ = _ + _ * _ * (D s:ℤ)
  linear_combination H - ((-1:ℤ) ^ s.card * T s) * (congrArg (fun z : ℤ ↦ z) hc)

end Nat
