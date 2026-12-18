/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib

/-! # The first prime cutoff for positive trace quadrature -/

namespace MetaMathlibExt

open Finset

private def points (p : ℕ) : ℕ := 1 + ((List.range p).map fun x ↦
  (List.range p).countP fun y ↦ (y * (y + 1) + x * x) % p == x ^ 3 % p).sum

private def nodeQ (p : ℕ) : ℚ := ((p : ℚ) + 1 - points p) ^ 2 / p

private def primesTo (b : ℕ) : Finset ℕ := (range (b + 1)).filter fun p ↦ p.Prime ∧ p ≠ 11

private def nodes (p : ℕ) : ℝ := (nodeQ p : ℝ)

private def fit (b : ℕ) : Prop := ∃ w : ℕ → ℝ,
  (∀ p ∈ primesTo b, 0 ≤ w p) ∧ (∑ p ∈ primesTo b, w p) = 1 ∧
  (∑ p ∈ primesTo b, w p * nodes p) = 1 ∧ (∑ p ∈ primesTo b, w p * nodes p ^ 2) = 2 ∧
  (∑ p ∈ primesTo b, w p * nodes p ^ 3) = 5

private theorem priorQ : ∀ n : Fin 107, n.val.Prime → n.val ≠ 11 → nodeQ n.val ≤ 13 / 5 := by
  decide +kernel

private theorem blocked (b : ℕ) (hb : b < 107) : ¬fit b := by
  rintro ⟨w, hw, h0, h1, h2, h3⟩
  have neg : ∀ p ∈ primesTo b, nodes p ≤ 13 / 5 := by
    intro p hp
    obtain ⟨ha, prime, ne⟩ := mem_filter.mp hp
    have plt := mem_range.mp ha
    have q := priorQ ⟨p, by omega⟩ prime ne
    unfold nodes
    change nodeQ p ≤ (13 / 5 : ℚ) at q
    have z := (Rat.cast_le (K := ℝ)).mpr q
    norm_num at z ⊢
    exact z
  have n : (∑ p ∈ primesTo b, w p * ((nodes p - 13 / 5) * (nodes p - 3 / 8) ^ 2)) ≤ 0 :=
    Finset.sum_nonpos fun p hp ↦ mul_nonpos_of_nonneg_of_nonpos (hw p hp)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (neg p hp)) (sq_nonneg _))
  have poly (p : ℕ) : w p * ((nodes p - 13 / 5) * (nodes p - 3 / 8) ^ 2) =
      w p * nodes p ^ 3 - (67 / 20) * (w p * nodes p ^ 2) +
        (669 / 320) * (w p * nodes p) - (117 / 320) * w p := by ring
  simp_rw [poly] at n
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    h3, h2, h1, h0] at n
  norm_num at n

private def ps : Fin 4 → ℕ := ![19, 67, 13, 107]
private def weights : Fin 4 → ℚ :=
  ![80561 / 254016, 29174011 / 116983825, 1597219 / 5800000, 2108299003 / 13336650000]
private def xvals : Fin 4 → ℚ := ![0, 49 / 67, 16 / 13, 324 / 107]
private theorem pts : ∀ i : Fin 4, nodeQ (ps i) = xvals i := by decide +kernel
private theorem supp : ∀ i : Fin 4, ps i ∈ primesTo 107 := by decide +kernel
private theorem wp : ∀ i : Fin 4, 0 < weights i := by decide +kernel
private theorem moments : ∀ i : Fin 4, ∑ j, weights j * xvals j ^ i.val = ![1, 1, 2, 5] i := by
  decide +kernel

private def weight (p : ℕ) : ℝ := ∑ j : Fin 4, if p = ps j then (weights j : ℝ) else 0

private theorem weighted (f : ℕ → ℝ) : (∑ p ∈ primesTo 107, weight p * f p) =
    ∑ i : Fin 4, (weights i : ℝ) * f (ps i) := by
  simp only [weight, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]; apply sum_congr rfl; intro i _
  simp [supp]

private theorem positive : fit 107 := by
  have e (j : Fin 4) : ∑ p ∈ primesTo 107, weight p * nodes p ^ j.val =
      ((![1, 1, 2, 5] j : ℚ) : ℝ) := by
    rw [weighted]; simp only [nodes, pts]; exact_mod_cast moments j
  refine ⟨weight, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _; exact sum_nonneg fun i _ ↦ by split_ifs <;> positivity [wp i]
  · simpa using e 0
  · simpa using e 1
  · simpa using e 2
  · simpa using e 3

-- Below the cutoff 107 every node is at most $13/5$. The cubic $(X-13/5)(X-3/8)^2$ is
-- nonpositive at those nodes, yet the prescribed moments give it the value $1/40$, so no
-- nonnegative weights exist there (`blocked`). This is an exact finite moment problem, not an
-- estimate of convergence to the semicircle law.
/-- **The first prime cutoff for positive trace quadrature**

For $E:y^2+y=x^3-x^2$ put $a_p=p+1-\#E(\mathbb F_p)$, counting the point at infinity, and
$x_p=a_p^2/p$ at primes $p\ne11$. The least $B$ for which some weights $w_p\ge0$ on the primes
$p\le B$, $p\ne11$, satisfy $\sum_p w_p x_p^k=1,1,2,5$ for $k=0,1,2,3$ is $B=107$. One such
choice at $B=107$ is supported on $p=19,67,13,107$, whose nodes are $0,49/67,16/13,324/107$. In
that order its weights $80561/254016$, $29174011/116983825$, $1597219/5800000$ and
$2108299003/13336650000$ are positive and give these four moments.

Source: Barry Mazur, [*Finding Meaning in Error Terms*](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Finding-Meaning-in-Error-Terms.pdf#page=17)
§§2.1–2.2, pp. 17–20, and §§3.1–3.2, pp. 24–27, for the curve, traces and semicircle
distribution. The moments $1,1,2,5$, the minimal cutoff, the positive weights and the separating
polynomial are derived here. -/
public theorem first_prime_cutoff_for_positive_trace_quadrature :
    let points (p : ℕ) : ℕ := 1 + ((List.range p).map fun x ↦
      (List.range p).countP fun y ↦ (y * (y + 1) + x * x) % p == x ^ 3 % p).sum
    let nodeQ (p : ℕ) : ℚ := ((p : ℚ) + 1 - points p) ^ 2 / p
    let primesTo (b : ℕ) : Finset ℕ := (range (b + 1)).filter fun p ↦ p.Prime ∧ p ≠ 11
    let nodes (p : ℕ) : ℝ := (nodeQ p : ℝ)
    let fit (b : ℕ) : Prop := ∃ w : ℕ → ℝ,
      (∀ p ∈ primesTo b, 0 ≤ w p) ∧ (∑ p ∈ primesTo b, w p) = 1 ∧
      (∑ p ∈ primesTo b, w p * nodes p) = 1 ∧ (∑ p ∈ primesTo b, w p * nodes p ^ 2) = 2 ∧
      (∑ p ∈ primesTo b, w p * nodes p ^ 3) = 5
    let ps : Fin 4 → ℕ := ![19, 67, 13, 107]
    let weights : Fin 4 → ℚ :=
      ![80561 / 254016, 29174011 / 116983825, 1597219 / 5800000, 2108299003 / 13336650000]
    let xvals : Fin 4 → ℚ := ![0, 49 / 67, 16 / 13, 324 / 107]
    IsLeast {b : ℕ | fit b} 107 ∧ (∀ i : Fin 4, nodeQ (ps i) = xvals i ∧ 0 < weights i) ∧
      ∀ i : Fin 4, ∑ j, weights j * xvals j ^ i.val = ![1, 1, 2, 5] i := by
  refine ⟨⟨positive, ?_⟩, fun i ↦ ⟨pts i, wp i⟩, moments⟩
  intro b hb; by_contra! h; exact blocked b h hb

end MetaMathlibExt
