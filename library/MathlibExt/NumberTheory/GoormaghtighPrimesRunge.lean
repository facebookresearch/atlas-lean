/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GoormaghtighSieve
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Goormaghtigh solutions with a common degree factor

For each pair of lengths choose a common divisor `d` of the two degrees and approximate
both scaled `d`th roots by polynomials. Below a cutoff `X` we sieve the smaller base directly.
Above it we sieve the shifted difference of the polynomial values, bounded by `shifted_gap`.

All coefficients, cutoffs and moduli are just inputs to checks. In particular, neither the
primality of the auxiliary moduli nor a formula for the denominators enters the proof.
-/

namespace MetaMathlibExt.Goormaghtigh

open Finset Sieve

private def moduli : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281, 283]

-- Starting with leading coefficient D, use the recurrence for the coefficients of
-- (1 - T)^(-1/d), stopping at degree h. The root check verifies the resulting list.
private def coeffs (d D h : ℕ) : List ℕ :=
  Nat.rec [D] (fun i p => (p.headD 0 * (1 + d * i) / (d * (i + 1))) :: p) h

-- At these two lengths the value for base two is already one of the conclusions.
private def firstBase (m : ℕ) : ℕ := if m = 5 ∨ m = 13 then 3 else 2

private def check (m n d D X : ℕ) : Bool :=
  let A := coeffs d D ((m - 1) / d)
  let B := coeffs d D ((n - 1) / d)
  let Y := D / X
  decide (2 ≤ d ∧ 0 < D ∧ 0 < X) && rootCheck m d D A && rootCheck n d D B &&
    clear (firstBase m) X (bases m n B) moduli && clear 0 (2 * Y + 1) (gaps m n Y A B) moduli

private def checkPair (m n : ℕ) : Bool :=
  let g := Nat.gcd (m - 1) (n - 1)
  if n < 3 ∨ g ≤ 1 then true else
    let d := (moduli.find? (fun p => g % p == 0)).getD 2
    let a := (m - 1) / d
    -- The exponent includes the powers of d in a! for our range of a.
    let D := d ^ (a + a / d + a / d ^ 2 + a / d ^ 3 + a / d ^ 4)
    check m n d D (if D ≤ 20000 then D + 1 else Nat.sqrt D)

private theorem check_sound {m n d D X x y : ℕ} (hc : check m n d D X)
    (hx : 2 ≤ x) (hxy : x < y) (hlo : firstBase m ≤ x)
    (heq : ∑ i ∈ range m, x ^ i = ∑ i ∈ range n, y ^ i) : False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hd, hD, hX⟩, hp⟩, hq⟩, hs⟩, hg⟩ := hc
  rcases lt_or_ge x X with h | h
  · exact clear_excludes hs hlo h fun _ hpos => bases_bit _ hpos heq
  obtain ⟨u, hu, he⟩ := shifted_gap hx hxy hX h hD hd hp hq heq
  exact clear_excludes hg (Nat.zero_le u) hu fun _ hpos => gaps_bit hpos heq he

private theorem length_lt {m n x y : ℕ} (hxy : x < y) (hn : 2 < n)
    (heq : ∑ i ∈ range m, x ^ i = ∑ i ∈ range n, y ^ i) : n < m := by
  by_contra! h
  have h₁ : ∑ i ∈ range m, x ^ i ≤ ∑ i ∈ range n, x ^ i :=
    sum_le_sum_of_subset (range_mono h)
  have h₂ : ∑ i ∈ range n, x ^ i < ∑ i ∈ range n, y ^ i :=
    sum_lt_sum (fun i _ => Nat.pow_le_pow_left hxy.le i)
      ⟨1, mem_range.mpr (by omega), by simpa using hxy⟩
  exact (h₁.trans_lt h₂).ne heq

private def checkBlock (m lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all (checkPair m)

private theorem join {m lo mid hi : ℕ} (ha : checkBlock m lo mid) (hb : checkBlock m mid hi) :
    checkBlock m lo hi := by
  simp only [checkBlock, List.all_eq_true, List.mem_range'_1] at *
  intro n hn
  rcases lt_or_ge n mid with h | h
  · exact ha n (by omega)
  · exact hb n (by omega)

-- Split the longest computations so the kernel can discard each block's intermediate masks.
section

-- Keep memory use bounded even when many worker threads are available.
set_option Elab.async false
set_option maxRecDepth 16000

private theorem row0 : checkBlock 0 0 0 := by decide +kernel
private theorem row1 : checkBlock 1 0 1 := by decide +kernel
private theorem row2 : checkBlock 2 0 2 := by decide +kernel
private theorem row3 : checkBlock 3 0 3 := by decide +kernel
private theorem row4 : checkBlock 4 0 4 := by decide +kernel
private theorem row5 : checkBlock 5 0 5 := by decide +kernel
private theorem row6 : checkBlock 6 0 6 := by decide +kernel
private theorem row7 : checkBlock 7 0 7 := by decide +kernel
private theorem row8 : checkBlock 8 0 8 := by decide +kernel
private theorem row9 : checkBlock 9 0 9 := by decide +kernel
private theorem row10 : checkBlock 10 0 10 := by decide +kernel
private theorem row11 : checkBlock 11 0 11 := by decide +kernel
private theorem row12 : checkBlock 12 0 12 := by decide +kernel
private theorem row13 : checkBlock 13 0 13 := by decide +kernel
private theorem row14 : checkBlock 14 0 14 := by decide +kernel
private theorem row15 : checkBlock 15 0 15 := by decide +kernel
private theorem row16 : checkBlock 16 0 16 := by decide +kernel
private theorem row17 : checkBlock 17 0 17 := by decide +kernel
private theorem row18 : checkBlock 18 0 18 := by decide +kernel
private theorem row19 : checkBlock 19 0 19 := by decide +kernel
private theorem row20 : checkBlock 20 0 20 := by decide +kernel
private theorem row21 : checkBlock 21 0 21 := by decide +kernel
private theorem row22 : checkBlock 22 0 22 := by decide +kernel
private theorem row23 : checkBlock 23 0 23 := by decide +kernel
private theorem row24 : checkBlock 24 0 24 := by decide +kernel
private theorem row25 : checkBlock 25 0 25 := by decide +kernel
private theorem row26 : checkBlock 26 0 26 := by decide +kernel
private theorem row27 : checkBlock 27 0 27 := by decide +kernel
private theorem row28 : checkBlock 28 0 28 := by decide +kernel
private theorem row29 : checkBlock 29 0 29 := by decide +kernel
private theorem row30 : checkBlock 30 0 30 := by decide +kernel
private theorem row31 : checkBlock 31 0 31 := by decide +kernel
private theorem row32 : checkBlock 32 0 32 := by decide +kernel
private theorem row33 : checkBlock 33 0 33 := by decide +kernel
private theorem row34 : checkBlock 34 0 34 := by decide +kernel
private theorem row35 : checkBlock 35 0 35 := by decide +kernel
private theorem row36 : checkBlock 36 0 36 := by decide +kernel
private theorem row37 : checkBlock 37 0 37 := by decide +kernel
private theorem row38 : checkBlock 38 0 38 := by decide +kernel
private theorem row39 : checkBlock 39 0 39 := by decide +kernel
private theorem row40 : checkBlock 40 0 40 := by decide +kernel
private theorem row41 : checkBlock 41 0 41 := by decide +kernel
private theorem row42 : checkBlock 42 0 42 := by decide +kernel

private theorem row43_0 : checkBlock 43 0 15 := by decide +kernel
private theorem row43_15 : checkBlock 43 15 30 := by decide +kernel
private theorem row43_30 : checkBlock 43 30 43 := by decide +kernel

private theorem row43 : checkBlock 43 0 43 :=
  join row43_0
    (join row43_15 row43_30)

private theorem row44 : checkBlock 44 0 44 := by decide +kernel

private theorem row45_0 : checkBlock 45 0 10 := by decide +kernel
private theorem row45_10 : checkBlock 45 10 20 := by decide +kernel
private theorem row45_20 : checkBlock 45 20 30 := by decide +kernel
private theorem row45_30 : checkBlock 45 30 40 := by decide +kernel
private theorem row45_40 : checkBlock 45 40 45 := by decide +kernel

private theorem row45 : checkBlock 45 0 45 :=
  join (join row45_0 row45_10)
    (join row45_20 (join row45_30 row45_40))

private theorem row46 : checkBlock 46 0 46 := by decide +kernel

private theorem row47_0 : checkBlock 47 0 7 := by decide +kernel
private theorem row47_7 : checkBlock 47 7 14 := by decide +kernel
private theorem row47_14 : checkBlock 47 14 21 := by decide +kernel
private theorem row47_21 : checkBlock 47 21 28 := by decide +kernel
private theorem row47_28 : checkBlock 47 28 35 := by decide +kernel
private theorem row47_35 : checkBlock 47 35 42 := by decide +kernel
private theorem row47_42 : checkBlock 47 42 47 := by decide +kernel

private theorem row47 : checkBlock 47 0 47 :=
  join (join row47_0 (join row47_7 row47_14))
    (join (join row47_21 row47_28) (join row47_35 row47_42))

private theorem row48 : checkBlock 48 0 48 := by decide +kernel

private theorem row49_0 : checkBlock 49 0 4 := by decide +kernel
private theorem row49_4 : checkBlock 49 4 8 := by decide +kernel
private theorem row49_8 : checkBlock 49 8 12 := by decide +kernel
private theorem row49_12 : checkBlock 49 12 16 := by decide +kernel
private theorem row49_16 : checkBlock 49 16 20 := by decide +kernel
private theorem row49_20 : checkBlock 49 20 24 := by decide +kernel
private theorem row49_24 : checkBlock 49 24 28 := by decide +kernel
private theorem row49_28 : checkBlock 49 28 32 := by decide +kernel
private theorem row49_32 : checkBlock 49 32 36 := by decide +kernel
private theorem row49_36 : checkBlock 49 36 40 := by decide +kernel
private theorem row49_40 : checkBlock 49 40 44 := by decide +kernel
private theorem row49_44 : checkBlock 49 44 48 := by decide +kernel
private theorem row49_48 : checkBlock 49 48 49 := by decide +kernel

private theorem row49 : checkBlock 49 0 49 :=
  join (join (join row49_0 (join row49_4 row49_8))
      (join row49_12 (join row49_16 row49_20)))
    (join (join row49_24 (join row49_28 row49_32))
      (join (join row49_36 row49_40) (join row49_44 row49_48)))

private theorem row50 : checkBlock 50 0 50 := by decide +kernel

end

private theorem rows (m : ℕ) (hm : m ≤ 50) : checkBlock m 0 m := by
  interval_cases m
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50

end Goormaghtigh

/-- **Goormaghtigh solutions with $\gcd(m - 1, n - 1) > 1$ and $m \le 50$.** Let $x, y, m, n$ be
natural numbers with $2 \le x < y$, $n > 2$, $m \le 50$ and $\gcd(m - 1, n - 1) > 1$, and suppose

$$N = \sum_{i=0}^{m-1} x^i = \sum_{i=0}^{n-1} y^i,$$

that is, $N = (x^m - 1)/(x - 1) = (y^n - 1)/(y - 1)$. Then $N = 31$ or $N = 8191$.

The paper prints the side conditions of its Equation (1) as $y > x \ge 2$ and $n > m > 2$. Since
$y > x$, equal repunits force $m > n$ (the paper's own solution
$31 = 1 + 2 + 4 + 8 + 16 = 1 + 5 + 25$ has $m = 5 > n = 3$), so the printed $n > m$ is read as
$m > n$; that inequality follows from the other hypotheses and is not assumed. The paper quotes
this result as part of Theorem 4 of Bennett, Garbuz and Marten (2020).

Source: Jon Grantham, *No New Goormaghtigh Primes up to 10^700*, INTEGERS 24 (2024),
Article A98, Theorem 1 (`integers-2024-A98-thm-1`). -/
public theorem goormaghtigh_eq_of_gcd_sub_one_gt_one_of_le_fifty
    (x y m n : ℕ) (hx : 2 ≤ x) (hxy : x < y) (hn : 2 < n)
    (hgcd : 1 < Nat.gcd (m - 1) (n - 1)) (hm : m ≤ 50)
    (heq : ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i) :
    ∑ i ∈ Finset.range m, x ^ i = 31 ∨ ∑ i ∈ Finset.range m, x ^ i = 8191 := by
  have hl := Goormaghtigh.length_lt hxy hn heq
  have hlo : Goormaghtigh.firstBase m ≤ x ∨ (x = 2 ∧ (m = 5 ∨ m = 13)) := by
    unfold Goormaghtigh.firstBase
    split <;> omega
  rcases hlo with hlo | ⟨rfl, rfl | rfl⟩
  · have hr := Goormaghtigh.rows m hm
    simp only [Goormaghtigh.checkBlock, List.all_eq_true, List.mem_range'_1] at hr
    have hc := hr n (by omega)
    rw [Goormaghtigh.checkPair, ite_eq_right (by omega)] at hc
    exact (Goormaghtigh.check_sound hc hx hxy hlo heq).elim
  · left
    rw [Nat.geomSum_eq hx]
    decide
  · right
    rw [Nat.geomSum_eq hx]
    decide

end MetaMathlibExt
