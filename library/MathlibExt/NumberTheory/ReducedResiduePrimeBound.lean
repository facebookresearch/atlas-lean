/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Radical.Basic
public import MathlibExt.NumberTheory.ReducedResidueLongestAP

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Radical.NatInt

/-! # Bounds on progressions in reduced residue windows

A progression with a difference invertible modulo a prime reaches zero modulo that prime
among its first `p` terms. In the other direction, stepping by the radical of `n` gives a
progression of length `n / radical n` (`div_radical_le_longestAPLength`).
-/

namespace MetaMathlibExt

/-- **Prime bound for progressions with a fixed difference.** Let $m$ be an integer, $n$ and $d$
natural numbers, and $p$ a prime that divides $n$ but not $d$ (which implies $d > 0$, and $n > 1$
whenever $n \ne 0$). Then $f_m(d, n) \le p - 1$, where $f_m(d, n)$ is the length of the longest
arithmetic progression with common difference $d$ contained in the set $R_m(n)$ of integers $a$
with $m + 1 \le a \le m + n$ and $\gcd(a, n) = 1$.

Source: Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6,
Lemma 1(i) (`integers-2026-A6-lem-1`).
The source assumes $n > 1$ and $d > 0$; the case $n = 0$ is derived here (and $p \nmid d$ already
forces $d > 0$). -/
public theorem longestAPLengthWithDiff_le_prime_sub_one (m : ℤ) {n d p : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) (hpd : ¬ p ∣ d) :
    longestAPLengthWithDiff m n d ≤ p - 1 := by
  apply csSup_le'
  rintro s ⟨b, h⟩
  let : Fact p.Prime := ⟨hp⟩
  -- Take the least residue of the same zero-producing index used for the squarefree bound.
  let x : ZMod p := -(b : ZMod p) / (d : ZMod p)
  have hx : x.val < p := x.val_lt
  have hpterm : (p : ℤ) ∣ b + (x.val : ℤ) * d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    have hd₀ : (d : ZMod p) ≠ 0 := fun hz => hpd ((ZMod.natCast_eq_zero_iff ..).mp hz)
    rw [ZMod.natCast_zmod_val, show x = -(b : ZMod p) / (d : ZMod p) from rfl,
      div_mul_cancel₀ _ hd₀, add_neg_cancel]
  have hs : s ≤ x.val := by
    by_contra! hi
    have hgcd := (Finset.mem_filter.mp (h x.val hi)).2
    have hcommon := Int.dvd_coe_gcd hpterm (Int.natCast_dvd_natCast.mpr hpn)
    rw [hgcd] at hcommon
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hcommon)
  omega

open UniqueFactorizationMonoid in
/-- **Lower bound by the radical.** For an integer $m$ and a natural number $n \ne 0$, the set
$R_m(n)$ of integers $a$ with $m + 1 \le a \le m + n$ and $\gcd(a, n) = 1$ contains an
arithmetic progression of length $n / \operatorname{rad}(n)$: start at the representative of
$1$ modulo $\operatorname{rad}(n)$ and step by $\operatorname{rad}(n)$. -/
public theorem div_radical_le_longestAPLength (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    n / radical n ≤ longestAPLength m n := by
  let r := radical n
  have hr : 0 < r := Nat.radical_pos n
  -- Start at the representative of 1 modulo r in the first block of r integers.
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ioc (show (0 : ℤ) < r by exact_mod_cast hr) 1 m
  change m < 1 + k * (r : ℤ) ∧ 1 + k * (r : ℤ) ≤ m + r at hk
  unfold longestAPLength
  refine le_csSup ⟨n, fun _ ⟨_, _, hd, ht⟩ => apLength_le hd ht⟩
    ⟨1 + k * (r : ℤ), r, hr, fun i hi => ?_⟩
  apply Finset.mem_filter.mpr
  constructor
  · have hspan : (i + 1) * r ≤ n := calc
      (i + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hi
      _ = n := Nat.div_mul_cancel radical_dvd_self
    have hspan' : ((i : ℤ) + 1) * r ≤ n := by exact_mod_cast hspan
    have hi₀ : 0 ≤ (i : ℤ) * r := by positivity
    apply Finset.mem_Icc.mpr
    constructor <;> linarith [hk.1, hk.2]
  · -- Coprimality with r suffices, since n divides a power of r.
    have hcop : IsCoprime (1 + k * (r : ℤ) + i * r) (r : ℤ) := by
      simp [isCoprime_one_left]
    apply Int.isCoprime_iff_gcd_eq_one.mp
    apply (hcop.pow_right (n := n)).of_isCoprime_of_dvd_right
    exact_mod_cast Nat.dvd_radical_pow_self hn

end MetaMathlibExt
