/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.WeightedDavenportZModProdSelf

/-! # The strict remainder condition for a weighted Davenport product

Write `d = ⌈n/(m−1)⌉−1`. When the remainder `r = n % d` is positive, it is at
most `m−1`. Meanwhile `d−r` is a positive multiple of `m`. Thus `2r < d`,
and the strict remainder condition in Theorem 6(ii) rules out every `k ≥ 2`.
-/

namespace MetaMathlibExt

/-- A positive remainder is smaller than its complement for this ceiling divisor. -/
private theorem remainder_lt_complement {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hdiv : m ∣ n)
    (d : ℕ) (hd' : d = n ⌈/⌉ (m - 1) - 1) (hd : 0 < d) (hr : 0 < n % d) :
    n % d + n % d < d := by
  have hp : 0 < m - 1 := by omega
  have hceil : n ⌈/⌉ d = m := hd' ▸ ceilDiv_ceilDiv_sub_one_sub_one_of_dvd m n hm hn hdiv
  have hsplit := Nat.mod_add_div n d
  have hmod := Nat.mod_lt n hd
  have hquot : n / d + 1 = m := by
    rw [← hceil]
    apply le_antisymm
    · apply Nat.succ_le_of_lt
      apply (gc_mul_ceilDiv hd).lt_iff_lt.mpr
      omega
    · apply (ceilDiv_le_iff_le_mul hd).mpr
      rw [Nat.mul_add, Nat.mul_one]
      omega
  have hpred : n / d = m - 1 := by omega
  rw [hpred] at hsplit
  have hdceil : n ⌈/⌉ (m - 1) = d + 1 := by omega
  have hup : n ≤ (m - 1) * (d + 1) := (ceilDiv_le_iff_le_mul hp).mp hdceil.le
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (m - 1) d] at hup
  have hrsmall : n % d ≤ m - 1 := by omega
  have he : m * d = d * (m - 1) + d := by
    rw [← Nat.mul_succ, show (m - 1).succ = m by omega, Nat.mul_comm]
  have ht : n / m < d := by
    have hnd : n < m * d := by omega
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by simpa [Nat.mul_comm] using hnd)
  have hsep := Nat.mul_le_mul_left m (show n / m + 1 ≤ d by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_div_cancel' hdiv] at hsep
  omega

/-- **Weight sets with prescribed weighted Davenport constant on
$\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/kn\mathbb{Z}$, non-divisible case.** Let $m$, $n$ and
$k$ be natural numbers with $m \mid n$, let
$\alpha = \lceil n/(m-1) \rceil - 1$, and let $A$ be a finite set of natural numbers with
$n/m \in A \subseteq \{1, \dots, \alpha\}$. Suppose that $\alpha$ does not divide $n$, let $r$ be
the remainder of $n$ modulo $\alpha$, and suppose that $(k - 1)\alpha < kr$. Then the $A$-weighted
Davenport constant of $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/kn\mathbb{Z}$ is
$D_A(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/kn\mathbb{Z}) = m + \lceil kn/\alpha \rceil - 1$. Here
$n/m$ is natural-number division, $r$ is the natural-number remainder (with $n \bmod 0 = n$),
$m - 1$, $k - 1$ and $\alpha$ are truncated at zero, and natural-number ceiling division by zero is
zero.

These hypotheses force $m \ge 2$, $n \ge 2$ and $k \ge 1$, which the source assumes: for $m = 0$
the weight $n/m = 0$ is not in $\{1, 2, \dots\}$, for $m = 1$ the interval $\{1, \dots, \alpha\}$ is
empty, $m \le n$ since $n/m \ge 1$, and for $k = 0$ the inequality $(k - 1)\alpha < kr$ reads
$0 < 0$. The hypothesis on $A$ also forces $\alpha \ge 1$, so $1 \le r < \alpha$ as in the source.
This is derived here.

Source: Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
Constants*, INTEGERS 26 (2026), Article A89, Theorem 6(ii) (`integers-2026-A89-thm-6`). -/
public theorem weightedDavenport_zmod_prod_of_not_dvd (m n k : ℕ)
    (hdvd : m ∣ n) (A : Finset ℕ) (hmem : n / m ∈ A)
    (hsub : A ⊆ Finset.Icc 1 (n ⌈/⌉ (m - 1) - 1)) (hr : 0 < n % (n ⌈/⌉ (m - 1) - 1))
    (hkr : (k - 1) * (n ⌈/⌉ (m - 1) - 1) < k * (n % (n ⌈/⌉ (m - 1) - 1))) :
    weightedDavenport A (ZMod n × ZMod (k * n)) =
      ((m + (k * n) ⌈/⌉ (n ⌈/⌉ (m - 1) - 1) - 1 : ℕ) : ℕ∞) := by
  let d := n ⌈/⌉ (m - 1) - 1
  have hw := Finset.mem_Icc.mp (hsub hmem)
  -- `n / m ≥ 1` rules out `m = 0`, and for `m = 1` the weight interval is empty.
  have hm : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · simp at hw
      · simp at hw
        omega
    · exact h
  have hn : 2 ≤ n := hm.trans (Nat.div_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hw.1)).2
  -- At `k = 0` both sides of the strict inequality are zero.
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hkr
    · exact h
  have hd : 0 < d := lt_of_lt_of_le (show 0 < n / m from hw.1) hw.2
  change 0 < n % d at hr
  change (k - 1) * d < k * (n % d) at hkr
  have hhalf := remainder_lt_complement hm hn hdvd d rfl hd hr
  have hkone : k = 1 := by
    by_contra h
    have hle : k * (n % d) ≤ (k - 1) * d := calc
      _ ≤ ((k - 1) + (k - 1)) * (n % d) :=
        Nat.mul_le_mul_right _ (show k ≤ (k - 1) + (k - 1) by omega)
      _ = (k - 1) * (n % d + n % d) := by rw [Nat.add_mul, Nat.mul_add]
      _ ≤ _ := Nat.mul_le_mul_left _ hhalf.le
    omega
  subst k
  rw [Nat.one_mul, ceilDiv_ceilDiv_sub_one_sub_one_of_dvd m n hm hn hdvd]
  simpa only [two_mul] using
    weightedDavenport_zmod_prod_self_of_dvd m n hdvd A hmem hsub

end MetaMathlibExt
