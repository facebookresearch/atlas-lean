/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.EdgeCover
import Mathlib.Tactic.Ring

/-!
# Quantitative reserve preservation while covering a sparse set of roots
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Converting sparse root degrees to extension budgets.** Fix $k\ge2$ and positive
$a,t$. There are $d>0$ and a threshold $N$ such that on $n\ge N$ vertices one can choose
$B\ge k$, $q>0$ with $2B\le\lfloor n/t\rfloor$ and extension cost
$(2k)^2+k2^{k-1}(2kq+2Bk)<\lfloor n/a\rfloor$. For every $s\le k-1$ the bound
$2kn^{k-1-s}\lfloor n/d\rfloor\le2Bq^{k-1-s}$ holds. These budgets are independent of the
root family and of the reserve graph.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: reserve estimates; uniform parameter selection)][glockKuhnLoOsthus2023]. -/
public theorem sparse_extension_budgets (k a t : ℕ) (hk : 2 ≤ k) (ha : 0 < a) (ht : 0 < t) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∃ B q : ℕ, 0 < n ∧ k ≤ B ∧ 0 < q ∧ 2 * B ≤ n / t ∧
      (2 * k) * (2 * k) + k * 2 ^ (k - 1) * (2 * k * q + 2 * B * k) < n / a ∧
      ∀ s ≤ k - 1, (2 * k) * (n ^ (k - 1 - s) * (n / d)) ≤ 2 * B * q ^ (k - 1 - s) := by
  let r := k - 1
  let H := k * 2 ^ r
  let p := 3 * a * H * (2 * k) + 1
  let b := 2 * k * (2 * p) ^ r
  let K := max (4 * t) (3 * a * H * (2 * k))
  let d := K * b + 1
  let fixed := (2 * k) * (2 * k) + 1 + H * (2 * k * k)
  refine ⟨d, max p (max (4 * t * k) (3 * a * fixed)), Nat.succ_pos _, ?_⟩
  intro n hn
  let q := n / p
  let x := b * (n / d)
  let B := k + x
  have hp : 0 < p := Nat.succ_pos _
  have hpn := (le_max_left _ _).trans hn
  have hq : 0 < q := Nat.div_pos hpn hp
  have hn' : 0 < n := hp.trans_le hpn
  have hnq : n ≤ (2 * p) * q := by
    have hdiv := Nat.div_add_mod n p
    change p * q + n % p = n at hdiv
    have hr := Nat.mod_lt n hp
    have hwide := Nat.le_mul_of_pos_right p hq
    rw [Nat.mul_assoc]; omega
  have hK : K * x ≤ n := calc
    _ = (K * b) * (n / d) := (Nat.mul_assoc ..).symm
    _ ≤ d * (n / d) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ n := Nat.mul_div_le n d
  have ht₀ := (le_max_left (4 * t * k) _).trans ((le_max_right _ _).trans hn)
  have ht₁ := (Nat.mul_le_mul_right x (le_max_left (4 * t) (3 * a * H * (2 * k)))).trans hK
  have htB : 2 * B ≤ n / t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    dsimp only [B]
    have heq : (2 * (k + x)) * t = 2 * (t * k) + 2 * (t * x) := by ring
    rw [heq]
    rw [Nat.mul_assoc] at ht₀ ht₁
    omega
  refine ⟨B, q, hn', Nat.le_add_right k x, hq, htB, ?_, ?_⟩
  · change (2 * k) * (2 * k) + H * (2 * k * q + 2 * B * k) < n / a
    apply (Nat.le_div_iff_mul_le ha).mpr
    change (((2 * k) * (2 * k) + H * (2 * k * q + 2 * B * k)) + 1) * a ≤ n
    have h₀ : 3 * a * fixed ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have h₁ : (3 * a * H * (2 * k)) * q ≤ n :=
      (Nat.mul_le_mul_right q (Nat.le_succ _)).trans (Nat.mul_div_le n p)
    have h₂ := (Nat.mul_le_mul_right x (le_max_right (4 * t) (3 * a * H * (2 * k)))).trans hK
    have eq : 3 * (((2 * k)*(2 * k) + H * (2 * k * q + 2 * B * k) + 1) * a) =
        3 * a * fixed + (3 * a * H * (2 * k)) * q + (3 * a * H * (2 * k)) * x := by
      dsimp only [B, fixed]; ring
    omega
  · intro s _
    let j := r - s
    have hpow := Nat.pow_le_pow_left hnq j
    rw [mul_pow] at hpow
    have hcoef : (2 * p) ^ j ≤ (2 * p) ^ r := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    calc
      2 * k * (n ^ j * (n / d)) ≤ 2 * k * (((2 * p) ^ r * q ^ j) * (n / d)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (hpow.trans (Nat.mul_le_mul_right _ hcoef)))
      _ = x * q ^ j := by dsimp only [x, b]; ring
      _ ≤ 2 * B * q ^ j := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)

end MathlibExt.Combinatorics.UniversalCycles
