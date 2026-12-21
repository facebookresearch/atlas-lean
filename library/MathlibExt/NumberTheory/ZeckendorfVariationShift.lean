/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe

/-!
# Digit-sum variation on a lifted new-information cylinder

The lift adds one Fibonacci summand to the input prefix. After the shift, the original
prefix has leading summand `F_k`, which combines with the extra `F_{k+1}` to give `F_{k+2}`.
Thus the output digit sum is unchanged. Both computations stay inside their respective
towers, so they determine the variation even for points with an infinite tail.
-/

namespace MetaMathlibExt

open Nat (fib)
open zeckNIZ_cylinder_shift (prefixValue_congr)
open zeckNIZ_fib_variation_order_succ (diff_mid length_fib_add)
open zeckAdicVariation_count_le (variation_eq)

/-- **Lifting a cylinder of $\mathrm{NIZ}_k$ to order $k + 2$ lowers the variation by $1$.**
Let $\ell \ge 2$, let $r$ satisfy $F_\ell \le r < F_{\ell+1}$, where $F_1 = F_2 = 1, F_3 = 2,
\dots$ are the Fibonacci numbers, and let $k \ge \ell$. Write $\Delta^{(r)}$ for the variation
of the Zeckendorf sum of digits under adding $r$ on the Zeckendorf-adic integers $\mathbb{X}$,
and $\mathrm{NIZ}_k$ for the new-information zone of order $k$ for $r$. Let $y \in \mathbb{X}$
and $d \in \mathbb{Z}$. Let $C$ be the set of $x \in \mathbb{X}$ with $x_{k+1} = x_k = 0$ and
$x_i = y_i$ for $2 \le i \le k - 1$, and let $C'$ be the set of $x \in \mathbb{X}$ with
$x_{k+3} = x_{k+2} = 0$, $x_{k+1} = 1$, $x_k = 0$ and $x_i = y_i$ for $2 \le i \le k - 1$. If
$C \subseteq \mathrm{NIZ}_k$ and $\Delta^{(r)}(x) = d$ for every $x \in C$, then
$\Delta^{(r)}(x) = d - 1$ for every $x \in C'$.

In the paper's notation, $C = C_{00 n_{k-1} \cdots n_2}$ and $C' = C_{0010 n_{k-1} \cdots n_2}$
with $n_i = y_i$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 35 (`jis-2024-24.3.2-lem-35`). -/
public theorem zeckNIZ_variation_shift {r ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hr : Nat.fib ℓ ≤ r)
    (hr' : r < Nat.fib (ℓ + 1)) (hk : ℓ ≤ k) {y : ℕ → Bool} (hy : y ∈ zeckAdic)
    (h : zeckAdic ∩ {x | x (k + 1) = false ∧ x k = false ∧
      ∀ i, 2 ≤ i → i ≤ k - 1 → x i = y i} ⊆ zeckNIZ r k) {d : ℤ}
    (hd : ∀ x ∈ zeckAdic ∩ {x | x (k + 1) = false ∧ x k = false ∧
      ∀ i, 2 ≤ i → i ≤ k - 1 → x i = y i}, zeckAdicVariation r x = d) :
    ∀ x ∈ zeckAdic ∩ {x | x (k + 3) = false ∧ x (k + 2) = false ∧ x (k + 1) = true ∧
      x k = false ∧ ∀ i, 2 ≤ i → i ≤ k - 1 → x i = y i}, zeckAdicVariation r x = d - 1 := by
  rintro x ⟨hx, hx3, hx2, hx1, hx0, hxy⟩
  -- Truncate y just below k to obtain a point of the original cylinder.
  let z := fun i => if i < k then y i else false
  have hz : z ∈ zeckAdic := by
    refine ⟨by simp [z, hy.1], by simp [z, hy.2.1], fun i => ?_⟩
    rcases hy.2.2 i with hi | hi
    · left; simp [z, hi]
    · right; simp [z, hi]
  have hC : z ∈ zeckAdic ∩ {u | u (k + 1) = false ∧ u k = false ∧
      ∀ i, 2 ≤ i → i ≤ k - 1 → u i = y i} :=
    ⟨hz, by simp [z], by simp [z], fun i _ hi => ite_eq_left (by omega)⟩
  have hrpos : 1 ≤ r := (Nat.fib_pos.mpr (by omega : 0 < ℓ)).trans_le hr
  let v := zeckAdicPrefixValue k z
  obtain ⟨hv, hlo, hhi⟩ : v < fib k ∧ fib k ≤ v + r ∧ v + r < fib (k + 1) :=
    (mem_zeckNIZ_iff_interval hrpos (hℓ.trans hk) hz).mp (h hC)
  have hdv := hd z hC
  rw [variation_eq hz (show zeckAdicPrefixValue k z = v from rfl) hhi] at hdv
  -- The lifted prefix has one extra summand, and the shift stays in its tower.
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have he : zeckAdicPrefixValue j x = zeckAdicPrefixValue j z := by
    apply prefixValue_congr
    intro i hi hi'
    rcases hi'.eq_or_lt with rfl | hlt
    · exact hx0.trans hC.2.2.1.symm
    · exact (hxy i hi (by omega)).trans (hC.2.2.2 i hi (by omega)).symm
  have hxv : zeckAdicPrefixValue (j + 3) x = fib (j + 2) + v := by
    unfold v
    rw [zeckAdicPrefixValue_succ (j + 2), zeckAdicPrefixValue_succ (j + 1),
      zeckAdicPrefixValue_succ j, zeckAdicPrefixValue_succ j, he]
    rw [hx3, hx2, hx1, hC.2.1]
    simp [add_comm]
  have hbound : fib (j + 2) + v + r < fib (j + 4) := by
    have hrj : r < fib (j + 2) := hr'.trans_le (Nat.fib_mono (by omega))
    rw [Nat.fib_add_two (n := j + 2), Nat.fib_add_two (n := j + 1), add_assoc]
    exact Nat.add_lt_add_left (Nat.add_lt_add hv hrj) _
  rw [variation_eq hx hxv hbound, length_fib_add hv]
  -- The output has the same number of summands: F_{j+1} becomes F_{j+3}.
  have hu : v + r - fib (j + 1) < fib j := by
    rw [Nat.fib_add_two (n := j)] at hhi
    omega
  have hout := diff_mid hu
  rw [Nat.add_sub_cancel' hlo, add_comm (v + r), ← add_assoc] at hout
  omega

end MetaMathlibExt
