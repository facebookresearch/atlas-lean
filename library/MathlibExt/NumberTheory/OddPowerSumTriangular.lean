/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Triangular divisibility of odd power sums

## References

* K. MacMillan and J. Sondow, [*Divisibility of power sums and the generalized Erdős–Moser equation*](https://arxiv.org/abs/1010.2275v4),
  §1, Proposition 1, pp. 1–2.
-/

namespace MetaMathlibExt

open Finset

private lemma reflected {n : ℕ} (ho : Odd n) (m : ℕ) :
    m ∣ 2 * ∑ j ∈ range (m+1), j^n := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_pow]
  have hr := sum_range_reflect (fun j : ℕ ↦ (j : ZMod m)^n) (m+1)
  have hneg : (∑ j ∈ range (m+1), (j : ZMod m)^n) = -∑ j ∈ range (m+1), (j : ZMod m)^n := by
    conv_lhs => rw [← hr]
    rw [← sum_neg_distrib]
    apply sum_congr rfl; intro j hj
    have hjm : j ≤ m := by simpa using mem_range.mp hj
    simp [Nat.cast_sub hjm,ho.neg_pow]
  linear_combination (norm := ring_nf) hneg

/-- **Odd power sums are multiples of the triangular number.** For any natural number $m$ and odd
$n$, $m(m+1)/2$ divides $\sum_{j=0}^m j^n$. MacMillan and Sondow assume $m > 0$; the case for all
$m \in \mathbb{N}$ is proved here.

Source: K. MacMillan and J. Sondow, [*Divisibility of power sums and the generalized Erdős–Moser equation*](https://arxiv.org/abs/1010.2275v4),
§1, Proposition 1, pp. 1–2. -/
public theorem triangular_dvd_odd_power_sum (m n : ℕ) (hn : Odd n) :
    m * (m+1) / 2 ∣ ∑ j ∈ range (m+1), j^n := by
  have hn₀ : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
  have h₁ := reflected hn m
  have h₂ := reflected hn (m+1)
  rw [sum_range_succ, mul_add] at h₂
  have hd : m+1 ∣ 2 * (m+1)^n := dvd_mul_of_dvd_right (dvd_pow_self _ hn₀) _
  have h₂' := (Nat.dvd_add_left hd).mp h₂
  have hcop : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  have H := hcop.mul_dvd_of_dvd_of_dvd h₁ h₂'
  have even : 2 ∣ m*(m+1) := by
    rcases Nat.even_or_odd m with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    (by rwa [Nat.mul_div_cancel' even])

end MetaMathlibExt
