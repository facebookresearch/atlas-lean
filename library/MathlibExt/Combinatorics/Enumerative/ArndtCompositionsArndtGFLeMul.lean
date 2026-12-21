/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtRestrictedPairs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arndt compositions with bounded largest part

We count descending positive pairs with both parts at most the bound and clear the
singleton and pair denominators in `arndtGF_mul_one_sub_pairs`. The resulting identity
holds for every natural bound, including zero and one.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez,
*Arndt Compositions with Restricted Parts, Palindromes, and Colored Variants*,
Journal of Integer Sequences 28 (2025), Article 25.3.6, Corollary 5.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset in
private lemma card_bounded_pairs (ℓ n : ℕ) :
    ((((range n) ×ˢ (range n)).filter fun ij =>
      ij.2 < ij.1 ∧ (0 < ij.1 ∧ ij.1 ≤ ℓ) ∧
        (0 < ij.2 ∧ ij.2 ≤ ℓ) ∧ ij.1 + ij.2 = n).card) =
      (n + 1) / 2 - max 1 (n - ℓ) := by
  have h : ((((range n) ×ˢ (range n)).filter fun ij =>
      ij.2 < ij.1 ∧ (0 < ij.1 ∧ ij.1 ≤ ℓ) ∧
        (0 < ij.2 ∧ ij.2 ≤ ℓ) ∧ ij.1 + ij.2 = n).card) =
      (Icc (max 1 (n - ℓ)) ((n - 1) / 2)).card := by
    apply card_nbij' (fun p : ℕ × ℕ => p.2) (fun b => (n - b, b))
    · rintro ⟨a, b⟩ hp
      simp only [mem_coe, mem_filter, mem_product, mem_range] at hp
      simp only [mem_coe, mem_Icc]
      omega
    · intro b hb
      simp only [mem_coe, mem_Icc] at hb
      simp only [mem_coe, mem_filter, mem_product, mem_range]
      omega
    · rintro ⟨a, b⟩ hp
      simp only [mem_coe, mem_filter, mem_product, mem_range] at hp
      dsimp
      congr 1
      omega
    · intro b _
      rfl
  rw [h, Nat.card_Icc]
  omega

private lemma bounded_pair_step (ℓ n : ℕ) :
    (((n + 1) / 2 - max 1 (n - ℓ) : ℕ) : ℤ) -
        (if 2 ≤ n then (((n - 2 + 1) / 2 - max 1 (n - 2 - ℓ) : ℕ) : ℤ) else 0) =
      (if 3 ≤ n then 1 else 0) - (if ℓ + 2 ≤ n then 1 else 0) -
        (if ℓ + 3 ≤ n then 1 else 0) + (if 2 * ℓ + 2 ≤ n then 1 else 0) := by
  split_ifs <;> omega

/-- **Generating function of Arndt compositions with bounded largest part.** For a natural number
$\ell$, let $A(x, y; \ell)$ be the formal power series in $x$ over $\mathbb{Z}[y]$ whose
coefficient of $x^n y^k$ is the number of Arndt compositions of $n$ with $k$ parts, all at most
$\ell$, and let
$$D_\ell(x, y) = 1 - x^{2+2\ell} y^2 + x^{2+\ell} (1 + x) y^2 - x (1 + x + x^2 (y^2 - 1)).$$
Then
$$A(x, y; \ell) \, D_\ell(x, y) = (1 - x^2)\left(1 - x + x (1 - x^\ell) y\right).$$

The paper assumes $\ell \ge 2$; the identity also holds for $\ell = 0, 1$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Corollary 5 (`jis-2025-25.3.6-cor-5`). -/
public theorem arndtGF_le_mul (ℓ : ℕ) :
    arndtGF (fun i => i ≤ ℓ) *
        (1 - PowerSeries.X ^ (2 + 2 * ℓ) * PowerSeries.C (Polynomial.X ^ 2) +
          PowerSeries.X ^ (2 + ℓ) * (1 + PowerSeries.X) * PowerSeries.C (Polynomial.X ^ 2) -
          PowerSeries.X * (1 + PowerSeries.X +
            PowerSeries.X ^ 2 * (-1 + PowerSeries.C (Polynomial.X ^ 2)))) =
      (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X + PowerSeries.X * (1 - PowerSeries.X ^ ℓ) * PowerSeries.C Polynomial.X)
    := by
  let P := PowerSeries.mk fun n => if 0 < n ∧ n ≤ ℓ then (1 : Polynomial ℤ) else 0
  let Q := PowerSeries.mk fun n =>
    ((((Finset.range n) ×ˢ (Finset.range n)).filter fun ij =>
      ij.2 < ij.1 ∧ (0 < ij.1 ∧ ij.1 ≤ ℓ) ∧
        (0 < ij.2 ∧ ij.2 ≤ ℓ) ∧ ij.1 + ij.2 = n).card : Polynomial ℤ)
  have hGF : arndtGF (fun i => 0 < i ∧ i ≤ ℓ) = arndtGF (fun i => i ≤ ℓ) := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_arndtGF, arndtCompositionCount_pos_and]
  have hpair : arndtGF (fun i => i ≤ ℓ) * (1 - PowerSeries.C (Polynomial.X ^ 2) * Q) =
      1 + PowerSeries.C Polynomial.X * P := by
    rw [← hGF]
    exact arndtGF_mul_one_sub_pairs _ (by simp)
  have hP : P * (1 - PowerSeries.X) = PowerSeries.X * (1 - PowerSeries.X ^ ℓ) := by
    simp only [mul_sub, mul_one]
    rw [← pow_succ']
    conv_lhs => arg 2; arg 2; rw [← pow_one PowerSeries.X]
    apply PowerSeries.ext
    intro n
    simp only [map_sub, P, PowerSeries.coeff_mk, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
    split_ifs <;> norm_num <;> omega
  let T : PowerSeries (Polynomial ℤ) :=
    PowerSeries.X ^ 3 * PowerSeries.mk 1 - PowerSeries.X ^ (ℓ + 2) * PowerSeries.mk 1 -
      PowerSeries.X ^ (ℓ + 3) * PowerSeries.mk 1 +
        PowerSeries.X ^ (2 * ℓ + 2) * PowerSeries.mk 1
  have hQ : Q * (1 - PowerSeries.X ^ 2) = T := by
    apply PowerSeries.ext
    intro n
    simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow',
      Q, T, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      Pi.one_apply, card_bounded_pairs]
    exact_mod_cast bounded_pair_step ℓ n
  have hT : T * (1 - PowerSeries.X) =
      PowerSeries.X ^ 3 - PowerSeries.X ^ (ℓ + 2) - PowerSeries.X ^ (ℓ + 3) +
        PowerSeries.X ^ (2 * ℓ + 2) := by
    calc
      _ = (PowerSeries.X ^ 3 - PowerSeries.X ^ (ℓ + 2) - PowerSeries.X ^ (ℓ + 3) +
          PowerSeries.X ^ (2 * ℓ + 2)) *
            ((PowerSeries.mk 1 : PowerSeries (Polynomial ℤ)) * (1 - PowerSeries.X)) := by
        dsimp [T]
        ring
      _ = _ := by rw [PowerSeries.mk_one_mul_one_sub_eq_one, mul_one]
  have hQ' : Q * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) =
      PowerSeries.X ^ 3 - PowerSeries.X ^ (2 + ℓ) * (1 + PowerSeries.X) +
        PowerSeries.X ^ (2 + 2 * ℓ) := by
    rw [hQ, hT]
    have hpow : PowerSeries.X ^ (ℓ + 3) =
        (PowerSeries.X ^ (2 + ℓ) * PowerSeries.X : PowerSeries (Polynomial ℤ)) := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow, Nat.add_comm ℓ 2, Nat.add_comm (2 * ℓ) 2]
    ring
  calc
    _ = arndtGF (fun i => i ≤ ℓ) *
        ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) -
          PowerSeries.C (Polynomial.X ^ 2) *
            (PowerSeries.X ^ 3 - PowerSeries.X ^ (2 + ℓ) * (1 + PowerSeries.X) +
              PowerSeries.X ^ (2 + 2 * ℓ))) := by ring
    _ = (arndtGF (fun i => i ≤ ℓ) * (1 - PowerSeries.C (Polynomial.X ^ 2) * Q)) *
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) := by
      rw [← hQ']
      ring
    _ = _ := by
      rw [hpair, ← hP]
      ring

end

end MetaMathlibExt
