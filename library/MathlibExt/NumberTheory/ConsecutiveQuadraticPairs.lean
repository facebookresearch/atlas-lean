/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic.Linarith

/-!
# Frequencies of consecutive quadratic character signs

## References

* B. Mittou, [*Exact Frequencies of Consecutive Quadratic Residue and Nonresidue Patterns Modulo a Prime*](https://arxiv.org/pdf/2607.11068v1#page=3),
  §3, Theorem 4, equation (3), pp. 3–4.
-/

open Finset

private theorem shifted_product_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : ringChar F ≠ 2) : ∑ x : F, quadraticChar F x * quadraticChar F (x + 1) = -1 := by
  let χ := quadraticChar F
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one h)
  rw [(quadraticChar_isQuadratic F).inv, jacobiSum] at hj
  have H := Equiv.sum_comp (Equiv.neg F) (fun x ↦ χ x * χ (1 - x))
  change (∑ x : F, χ (-x) * χ (1 - -x)) = _ at H
  change (∑ x, χ x * χ (1 - x)) = -χ (-1) at hj
  rw [hj] at H
  have hneg (x : F) : χ (-x) = χ (-1) * χ x := by rw [← map_mul, neg_one_mul]
  have he (x : F) : χ (-x) * χ (1 - -x) = χ (-1) * (χ x * χ (x + 1)) := by
    rw [hneg x, sub_neg_eq_add, add_comm (1 : F), mul_assoc]
  simp only [he, ← mul_sum] at H
  change (∑ x, χ x * χ (x + 1)) = -1
  rcases quadraticChar_dichotomy (F := F) (a := -1) (by simp) with e | e <;>
    change χ (-1) = _ at e <;> rw [e] at H <;> linarith

namespace ZMod

/-- **Consecutive quadratic residue and nonresidue pairs.** Let $p$ be an odd prime and let
$\chi$ be its quadratic character, with $\chi(0)=0$. For signs $a,b\in\{1,-1\}$ let $N$ be
the number of classes $x$ with $\chi(x)=a$ and $\chi(x+1)=b$. Then
$4N=p-2-a\chi(-1)-b-ab$.

Source: B. Mittou, [*Exact Frequencies of Consecutive Quadratic Residue and Nonresidue Patterns Modulo a Prime*](https://arxiv.org/pdf/2607.11068v1#page=3),
Theorem 4, equation (3), pp. 3–4, with the two congruence cases expressed using $\chi(-1)$. -/
public theorem card_consecutive_quadratic_signs (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    let χ := quadraticChar (ZMod p)
    4 * ((univ.filter fun x : ZMod p ↦ χ x = a ∧ χ (x + 1) = b).card : ℤ) =
      p - 2 - a * χ (-1) - b - a * b := by
  intro χ
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ringChar_zmod_n]
  have hc : ∑ x : ZMod p, χ x * χ (x + 1) = -1 := shifted_product_sum hF
  have h₀ : ∑ x : ZMod p, χ x = 0 := quadraticChar_sum_zero hF
  have h₁ : ∑ x : ZMod p, χ (x + 1) = 0 := (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) χ).trans h₀
  let W (x : ZMod p) := (1 + a * χ x) * (1 + b * χ (x + 1))
  have hw : ∑ x, W x = p - a * b := by
    calc ∑ x, W x = ∑ x : ZMod p, (1 + a * χ x + b * χ (x + 1) +
          (a * b) * (χ x * χ (x + 1))) := sum_congr rfl fun i _ ↦ by dsimp [W]; ring
      _ = _ := by simp only [sum_add_distrib, ← mul_sum, h₀, h₁, hc, mul_zero, add_zero,
                    sum_const, card_univ, ZMod.card, nsmul_one]; ring
  have hweight (x : ZMod p) : W x =
      (if χ x = a ∧ χ (x + 1) = b then (4 : ℤ) else 0) +
      (if x = 0 then 1 + b else 0) + (if x = -1 then 1 + a * χ (-1) else 0) := by
    by_cases hx : x = 0
    · subst x; rcases ha with rfl | rfl <;> simp [W, χ]
    by_cases hx' : x = -1
    · subst x; rcases hb with rfl | rfl <;> simp [W, χ]
    have hnon : x + 1 ≠ 0 := fun h ↦ hx' (eq_neg_of_add_eq_zero_left h)
    have hχ : χ x = 1 ∨ χ x = -1 := quadraticChar_dichotomy hx
    have hχ' : χ (x + 1) = 1 ∨ χ (x + 1) = -1 := quadraticChar_dichotomy hnon
    rcases hχ with h | h <;> rcases hχ' with h' | h' <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [W, h, h', hx, hx']
  simp_rw [hweight, sum_add_distrib, Fintype.sum_ite_eq'] at hw
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at hw
  linarith

end ZMod
