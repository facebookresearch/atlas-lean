/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# The second moment of translated character sums

At equal shifts the autocorrelation of a nontrivial character is $p-1$; at different shifts
it is $-1$. Summation over pairs of shifts gives the exact mean-square identity.

## References

* N. Elkies, Harvard Math 229 (Spring 2021), *Incomplete character sums I*, Lemma 1,
  (7), pp. 4–5, and the subset discussion on p. 10,
  <https://people.math.harvard.edu/~elkies/M229.20/short.pdf>.
-/

namespace DirichletCharacter

open Finset

private lemma correlation {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (a b : ZMod p) : ∑ x : ZMod p, χ (x+a) * star (χ (x+b)) =
    (if a = b then (p:ℂ) else 0) - 1 := by
  classical
  by_cases he : a = b
  · subst b
    simp_rw [MulChar.star_apply', ← MulChar.mul_apply, mul_inv_cancel]
    have hs := Equiv.sum_comp (Equiv.addRight a) (fun z ↦ (1 : DirichletCharacter ℂ p) z)
    simp only [Equiv.coe_addRight] at hs
    rw [hs, MulChar.sum_one_eq_card_units]
    simp [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime),
      Nat.cast_sub (Fact.out : p.Prime).one_le]
  · let d := a-b
    have hd : d ≠ 0 := sub_ne_zero.mpr he
    let e := (Equiv.mulLeft₀ d hd).trans (Equiv.addRight (-a))
    have hn : χ d ≠ 0 := (isUnit_iff_ne_zero.mp ((isUnit_iff_ne_zero.mpr hd).map χ))
    have hm : χ (-1) ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)).map χ)
    rw [← Equiv.sum_comp e, ite_eq_right he, zero_sub]
    calc
      _ = ∑ y : ZMod p, (χ d * χ⁻¹ (-d)) * (χ y * χ⁻¹ (1-y)) := by
        apply sum_congr rfl; intro y _
        have h₁ : e y + a = d*y := by simp [e]
        have h₂ : e y + b = (-d)*(1-y) := by simp [e,d]; ring
        rw [h₁,h₂,MulChar.star_apply', map_mul, map_mul]; ring
      _ = _ := by
        rw [← mul_sum, ← jacobiSum, jacobiSum_nontrivial_inv hχ, neg_eq_neg_one_mul d,
          map_mul, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']
        field_simp [hm]

/-- **Exact second moment of translated character sums.**
Let $p$ be prime, let $\chi$ be a nontrivial complex Dirichlet character modulo $p$ (zero
at zero), and let $A\subseteq\mathbb F_p$ have $N$ elements. Summing over all translates
$x\in\mathbb F_p$, the squared moduli of $\sum_{a\in A}\chi(x+a)$ sum to $N(p-N)$.

Source: N. Elkies, Harvard Math 229 (Spring 2021), *Incomplete character sums I*, Lemma 1,
(7), pp. 4–5, and the subset discussion on p. 10,
<https://people.math.harvard.edu/~elkies/M229.20/short.pdf>. -/
public theorem shifted_second_moment {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (A : Finset (ZMod p)) :
    ∑ x : ZMod p, ‖∑ a ∈ A, χ (x+a)‖^2 = (A.card : ℝ) * (p - A.card) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, sum_mul, mul_sum]
  rw [sum_comm]; apply Eq.trans (sum_congr rfl fun a ha ↦ sum_comm ..)
  simp_rw [← RCLike.star_def, correlation χ hχ, sum_sub_distrib]
  simp +contextual [Finset.sum_ite_eq, mul_sub]

end DirichletCharacter
