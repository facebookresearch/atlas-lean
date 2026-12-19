/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Sixteen as an eighth power modulo every prime

## References

* A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 5](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset5sol/),
  MIT OpenCourseWare, Spring 2012, problem 5, p. 2.
-/

namespace ZMod

/-- **Sixteen is an eighth power modulo every prime.** Every prime field has an element $x$
satisfying $x^8=16$. The same equation has no solution modulo $32$.

Source: A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 5](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset5sol/),
MIT OCW, Spring 2012, problem 5, p. 2. The contrast with modulus $32$ is derived here. -/
public theorem sixteen_eighth_power_prime_not_mod_thirtytwo :
    (∀ p : ℕ, p.Prime → ∃ x : ZMod p, x ^ 8 = 16) ∧ ¬∃ x : ZMod 32, x ^ 8 = 16 := by
  refine ⟨?_, by decide +kernel⟩
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact ⟨0, by decide +revert +kernel⟩
  have hp₂ : p ≠ 2 := by omega
  by_cases hpos : p % 8 = 1 ∨ p % 8 = 7
  · obtain ⟨x, hx⟩ := (exists_sq_eq_two_iff (p := p) hp₂).mpr hpos
    exact ⟨x, by linear_combination -(congrArg (fun t : ZMod p ↦ t ^ 4) hx)⟩
  by_cases hneg : p % 8 = 3
  · obtain ⟨x, hx⟩ := (exists_sq_eq_neg_two_iff (p := p) hp₂).mpr (Or.inr hneg)
    exact ⟨x, by linear_combination -(congrArg (fun t : ZMod p ↦ t ^ 4) hx)⟩
  -- In the remaining odd class, choose a square root i of −1. Then (1+i)⁴=−4.
  obtain ⟨i, hi⟩ := (exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have h₂ : (1 + i) ^ 2 = 2 * i := by linear_combination -hi
  have h₄ : (1 + i) ^ 4 = -4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, h₂]; linear_combination -4 * hi
  exact ⟨1 + i, by rw [show 8 = 4 * 2 by decide, pow_mul, h₄]; ring⟩

end ZMod
