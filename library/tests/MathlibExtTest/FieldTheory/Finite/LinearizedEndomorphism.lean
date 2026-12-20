/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.LinearizedEndomorphism
import Mathlib.Tactic

open Module Polynomial FiniteField.Linearized

namespace MathlibExtTest.FieldTheory.Finite.LinearizedEndomorphism

private abbrev F := ZMod 2
private abbrev K := GaloisField 2 2

/-- **Identity and highest Frobenius on the four-element field.** Over $\mathbb F_2$,
$\mathbb F_4$ has sixteen linear endomorphisms. The identity and squaring are both
bijections. Their normalized polynomials are respectively $X$ and $X^2$, so only the
second attains the degree bound two.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282, and §13.4, Exercise 13.13,
p. 288. The book discusses trace coordinates; here the field of four elements gives an
endomorphism example with sixteen maps, where the identity and squaring are bijections of
different normalized degrees. -/
public theorem quadratic_field_endomorphisms :
    let F := ZMod 2
    let K := GaloisField 2 2
    let e := linearizedEquiv F K
    Nat.card (K →ₗ[F] K) = 16 ∧ form 2 (e.symm LinearMap.id) = X ∧
      ∃ a : Fin (finrank F K) → K, Function.Bijective (e a) ∧ form 2 a = X ^ 2 ∧
        ∀ x : K, e a x = x ^ 2 := by
  let e := linearizedEquiv F K
  have hm : finrank F K = 2 := GaloisField.finrank 2 (by decide)
  let i : Fin (finrank F K) := ⟨0, by omega⟩
  let j : Fin (finrank F K) := ⟨1, by omega⟩
  let a := Pi.single (M := fun _ : Fin (finrank F K) ↦ K) i 1
  let b := Pi.single (M := fun _ : Fin (finrank F K) ↦ K) j 1
  have ha : form 2 a = X := by simpa only [i, ZMod.card, pow_zero, pow_one] using
    (frobenius_coordinate F K i).1
  have hb : form 2 b = X ^ 2 := by simpa only [j, ZMod.card, pow_one] using
    (frobenius_coordinate F K j).1
  have he : e a = LinearMap.id := by
    ext x
    change linearizedEquiv F K a x = x
    rw [(representation F K).1, ZMod.card, ha, eval_X]
  change Nat.card (K →ₗ[F] K) = 16 ∧ form 2 (e.symm LinearMap.id) = X ∧ _
  refine ⟨?_, by rw [← he, e.symm_apply_apply, ha], b, (frobenius_coordinate F K j).2.2, hb, ?_⟩
  · simpa only [hm, ZMod.card, show (2 : ℕ) ^ (2 ^ 2) = 16 by decide] using
      (representation F K).2.2.2
  · intro x
    change linearizedEquiv F K b x = _
    rw [(representation F K).1, ZMod.card, hb, eval_pow, eval_X]

-- The sum X+X² is a normalized linearized polynomial over the same extension, but
-- not a bijection: 1 is a nonzero root. This is not a test just of the formal degree.
example : ∃ a : Fin (finrank F K) → K, form 2 a = X + X ^ 2 ∧
    ¬ Function.Bijective (fun x : K ↦ (form 2 a).eval x) := by
  let a : Fin (finrank F K) → K := fun _ ↦ 1
  have hm : finrank F K = 2 := GaloisField.finrank 2 (by decide)
  have h : form 2 a = X + X ^ 2 := by
    change (∑ j : Fin (finrank F K), C (1 : K) * X ^ (2 ^ j.val)) = _
    rw [hm, Fin.sum_univ_two]; simp
  refine ⟨a, h, fun hb ↦ one_ne_zero ((bijective_iff F K a).mp ?_ 1 ?_)⟩
  · simpa only [ZMod.card] using hb
  · rw [ZMod.card, h]; simp [CharTwo.add_self_eq_zero]

-- Composing squaring with itself over F₄ wraps X⁴ back to the identity polynomial X.
example : ((X ^ 2 : K[X]).comp (X ^ 2)) %ₘ (X ^ 4 - X) = X := by
  obtain ⟨_, hid, a, _, ha, hsq⟩ := quadratic_field_endomorphisms
  let e := linearizedEquiv F K
  have hc : (e a).comp (e a) = LinearMap.id := by
    ext x
    change e a (e a x) = x
    rw [hsq, hsq, ← pow_mul]
    let := Fintype.ofFinite K
    have hcard : Fintype.card K = 2 * 2 :=
      Fintype.card_eq_nat_card.trans (GaloisField.card 2 2 (by decide))
    rw [← hcard, FiniteField.pow_card]
  have h := form_comp F K a a
  change form (Fintype.card F) (e.symm ((e a).comp (e a))) = _ at h
  rw [ZMod.card, hc, hid, ha, GaloisField.card 2 2 (by decide)] at h
  exact h.symm

end MathlibExtTest.FieldTheory.Finite.LinearizedEndomorphism
