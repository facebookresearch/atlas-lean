/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.SubspaceRootPolynomial
import Mathlib.Tactic

open MathlibExt.Combinatorics.Coding Module Polynomial Finset

namespace MathlibExtTest.Combinatorics.Coding.SubspaceRootPolynomial

private abbrev E := GaloisField 2 2

private lemma check_candidate {K : Type*} [Field K] [Fintype K] [Algebra K E]
    (V : Submodule K E) (m : ℕ) (hm : 1 < m) (hd : Fintype.card K ^ finrank K V = m)
    (hV : ∀ a : V, (a : E) ^ m = a) : subspaceRootPolynomial V = X ^ m - X := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨hmon, hdegree, _⟩ := subspaceRootPolynomial_linearized V
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le hmon
  · rw [sub_eq_add_neg]; apply monic_X_pow_add; rw [degree_neg, degree_X]; exact_mod_cast hm
  · unfold subspaceRootPolynomial
    apply prod_dvd_of_coprime (fun i _ j _ h ↦ pairwise_coprime_X_sub_C Subtype.val_injective h)
    exact fun a _ ↦ dvd_iff_isRoot.mpr (by simp [IsRoot.def, hV a])
  · rw [natDegree_X_pow_sub_X hm, hdegree, hd]

/-- **The full space and the prime-field line over four elements.** In $E=\mathbb F_4$
viewed over $\mathbb F_2$, the whole space gives $X^4-X$, with zero quadratic and cubic
coefficients. The embedded prime field, a proper line, gives $X^2-X$ instead.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(2)–(6), p. 266 asks for general
subspace-polynomial identities. The examples $X^4-X$ and $X^2-X$ for the full field of four
elements and its prime-field line are computed here. -/
public theorem binary_quadratic_example :
    let F := GaloisField 2 2
    let Z := subspaceRootPolynomial (⊤ : Submodule (ZMod 2) F)
    Z = X ^ 4 - X ∧ Z.coeff 2 = 0 ∧ Z.coeff 3 = 0 ∧
      subspaceRootPolynomial (Algebra.linearMap (ZMod 2) F).range = X ^ 2 - X := by
  let := Fintype.ofFinite E
  have hE : Fintype.card E = 4 := Fintype.card_eq_nat_card.trans (GaloisField.card 2 2 (by decide))
  have htop := check_candidate (⊤ : Submodule (ZMod 2) E) 4 (by decide)
    (by rw [finrank_top, GaloisField.finrank 2 (by decide), ZMod.card]; decide)
    (fun a ↦ hE ▸ FiniteField.pow_card (a : E))
  refine ⟨htop, ?_, ?_, ?_⟩
  · rw [htop]; simp [coeff_X_pow, coeff_X]
  · rw [htop]; simp [coeff_X_pow, coeff_X]
  · apply check_candidate _ 2 (by decide)
    · rw [LinearMap.finrank_range_of_inj (algebraMap (ZMod 2) E).injective, finrank_self,
        ZMod.card, pow_one]
    · rintro ⟨_, a, rfl⟩
      change (algebraMap (ZMod 2) E a) ^ 2 = algebraMap (ZMod 2) E a
      rw [← map_pow, ZMod.pow_card]

-- Taking the four-element field itself as the base uses 4-powers, not all 2-powers.
example {n : ℕ} (hn : n ∈ (subspaceRootPolynomial (⊤ : Submodule E E)).support) :
    n = 1 ∨ n = 4 := by
  let := Fintype.ofFinite E
  obtain ⟨i, hi, rfl⟩ := subspaceRootPolynomial_support _ hn
  rw [finrank_top, finrank_self] at hi
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]
  interval_cases i <;> decide

end MathlibExtTest.Combinatorics.Coding.SubspaceRootPolynomial
