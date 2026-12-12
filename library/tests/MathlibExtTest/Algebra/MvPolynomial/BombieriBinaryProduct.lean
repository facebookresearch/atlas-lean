/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.BombieriBinaryProduct
import Mathlib.Tactic.NormNum

namespace BombieriBinaryProductTest
open MvPolynomial Finset
private abbrev E := Fin 2 →₀ ℕ
private abbrev P := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev u : E := Finsupp.single 0 1
private noncomputable abbrev v : E := Finsupp.single 1 1

private lemma two_terms {i j : E} (ij : i ≠ j) (a b : ℂ) :
    binaryBombieriNormSq (monomial i a + monomial j b) =
      ‖a‖ ^ 2 / ((i 0 + i 1).choose (i 0) : ℝ) + ‖b‖ ^ 2 / ((j 0 + j 1).choose (j 0) : ℝ) := by
  classical
  let p : P := monomial i a + monomial j b
  have sub : p.support ⊆ {i, j} := by
    apply support_add.trans
    exact union_subset (support_monomial_subset.trans (by simp))
      (support_monomial_subset.trans (by simp))
  change binaryBombieriNormSq p = _
  rw [binaryBombieriNormSq, sum_subset sub (fun k _ hk ↦ by simp [notMem_support_iff.mp hk])]
  simp [p, ij, ij.symm, coeff_monomial]

-- The linear forms X+iY and X-iY both have squared norm 2; their product X²+Y²
-- has squared norm 2, so the factor 2 in bidegree (1,1) really is necessary.
example : let F : P := monomial u 1 + monomial v Complex.I
    let G : P := monomial u 1 + monomial v (-Complex.I)
    binaryBombieriNormSq F * binaryBombieriNormSq G = 4 ∧ binaryBombieriNormSq (F * G) = 2 := by
  have uv : u ≠ v := fun h ↦ by simpa [u, v] using congrArg (· 0) h
  have uv₂ : u + u ≠ v + v := fun h ↦ by simpa [u, v] using congrArg (· 0) h
  dsimp only
  constructor
  · rw [two_terms uv, two_terms uv]; norm_num [u, v]
  · have prod : (monomial u (1 : ℂ) + monomial v Complex.I) *
        (monomial u 1 + monomial v (-Complex.I)) = monomial (u + u) 1 + monomial (v + v) 1 := by
      simp only [add_mul, mul_add, monomial_mul_monomial, one_mul, mul_one, mul_neg,
        Complex.I_mul_I, map_neg, add_comm v u]; abel
    rw [prod, two_terms uv₂]; norm_num [u, v]

-- In contrast, repeated use of the same variable makes the product bound strict.
example : let F := (X 0 : P)
    binaryBombieriNormSq F * binaryBombieriNormSq F < 2 * binaryBombieriNormSq (F * F) := by
  dsimp only
  simp [X, binaryBombieriNormSq, monomial_mul_monomial, support_monomial]

-- Specialize the theorem to arbitrary quadratics, not just disjoint monomials.
example {F G : P} (hf : F.IsHomogeneous 2) (hg : G.IsHomogeneous 2) :
    binaryBombieriNormSq F * binaryBombieriNormSq G ≤ 6 * binaryBombieriNormSq (F * G) := by
  simpa only [show (2 + 2).choose 2 = 6 by decide, Nat.cast_ofNat] using
    bombieri_binary_product hf hg

end BombieriBinaryProductTest
