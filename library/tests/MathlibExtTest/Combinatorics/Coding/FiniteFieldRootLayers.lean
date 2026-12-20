/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.FiniteFieldRootLayers
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

open MathlibExt.Combinatorics.Coding Polynomial

namespace MathlibExtTest.Combinatorics.Coding.FiniteFieldRootLayers

private noncomputable abbrev quad : (ZMod 2)[X] := X ^ 2 + X + 1

private lemma quadratic : Irreducible quad ∧ quad.roots = 0 := by
  have hd : quad.natDegree = 2 := by
    simpa [quad] using
      natDegree_quadratic (b := (1 : ZMod 2)) (c := 1) (one_ne_zero : (1 : ZMod 2) ≠ 0)
  have hi : Irreducible quad := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    intro a
    simp only [IsRoot.def, quad, eval_add, eval_pow, eval_X, eval_one]
    fin_cases a <;> decide
  exact ⟨hi, (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mp hi⟩

/-- **Repeated zero with a rootless cofactor.** Over $\mathbb F_2$, the first layer of
$X^3(X^2+X+1)$ reports zero once, whereas full extraction reports it three times.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Algorithm D.7.1, p. 540
(specialization of the outer recursion). -/
public theorem repeated_zero_with_irreducible_cofactor :
    let h := (X ^ 2 + X + 1 : (ZMod 2)[X])
    let f := X ^ 3 * h
    Irreducible h ∧ rationalRootLayer f = X ∧
      peelRationalRoots 1 f = {0} ∧ peelRationalRoots f.natDegree f = Multiset.replicate 3 0 := by
  dsimp only
  let f := (X ^ 3 : (ZMod 2)[X]) * quad
  have hf : f ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) quadratic.1.ne_zero
  have hr : f.roots = Multiset.replicate 3 0 := by
    rw [show f = X ^ 3 * quad from rfl, roots_mul hf, quadratic.2, add_zero, roots_X_pow,
      Multiset.nsmul_singleton]
  have hg : rationalRootLayer f = X := by
    rw [(rationalRootLayer_spec hf).2.2.2, hr]
    simp
  refine ⟨quadratic.1, hg, ?_, (peelRationalRoots_eq_roots hf le_rfl).trans hr⟩
  have hx : (X : (ZMod 2)[X]) ≠ 1 := fun h ↦ by
    simpa using congrArg Polynomial.natDegree h
  rw [peelRationalRoots, hg, ite_eq_right hx, peelRationalRoots, add_zero]
  simp [Finset.filter_eq']

end MathlibExtTest.Combinatorics.Coding.FiniteFieldRootLayers
