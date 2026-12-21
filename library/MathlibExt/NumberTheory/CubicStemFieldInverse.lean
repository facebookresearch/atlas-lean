/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# An explicit inverse in a cubic stem field

## References

* J. S. Milne, *Fields and Galois Theory*, version 5.10, Examples 1.27–1.28.
-/

namespace IntermediateField
open Polynomial
open scoped IntermediateField

private lemma cubic_irr : Irreducible (X^3-3*X-1 : ℚ[X]) := by
  let f : ℤ[X] := X^3-3*X-1
  have hm : f.Monic := by dsimp [f]; monicity!
  have h2 : Irreducible (f.map (Int.castRingHom (ZMod 2))) := by
    simp only [f,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,
      Polynomial.map_ofNat,Polynomial.map_one]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have h : (X^3-3*X-1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      rw [h]; decide
    · intro t; simp only [IsRoot.def,eval_sub,eval_pow,eval_mul,eval_X,eval_ofNat,eval_one]
      revert t; decide
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (Polynomial.Monic.irreducible_of_irreducible_map _ f hm h2)
  simpa [f] using h

/-- **Power coordinates and an inverse in a cubic stem field.**
Let $\alpha\in\mathbb C$ satisfy $\alpha^3-3\alpha-1=0$, and write $x$ for it in
$K=\mathbb Q(\alpha)$. A power basis of $K$ is $1,x,x^2$. The element
$\beta=x^4+2x^3+3$ is $3x^2+7x+5$ in this basis, and its field inverse is
$(7x^2-26x+28)/111$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (2022), Examples 1.27–1.28, pp. 17 and 19. -/
public theorem cubic_stem_field_explicit_inverse {α : ℂ} (hα : α ^ 3 - 3 * α - 1 = 0) :
    let K := ℚ⟮α⟯
    let x : K := AdjoinSimple.gen ℚ α
    let β := x ^ 4 + 2 * x ^ 3 + 3
    minpoly ℚ α = X ^ 3 - 3 * X - 1 ∧
      (∃ pb : PowerBasis ℚ K, pb.gen = x ∧ pb.dim = 3) ∧
      β = 3 * x ^ 2 + 7 * x + 5 ∧ β⁻¹ = (7 * x ^ 2 - 26 * x + 28) / 111 := by
  intro K x β
  have hm : (X^3-3*X-1 : ℚ[X]).Monic := by monicity!
  have mp := minpoly.eq_of_irreducible_of_monic cubic_irr
    (show aeval α _=0 by simpa [map_ofNat] using hα) hm
  have hint : IsIntegral ℚ α := ⟨_,hm,by simpa [map_ofNat] using hα⟩
  have hx : x^3-3*x-1=0 := Subtype.ext hα
  have hβ : β=3*x^2+7*x+5 := by dsimp [β]; linear_combination (x+2)*hx
  refine ⟨mp.symm,⟨adjoin.powerBasis hint,rfl,?_⟩,hβ,?_⟩
  · change (minpoly ℚ α).natDegree=3; rw [←mp]; compute_degree!
  · apply inv_eq_of_mul_eq_one_right
    rw [hβ]; linear_combination (norm := ring1) ((21*x-29)/111)*hx

end IntermediateField
