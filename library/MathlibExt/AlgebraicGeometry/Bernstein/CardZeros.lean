/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.LocalCount

/-!
# Bernstein's theorem in the plane

For nonempty finite supports `A, B ⊆ ℤ²`, the system of two sparse Laurent polynomials with
supports `A` and `B` and generic coefficients has finitely many common zeros in the torus
`(ℂ^*)²`, and their number is the mixed area of the Newton polygons of `A` and `B`.

Source: B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference
Series in Mathematics 97, AMS, 2002, Section 3.1, Theorem 3.2 (Bernstein's Theorem) and the
remark after it extending it to Laurent polynomials; D. N. Bernstein, *The number of roots of a
system of equations*, Funct. Anal. Appl. 9 (1975).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open scoped Pointwise
open MeasureTheory

private theorem mixedArea_eq_sums (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty) :
    mixedArea A B hA hB = (Rsum (A + B) (hA.add hB) - Rsum A hA - Rsum B hB) -
      (Lsum (A + B) (hA.add hB) - Lsum A hA - Lsum B hB) := by
  rw [mixedArea, newtonPolygon_add, volume_newtonPolygon _ (hA.add hB), volume_newtonPolygon _ hA,
    volume_newtonPolygon _ hB]
  ring

private theorem statement_main (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAe : UniqueEnds A hA) (hBe : UniqueEnds B hB) (hnd : ¬ Degenerate A B) :
    Statement A B hA hB := by
  refine (((generic_card_eq_width A B hA hB hAe hBe hnd).and (generic_res_low A B hA hB)).and
    (generic_res_high A B hA hB)).mono ?_
  rintro a b ⟨⟨⟨hfin, hcard⟩, -, hlow⟩, hhigh⟩
  refine ⟨hfin, ?_⟩
  rw [mixedArea_eq_sums]
  have h : ((zeroSet A B a b).ncard : ℝ) =
      ((highExp (res A B hA hB a b) - lowExp (res A B hA hB a b) : ℤ) : ℝ) := by
    exact_mod_cast hcard
  rw [h]
  push_cast
  linarith

end MathlibExt.AlgebraicGeometry.Bernstein

namespace MathlibExt.AlgebraicGeometry.BernsteinWanted

open MathlibExt.AlgebraicGeometry.Bernstein

/-- **Bernstein's theorem in the plane** (Sturmfels, *Solving Systems of Polynomial Equations*,
CBMS 97, Theorem 3.2, for Laurent polynomials as remarked there). Fix nonempty finite supports
`A, B ⊆ ℤ²`. For generic coefficients — all coefficient vectors `(a, b)` off the zero set of
some nonzero polynomial `D` in the coefficients — the system `g = h = 0` with
`g = ∑_{u ∈ A} a_u x^u` and `h = ∑_{u ∈ B} b_u x^u` has finitely many solutions in `(ℂ^*)²`, and
their number is the mixed area `M(New(g), New(h)) = mixedArea A B hA hB` of the two Newton
polygons. -/
theorem card_zeros_eq_mixedArea (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    ∃ D : MvPolynomial (A ⊕ B) ℂ, D ≠ 0 ∧ ∀ (a : A → ℂ) (b : B → ℂ),
      MvPolynomial.eval (Sum.elim a b) D ≠ 0 →
        {z : ℂˣ × ℂˣ | sparseEval A a z = 0 ∧ sparseEval B b z = 0}.Finite ∧
        ({z : ℂˣ × ℂˣ | sparseEval A a z = 0 ∧ sparseEval B b z = 0}.ncard : ℝ) =
          mixedArea A B hA hB := by
  change Statement A B hA hB
  by_cases hd : Degenerate A B
  · exact statement_of_degenerate A B hA hB hd
  · obtain ⟨k, hkA, hkB⟩ := exists_shear_uniqueEnds A B hA hB
    exact statement_of_shear k A B hA hB
      (statement_main _ _ _ _ hkA hkB (by rwa [degenerate_shear]))

end MathlibExt.AlgebraicGeometry.BernsteinWanted
