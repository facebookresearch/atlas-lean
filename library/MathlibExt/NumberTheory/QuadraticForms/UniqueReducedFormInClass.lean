/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient

/-!
# Each class of positive definite binary forms contains exactly one reduced form

A form `a x² + b x y + c y²` with integer coefficients, `a > 0` and `b² - 4ac < 0` is properly
equivalent to exactly one Gauss-reduced form. This bundles
`MetaMathlibExt.GaussClassNumberTotient.exists_reduced` (existence) and
`MetaMathlibExt.GaussClassNumberTotient.eq_of_equiv_of_reduced` (uniqueness), using the symmetry
and transitivity of `BinaryQuadraticForm.ProperlyEquivalent`.

## Source

L. E. Dickson, *Introduction to the Theory of Numbers*, University of Chicago Press, 1929, Ch. V,
§40, Theorem 51 (p. 68) and §42, Theorem 53 (p. 71). Oesterlé states the case of the forms whose
discriminant is that of an imaginary quadratic field: J. Oesterlé, *Nombres de classes des corps
quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §1.3
(pp. 311–312).
-/

@[expose] public section

namespace MetaMathlibExt

open BinaryQuadraticForm

/-- **Each class of positive definite binary forms contains exactly one reduced form.** Let
`f = (a, b, c)` stand for `a x² + b x y + c y²`, with integer coefficients, `a > 0` and
`b² - 4ac < 0`. Then there is exactly one form `g = (A, B, C)` properly equivalent to `f`
(equivalent under an integral change of coordinates of determinant `1`) that is Gauss reduced:
`|B| ≤ A ≤ C`, with `B ≥ 0` whenever `|B| = A` or `A = C`.

Source: L. E. Dickson, *Introduction to the Theory of Numbers*, University of Chicago Press, 1929,
Ch. V, §42, Theorem 53 (p. 71): "Equivalent, positive, reduced forms are identical. Each class
contains one and only one reduced form", with existence in §40, Theorem 51 (p. 68); his reduced
forms, condition (18) on p. 68, are the Gauss-reduced ones. Oesterlé states the case of the forms
whose discriminant is that of an imaginary quadratic field (J. Oesterlé, *Nombres de classes des
corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985),
309–323, §1.3, pp. 311–312). -/
theorem existsUnique_gaussReduced_properlyEquivalent (f : ℤ × ℤ × ℤ) (ha : 0 < f.1)
    (hD : discrim f.1 f.2.1 f.2.2 < 0) :
    ∃! g : ℤ × ℤ × ℤ, ProperlyEquivalent f g ∧ IsGaussReduced g.1 g.2.1 g.2.2 := by
  obtain ⟨g, hfg, hg⟩ := GaussClassNumberTotient.exists_reduced f ha hD
  exact ⟨g, ⟨hfg, hg⟩, fun g' ⟨hfg', hg'⟩ =>
    GaussClassNumberTotient.eq_of_equiv_of_reduced hg' hg (hfg'.symm.trans hfg)⟩

end MetaMathlibExt
