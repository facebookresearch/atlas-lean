/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainGradedPairingHomologyLaws
public import MathlibExt.Algebra.Homology.HomologyDegreeTransport

/-!
# One cycle input in the cochain pairing differential

The Leibniz identity for a graded cochain pairing has two differential terms. When the left
input is a cycle of degree `p`, only the right differential remains, with sign `(-1)^p`. When
the right input is a cycle, only the left differential remains, with coefficient one.

The formulas use natural cochain degrees and the explicit object equality maps to total degree
`p + q + 1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory MonoidalCategory

namespace HomologicalComplex.CochainGradedPairing

universe u

variable (R : Type u) [CommRing R]

/-- Cycle in the left input leaves the signed right differential.

For a left cycle `x` in degree `p` and a right element `y` in degree `q`, the differential of
their pairing is `(-1)^p` times the pairing of `x` with `d y`, transported to degree `p + q +
1`. -/
theorem pair_d_right_of_cycle
    {K₁ K₂ K₃ : CochainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainGradedPairing K₁ K₂ K₃) (p q : ℕ)
    (x : K₁.cycles p) (y : K₂.X q) :
    (K₃.d (p + q) (p + q + 1)).hom
        ((P.pair p q).hom ((K₁.iCycles p).hom x ⊗ₜ[R] y)) =
      ((-1 : ℤ) ^ p) •
        (K₃.XIsoOfEq (show p + (q + 1) = p + q + 1 by omega)).hom.hom
          ((P.pair p (q + 1)).hom
            ((K₁.iCycles p).hom x ⊗ₜ[R] (K₂.d q (q + 1)).hom y)) := by
  have h := ConcreteCategory.congr_hom (P.leibniz p q)
    ((K₁.iCycles p).hom x ⊗ₜ[R] y)
  have hx : (K₁.d p (p + 1)).hom ((K₁.iCycles p).hom x) = 0 := by
    exact ConcreteCategory.congr_hom (K₁.iCycles_d p (p + 1)) x
  simpa [hx] using h

/-- Cycle in the right input leaves the left differential.

For a left element `x` and a right cycle `y`, the differential of their pairing is the pairing
of `d x` with `y`, transported to degree `p + q + 1`. -/
theorem pair_d_left_of_cycle
    {K₁ K₂ K₃ : CochainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainGradedPairing K₁ K₂ K₃) (p q : ℕ)
    (x : K₁.X p) (y : K₂.cycles q) :
    (K₃.d (p + q) (p + q + 1)).hom
        ((P.pair p q).hom (x ⊗ₜ[R] (K₂.iCycles q).hom y)) =
      (K₃.XIsoOfEq (show (p + 1) + q = p + q + 1 by omega)).hom.hom
        ((P.pair (p + 1) q).hom
          ((K₁.d p (p + 1)).hom x ⊗ₜ[R] (K₂.iCycles q).hom y)) := by
  have h := ConcreteCategory.congr_hom (P.leibniz p q)
    (x ⊗ₜ[R] (K₂.iCycles q).hom y)
  have hy : (K₂.d q (q + 1)).hom ((K₂.iCycles q).hom y) = 0 := by
    exact ConcreteCategory.congr_hom (K₂.iCycles_d q (q + 1)) y
  simpa [hy] using h

end HomologicalComplex.CochainGradedPairing
