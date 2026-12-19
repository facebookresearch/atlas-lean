/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberMaps
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingSourceDefect

/-!
# Affine coordinates of row transport between endpoint fibers

Let `s` and `t` split short complexes `S` and `T`, and `φ : S ⟶ T` be a
row morphism. The transported section differs from the target section
by a first-map image. Its unique first coordinate is the section defect
`(s.s ≫ φ.τ₂ - φ.τ₃ ≫ t.s) ≫ t.r`. Row transport acts on the coordinate
of a lift by its first component plus the endpoint times that defect.

The formulas use diagrammatic composition `⋆`. No section or retraction
compatibility is assumed for the affine formula.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T U : ShortComplex C} (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)

/-- The section defect simplifies to the target retraction of the transported source section.

\(b_{s,t}(\phi)=\sigma_S\star\phi_2\star r_T\).

Source: derived here. -/
theorem sourceDefect_eq_section_retraction (φ : S ⟶ T) :
    s.sourceDefect t φ = (s.s ≫ φ.τ₂) ≫ t.r := by
  rw [sourceDefect, Preadditive.sub_comp, Category.assoc φ.τ₃ t.s t.r,
    t.s_r, comp_zero, sub_zero]

/-- Row transport is affine in the first coordinate of each endpoint fiber.

\(e_{t,y\star\phi_3}(\phi_*(x))=e_{s,y}(x)\star\phi_1+y\star b_{s,t}(\phi)\).

Source: derived here. -/
theorem fiberEquiv_row {P : C} {y : P ⟶ S.X₃} (φ : S ⟶ T)
    (x : S.endpointFiber y) :
    t.fiberEquiv (y ≫ φ.τ₃) (endpointFiberRowMap φ x) =
      s.fiberEquiv y x ≫ φ.τ₁ + y ≫ s.sourceDefect t φ := by
  rw [fiberEquiv_apply, fiberEquiv_apply]
  change (x.val ≫ φ.τ₂) ≫ t.r = (x.val ≫ s.r) ≫ φ.τ₁ +
    y ≫ s.sourceDefect t φ
  have hx : x.val = (x.val ≫ s.r) ≫ S.f + y ≫ s.s := by
    have h := congrArg (fun q : S.X₂ ⟶ S.X₂ => x.val ≫ q) s.id
    simpa only [Preadditive.comp_add, ← Category.assoc, Category.comp_id,
      x.property] using h.symm
  calc
    (x.val ≫ φ.τ₂) ≫ t.r =
        (((x.val ≫ s.r) ≫ S.f + y ≫ s.s) ≫ φ.τ₂) ≫ t.r := by
      exact congrArg (fun q : P ⟶ S.X₂ => (q ≫ φ.τ₂) ≫ t.r) hx
    _ = (x.val ≫ s.r) ≫ φ.τ₁ + y ≫ s.sourceDefect t φ := by
      have hfirst : (((x.val ≫ s.r) ≫ S.f) ≫ φ.τ₂) ≫ t.r =
          (x.val ≫ s.r) ≫ φ.τ₁ := by
        have h := congrArg (fun q : S.X₁ ⟶ T.X₂ =>
          ((x.val ≫ s.r) ≫ q) ≫ t.r) φ.comm₁₂
        simpa only [Category.assoc, t.f_r, Category.comp_id] using h.symm
      have hlast : ((y ≫ s.s) ≫ φ.τ₂) ≫ t.r = y ≫ s.sourceDefect t φ := by
        rw [sourceDefect_eq_section_retraction]
        simp only [Category.assoc]
      rw [Preadditive.add_comp, Preadditive.add_comp, hfirst, hlast]

end CategoryTheory.ShortComplex.Splitting
