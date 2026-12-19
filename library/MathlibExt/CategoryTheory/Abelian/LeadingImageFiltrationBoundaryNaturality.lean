/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageFiltrationBoundaryIso

/-!
# Naturality of the actual leading-boundary cokernel and associated grade

Compatible exact-sequence, incoming-boundary and full-object squares give
native maps on the leading-boundary cokernels and image-filtration grades.
The constructed boundary-cokernel isomorphisms commute with these maps.
The forward and inverse equations are proved using the original epic
quotient projections and the original leading-image comparison.

The abelian-image maps are those of the native image functor. They retain
their original image projections, so the abelian-image comparison is
natural as well. No invertibility, monicity or strictness of the
coefficient transformation is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T : ShortComplex C} (φ : S ⟶ T)
  {W W' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂)
  (u : W ⟶ W') (hb : b ≫ φ.τ₂ = u ≫ b')

include hb in
private lemma leadingBoundaryTransport_square :
    (b ≫ factorThruImage S.g) ≫ leadingImageTransport φ =
      u ≫ (b' ≫ factorThruImage T.g) := by
  rw [Category.assoc, leadingImageTransport_factor, ← Category.assoc, hb,
    Category.assoc]

/-- **Actual boundary and leading-image squares map their cokernels.**
For abelian \(C\), \(\phi:S\to T\), boundaries \(b:W\to S.X_2\),
\(b':W'\to T.X_2\), and \(b'\,u=\phi_2 b\), the native image map and
the original \(u\) give a native cokernel map
\(\operatorname{coker}(e_{S.g}\circ b)\to\operatorname{coker}(b'e_{T.g})\).

Source: derived here. -/
def leadingBoundaryCokernelTransport :
    cokernel (b ≫ factorThruImage S.g) ⟶ cokernel (b' ≫ factorThruImage T.g) :=
  cokernel.map _ _ u (leadingImageTransport φ)
    (leadingBoundaryTransport_square φ b b' u hb)

/-- **Boundary-cokernel transport retains its native image quotient square.**
For the same \(C,S,T,\phi,b,b',u,h_b\), the cokernel projections
commute with the original leading-image transport.

Source: derived here. -/
@[reassoc]
theorem leadingBoundaryCokernelTransport_projection :
    cokernel.π (b ≫ factorThruImage S.g) ≫
        leadingBoundaryCokernelTransport φ b b' u hb =
      leadingImageTransport φ ≫ cokernel.π (b' ≫ factorThruImage T.g) := by
  dsimp only [leadingBoundaryCokernelTransport]
  exact cokernel.π_map _ _ _ _ _

variable (hS : S.Exact) (hT : T.Exact)
  {H H' : C} (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H')
  (w : H ⟶ H') (hj : φ.τ₂ ≫ j' = j ≫ w)
  (hBJ : b ≫ j = 0) (hB'J' : b' ≫ j' = 0)
  (hB : (ShortComplex.mk b j hBJ).Exact)
  (hB' : (ShortComplex.mk b' j' hB'J').Exact)

/-- **The actual boundary-cokernel isomorphism is natural in the original squares.**
For abelian \(C\), exact \(S,T\), exact full-boundary pairs \((b,j)\),
\((b',j')\), and the preceding compatible \(\phi,u,w\), let
\(\theta_S,\theta_T\) be the constructed associated-grade isomorphisms.
Then
\[
G(\phi,w)\circ\theta_S=\theta_T\circ\operatorname{coker}(u,\operatorname{im}\phi).
\]
All maps are constructed from the actual sequence and image quotient data.

Source: derived here. -/
theorem leadingBoundaryFiltrationGradeIso_hom_naturality :
    (leadingBoundaryFiltrationGradeIso S hS b j hBJ hB).hom ≫
        imageFiltrationGradeTransport φ j j' w hj =
      leadingBoundaryCokernelTransport φ b b' u hb ≫
        (leadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom := by
  apply (cancel_epi (cokernel.π (b ≫ factorThruImage S.g))).1
  calc
    cokernel.π (b ≫ factorThruImage S.g) ≫
        ((leadingBoundaryFiltrationGradeIso S hS b j hBJ hB).hom ≫
          imageFiltrationGradeTransport φ j j' w hj) =
        leadingImageToFiltrationGrade S hS j ≫
          imageFiltrationGradeTransport φ j j' w hj := by
      rw [← Category.assoc, leadingBoundaryFiltrationGradeIso_projection]
    _ = leadingImageTransport φ ≫ leadingImageToFiltrationGrade T hT j' :=
      leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT
    _ = cokernel.π (b ≫ factorThruImage S.g) ≫
        (leadingBoundaryCokernelTransport φ b b' u hb ≫
          (leadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom) := by
      rw [← Category.assoc, leadingBoundaryCokernelTransport_projection, Category.assoc,
        leadingBoundaryFiltrationGradeIso_projection]

/-- **The inverse associated-grade isomorphism is natural in the same actual squares.**
For the same \(C,S,T,\phi,b,b',u,j,j',w\) and exactness data,
\[
\theta_T^{-1}\circ G(\phi,w)
 =\operatorname{coker}(u,\operatorname{im}\phi)\circ\theta_S^{-1}.
\]
This follows from the proved forward square and the two native inverse equations.

Source: derived here. -/
theorem leadingBoundaryFiltrationGradeIso_inv_naturality :
    imageFiltrationGradeTransport φ j j' w hj ≫
        (leadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').inv =
      (leadingBoundaryFiltrationGradeIso S hS b j hBJ hB).inv ≫
        leadingBoundaryCokernelTransport φ b b' u hb := by
  apply (cancel_mono (leadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    imageFiltrationGradeTransport φ j j' w hj =
        (leadingBoundaryFiltrationGradeIso S hS b j hBJ hB).inv ≫
          ((leadingBoundaryFiltrationGradeIso S hS b j hBJ hB).hom ≫
            imageFiltrationGradeTransport φ j j' w hj) := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = (leadingBoundaryFiltrationGradeIso S hS b j hBJ hB).inv ≫
        (leadingBoundaryCokernelTransport φ b b' u hb ≫
          (leadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom) := by
      rw [leadingBoundaryFiltrationGradeIso_hom_naturality
        φ b b' u hb hS hT j j' w hj hBJ hB'J' hB hB']
    _ = ((leadingBoundaryFiltrationGradeIso S hS b j hBJ hB).inv ≫
        leadingBoundaryCokernelTransport φ b b' u hb) ≫
          (leadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom :=
      (Category.assoc _ _ _).symm

section AbelianImage

/-- **The native abelian image functor transports the actual leading square.**
For abelian \(C\) and \(\phi:S\to T\), applying the native abelian image
functor to its outgoing-arrow square gives
\(\operatorname{im}_{\mathrm{Ab}}(S.g)\to\operatorname{im}_{\mathrm{Ab}}(T.g)\).

Source: derived here. -/
def leadingAbelianImageTransport : Abelian.image S.g ⟶ Abelian.image T.g :=
  Abelian.im.map (Arrow.homMk φ.τ₂ φ.τ₃ φ.comm₂₃)

private lemma leadingAbelianImageTransport_ι :
    leadingAbelianImageTransport φ ≫ Abelian.image.ι T.g =
      Abelian.image.ι S.g ≫ φ.τ₃ := by
  dsimp only [leadingAbelianImageTransport]
  change kernel.lift _ (Abelian.image.ι S.g ≫ φ.τ₃) _ ≫
      kernel.ι (cokernel.π T.g) = _
  exact kernel.lift_ι _ _ _

/-- **Native abelian image transport retains the actual middle component.**
For the same \(C,S,T,\phi\), its original abelian image projections satisfy
\(\operatorname{im}_{\mathrm{Ab}}(\phi)e_{S.g}^{\mathrm{Ab}}
 =e_{T.g}^{\mathrm{Ab}}\phi_2\).

Source: derived here. -/
@[reassoc]
theorem leadingAbelianImageTransport_factor :
    Abelian.factorThruImage S.g ≫ leadingAbelianImageTransport φ =
      φ.τ₂ ≫ Abelian.factorThruImage T.g := by
  apply (cancel_mono (Abelian.image.ι T.g)).1
  calc
    (Abelian.factorThruImage S.g ≫ leadingAbelianImageTransport φ) ≫
        Abelian.image.ι T.g =
        Abelian.factorThruImage S.g ≫
          (leadingAbelianImageTransport φ ≫ Abelian.image.ι T.g) :=
      Category.assoc _ _ _
    _ = Abelian.factorThruImage S.g ≫ (Abelian.image.ι S.g ≫ φ.τ₃) := by
      rw [leadingAbelianImageTransport_ι]
    _ = (Abelian.factorThruImage S.g ≫ Abelian.image.ι S.g) ≫ φ.τ₃ :=
      (Category.assoc _ _ _).symm
    _ = S.g ≫ φ.τ₃ := by rw [Abelian.image.fac]
    _ = φ.τ₂ ≫ T.g := φ.comm₂₃.symm
    _ = φ.τ₂ ≫ (Abelian.factorThruImage T.g ≫ Abelian.image.ι T.g) := by
      rw [Abelian.image.fac]
    _ = (φ.τ₂ ≫ Abelian.factorThruImage T.g) ≫ Abelian.image.ι T.g :=
      (Category.assoc _ _ _).symm

/-- **The original abelian leading-image comparison is natural in the actual squares.**
For abelian \(C\), exact \(S,T\), and compatible \(\phi,j,j',w\),
\[
G(\phi,w)\lambda_S^{\mathrm{Ab}}
 =\lambda_T^{\mathrm{Ab}}\operatorname{im}_{\mathrm{Ab}}(\phi).
\]
This is checked on the original abelian image projection, so the map is
the actual image functor map used by leading-image cones.

Source: derived here. -/
theorem leadingAbelianImageToFiltrationGrade_naturality :
    leadingAbelianImageToFiltrationGrade S hS j ≫
        imageFiltrationGradeTransport φ j j' w hj =
      leadingAbelianImageTransport φ ≫ leadingAbelianImageToFiltrationGrade T hT j' := by
  apply (cancel_epi (Abelian.factorThruImage S.g)).1
  calc
    Abelian.factorThruImage S.g ≫
        (leadingAbelianImageToFiltrationGrade S hS j ≫
          imageFiltrationGradeTransport φ j j' w hj) =
        imageFiltrationGradeProjection S.f j ≫
          imageFiltrationGradeTransport φ j j' w hj := by
      rw [← Category.assoc, leadingAbelianImageToFiltrationGrade_projection]
    _ = φ.τ₂ ≫ imageFiltrationGradeProjection T.f j' :=
      imageFiltrationGradeProjection_transport φ j j' w hj
    _ = Abelian.factorThruImage S.g ≫
        (leadingAbelianImageTransport φ ≫ leadingAbelianImageToFiltrationGrade T hT j') := by
      rw [← Category.assoc, leadingAbelianImageTransport_factor, Category.assoc,
        leadingAbelianImageToFiltrationGrade_projection]

include hb in
private lemma leadingAbelianBoundaryTransport_square :
    (b ≫ Abelian.factorThruImage S.g) ≫ leadingAbelianImageTransport φ =
      u ≫ (b' ≫ Abelian.factorThruImage T.g) := by
  rw [Category.assoc, leadingAbelianImageTransport_factor, ← Category.assoc,
    hb, Category.assoc]

/-- **The actual abelian image functor transports the original boundary cokernels.**
For abelian \(C\), \(\phi:S\to T\), actual boundaries \(b,b'\), and
\(b'\circ u=\phi_2\circ b\), the native abelian image map gives a
cokernel map between the actual boundary arrows \(e_{S.g}^{\mathrm{Ab}}\circ b\)
and \(e_{T.g}^{\mathrm{Ab}}\circ b'\).

Source: derived here. -/
def leadingAbelianBoundaryCokernelTransport :
    cokernel (b ≫ Abelian.factorThruImage S.g) ⟶
      cokernel (b' ≫ Abelian.factorThruImage T.g) :=
  cokernel.map _ _ u (leadingAbelianImageTransport φ)
    (leadingAbelianBoundaryTransport_square φ b b' u hb)

/-- **Abelian boundary-cokernel transport retains the original image projection.**
For the same \(C,S,T,\phi,b,b',u,h_b\), its two native quotient
projections commute with the actual abelian image-functor map.

Source: derived here. -/
@[reassoc]
theorem leadingAbelianBoundaryCokernelTransport_projection :
    cokernel.π (b ≫ Abelian.factorThruImage S.g) ≫
        leadingAbelianBoundaryCokernelTransport φ b b' u hb =
      leadingAbelianImageTransport φ ≫ cokernel.π (b' ≫ Abelian.factorThruImage T.g) := by
  dsimp only [leadingAbelianBoundaryCokernelTransport]
  exact cokernel.π_map _ _ _ _ _

/-- **The original abelian-image associated-grade isomorphism is natural.**
For abelian \(C\), exact \(S,T\), exact full-boundary pairs \((b,j),(b',j')\),
and the same actual \(\phi,u,w\) squares, the native abelian boundary-cokernel
map and image-filtration grade map commute with the constructed isomorphisms.
This uses the actual abelian image maps carried by original leading-image cones.

Source: derived here. -/
theorem abelianLeadingBoundaryFiltrationGradeIso_hom_naturality :
    (abelianLeadingBoundaryFiltrationGradeIso S hS b j hBJ hB).hom ≫
        imageFiltrationGradeTransport φ j j' w hj =
      leadingAbelianBoundaryCokernelTransport φ b b' u hb ≫
        (abelianLeadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom := by
  apply (cancel_epi (cokernel.π (b ≫ Abelian.factorThruImage S.g))).1
  calc
    cokernel.π (b ≫ Abelian.factorThruImage S.g) ≫
        ((abelianLeadingBoundaryFiltrationGradeIso S hS b j hBJ hB).hom ≫
          imageFiltrationGradeTransport φ j j' w hj) =
        leadingAbelianImageToFiltrationGrade S hS j ≫
          imageFiltrationGradeTransport φ j j' w hj := by
      rw [← Category.assoc, abelianLeadingBoundaryFiltrationGradeIso_projection]
    _ = leadingAbelianImageTransport φ ≫ leadingAbelianImageToFiltrationGrade T hT j' :=
      leadingAbelianImageToFiltrationGrade_naturality φ hS hT j j' w hj
    _ = cokernel.π (b ≫ Abelian.factorThruImage S.g) ≫
        (leadingAbelianBoundaryCokernelTransport φ b b' u hb ≫
          (abelianLeadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom) := by
      rw [← Category.assoc, leadingAbelianBoundaryCokernelTransport_projection,
        Category.assoc, abelianLeadingBoundaryFiltrationGradeIso_projection]

/-- **The inverse abelian-image associated-grade isomorphism is natural as well.**
For the same \(C,S,T,\phi,b,b',u,j,j',w\) and exactness data, the
inverse isomorphisms commute with the original abelian boundary-cokernel
and grade maps. Both equations use the same actual coefficient squares.

Source: derived here. -/
theorem abelianLeadingBoundaryFiltrationGradeIso_inv_naturality :
    imageFiltrationGradeTransport φ j j' w hj ≫
        (abelianLeadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').inv =
      (abelianLeadingBoundaryFiltrationGradeIso S hS b j hBJ hB).inv ≫
        leadingAbelianBoundaryCokernelTransport φ b b' u hb := by
  apply (cancel_mono (abelianLeadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    imageFiltrationGradeTransport φ j j' w hj =
        (abelianLeadingBoundaryFiltrationGradeIso S hS b j hBJ hB).inv ≫
          ((abelianLeadingBoundaryFiltrationGradeIso S hS b j hBJ hB).hom ≫
            imageFiltrationGradeTransport φ j j' w hj) := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = (abelianLeadingBoundaryFiltrationGradeIso S hS b j hBJ hB).inv ≫
        (leadingAbelianBoundaryCokernelTransport φ b b' u hb ≫
          (abelianLeadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom) := by
      rw [abelianLeadingBoundaryFiltrationGradeIso_hom_naturality
        φ b b' u hb hS hT j j' w hj hBJ hB'J' hB hB']
    _ = ((abelianLeadingBoundaryFiltrationGradeIso S hS b j hBJ hB).inv ≫
        leadingAbelianBoundaryCokernelTransport φ b b' u hb) ≫
          (abelianLeadingBoundaryFiltrationGradeIso T hT b' j' hB'J' hB').hom :=
      (Category.assoc _ _ _).symm

end AbelianImage

end CategoryTheory
