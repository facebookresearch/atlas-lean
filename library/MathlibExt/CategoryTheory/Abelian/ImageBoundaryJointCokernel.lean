/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# The boundary cokernel inside an actual leading image

Let \(X\xrightarrow{f}Y\xrightarrow{\alpha}Z\) be an exact pair in an
abelian category, and let \(b:W\to Y\) be another actual incoming arrow.
The epic image projection \(e:Y\to\operatorname{im}(\alpha)\) is a cokernel
of \(f\). Consequently, quotienting \(\operatorname{im}(\alpha)\) by \(be\)
is the same as quotienting \(Y\) by the two incoming arrows \(f,b\).

The comparison is constructed from the native cokernel of \(f\), not from
an assumed quotient map or isomorphism. Its characteristic equation is
\(\theta\circ\pi_{e\circ b}\circ e=\pi_{[f,b]}\). This is the exact intermediate
comparison needed when a leading image and a filtration grade initially
have different ambient objects.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ShortComplex C) (hS : S.Exact) {W : C} (b : W ⟶ S.X₂)

private lemma jointCokernel_left_zero :
    S.f ≫ cokernel.π (biprod.desc S.f b) = 0 := by
  have h := congrArg (fun k => biprod.inl ≫ k)
    (cokernel.condition (biprod.desc S.f b))
  simpa only [← Category.assoc, biprod.inl_desc, comp_zero] using h

private lemma jointCokernel_right_zero :
    b ≫ cokernel.π (biprod.desc S.f b) = 0 := by
  have h := congrArg (fun k => biprod.inr ≫ k)
    (cokernel.condition (biprod.desc S.f b))
  simpa only [← Category.assoc, biprod.inr_desc, comp_zero] using h

private def jointCokernelImageDesc :
    image S.g ⟶ cokernel (biprod.desc S.f b) :=
  ((hS.isColimitImage).desc' (cokernel.π (biprod.desc S.f b))
    (jointCokernel_left_zero S b)).val

private lemma jointCokernelImageDesc_projection :
    factorThruImage S.g ≫ jointCokernelImageDesc S hS b =
      cokernel.π (biprod.desc S.f b) :=
  ((hS.isColimitImage).desc' (cokernel.π (biprod.desc S.f b))
    (jointCokernel_left_zero S b)).property

private lemma boundary_comp_jointCokernelImageDesc_zero :
    (b ≫ factorThruImage S.g) ≫ jointCokernelImageDesc S hS b = 0 := by
  rw [Category.assoc, jointCokernelImageDesc_projection]
  exact jointCokernel_right_zero S b

/-- **The actual boundary-image cokernel maps to the joint cokernel.**
Let \(C\) be abelian, \(S=(X\xrightarrow{f}Y\xrightarrow{\alpha}Z)\)
an exact short complex, and \(b:W\to Y\) an arbitrary morphism.
Writing \(e:Y\twoheadrightarrow\operatorname{im}(\alpha)\), this is the
map from \(\operatorname{coker}(e\circ b)\) to \(\operatorname{coker}[f,b]\)
induced by the native image projection and its cokernel property.

Source: derived here. -/
def imageBoundaryToJointCokernel :
    cokernel (b ≫ factorThruImage S.g) ⟶ cokernel (biprod.desc S.f b) :=
  cokernel.desc _ (jointCokernelImageDesc S hS b)
    (boundary_comp_jointCokernelImageDesc_zero S hS b)

/-- **The comparison retains the original common quotient map.**
For the same abelian \(C\), exact \(S\), and \(b:W\to S.X_2\), let \(e\)
be the original image projection and \(\theta\) the comparison above.
Then \(\theta\circ\pi_{e\circ b}\circ e=\pi_{[f,b]}\).

Source: derived here. -/
theorem imageBoundaryToJointCokernel_projection :
    (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g)) ≫
        imageBoundaryToJointCokernel S hS b =
      cokernel.π (biprod.desc S.f b) := by
  rw [Category.assoc]
  dsimp only [imageBoundaryToJointCokernel]
  rw [cokernel.π_desc]
  exact jointCokernelImageDesc_projection S hS b

private lemma joint_comp_boundaryCokernel_zero :
    biprod.desc S.f b ≫
        (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g)) = 0 := by
  apply biprod.hom_ext'
  · simp only [← Category.assoc, biprod.inl_desc,
      comp_factorThruImage_eq_zero S.zero, zero_comp, comp_zero]
  · simp only [← Category.assoc, biprod.inr_desc, cokernel.condition, comp_zero]

/-- **The joint cokernel maps back to the boundary-image cokernel.**
For abelian \(C\), exact \(S=(f,\alpha)\), and \(b:W\to S.X_2\), the
map \(e\) followed by the cokernel of \(be\) kills both \(f\) and \(b\).
Its native joint-cokernel descent is the reverse comparison.

Source: derived here. -/
def jointCokernelToImageBoundary :
    cokernel (biprod.desc S.f b) ⟶ cokernel (b ≫ factorThruImage S.g) :=
  cokernel.desc _ (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g))
    (joint_comp_boundaryCokernel_zero S b)

/-- **The reverse comparison retains the image-boundary projection.**
For the same \(C,S,b\), if \(\eta\) is the reverse comparison, then
\(\eta\circ\pi_{[f,b]}=\pi_{e\circ b}\circ e\).

Source: derived here. -/
theorem jointCokernelToImageBoundary_projection :
    cokernel.π (biprod.desc S.f b) ≫ jointCokernelToImageBoundary S b =
      factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g) := by
  dsimp only [jointCokernelToImageBoundary]
  exact cokernel.π_desc _ _ _

/-- **The two concrete quotient constructions are isomorphic.**
Let \(C\) be abelian, \(S=(X\xrightarrow{f}Y\xrightarrow{\alpha}Z)\)
exact, and \(b:W\to Y\). Then
\[
\operatorname{coker}(b e)\cong\operatorname{coker}[f,b],
\qquad e:Y\twoheadrightarrow\operatorname{im}(\alpha).
\]
The two maps are the preceding native descents. Their inverse equations
are checked after the actual epic quotient projections.

Source: derived here. -/
def imageBoundaryJointCokernelIso :
    cokernel (b ≫ factorThruImage S.g) ≅ cokernel (biprod.desc S.f b) where
  hom := imageBoundaryToJointCokernel S hS b
  inv := jointCokernelToImageBoundary S b
  hom_inv_id := by
    apply (cancel_epi (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g))).1
    simp only [← Category.assoc, imageBoundaryToJointCokernel_projection,
      jointCokernelToImageBoundary_projection, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π (biprod.desc S.f b))).1
    simp only [← Category.assoc, jointCokernelToImageBoundary_projection,
      imageBoundaryToJointCokernel_projection, Category.comp_id]

/-- **The isomorphism is characterized by the original projection.**
For the same \(C,S,h_S,b\), its forward map satisfies
\(\theta\circ\pi_{e\circ b}\circ e=\pi_{[f,b]}\).

Source: derived here. -/
theorem imageBoundaryJointCokernelIso_hom_projection :
    (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g)) ≫
        (imageBoundaryJointCokernelIso S hS b).hom =
      cokernel.π (biprod.desc S.f b) :=
  imageBoundaryToJointCokernel_projection S hS b

/-- **The inverse is characterized by the same two quotient maps.**
For the same \(C,S,h_S,b\), the inverse satisfies
\(\theta^{-1}\circ\pi_{[f,b]}=\pi_{e\circ b}\circ e\).

Source: derived here. -/
theorem imageBoundaryJointCokernelIso_inv_projection :
    cokernel.π (biprod.desc S.f b) ≫ (imageBoundaryJointCokernelIso S hS b).inv =
      factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g) :=
  jointCokernelToImageBoundary_projection S b

/-- **The forward quotient comparison is unique.**
For abelian \(C\), exact \(S\), and \(b:W\to S.X_2\), any morphism
\(m:\operatorname{coker}(e\circ b)\to\operatorname{coker}[f,b]\) with
\(m\circ\pi_{e\circ b}\circ e=\pi_{[f,b]}\) is the constructed comparison.
The characteristic map is epic, so no additional choice is present.

Source: derived here. -/
theorem imageBoundaryJointCokernelIso_hom_unique
    (m : cokernel (b ≫ factorThruImage S.g) ⟶ cokernel (biprod.desc S.f b))
    (hm : (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g)) ≫ m =
      cokernel.π (biprod.desc S.f b)) :
    m = (imageBoundaryJointCokernelIso S hS b).hom := by
  apply (cancel_epi (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g))).1
  exact hm.trans (imageBoundaryJointCokernelIso_hom_projection S hS b).symm

end CategoryTheory
