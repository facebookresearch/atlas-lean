/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Schur
public import MathlibExt.CategoryTheory.Tensor.Fusion

/-! # Pivotal structures and spherical fusion categories -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.ExactPairing

namespace MetaMathlibExt

variable {C : Type*} [Category* C] [MonoidalCategory C]

section RightRigid

variable [RightRigidCategory C]

/-- The double dual functor using the chosen dual with evaluation $X^* \otimes X \to \mathbf{1}$
and coevaluation $\mathbf{1} \to X \otimes X^*$, called the right dual in Mathlib. -/
def rightDoubleDual (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :
    C ⥤ C where
  obj X := (Xᘁ)ᘁ
  map f := rightAdjointMate (rightAdjointMate f)
  map_id _ := by simp only [rightAdjointMate_id]
  map_comp _ _ := by simp only [comp_rightAdjointMate]

/-- Taking right adjoint mates gives a contravariant map on isomorphisms. -/
def rightDualMapIso {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) : Yᘁ ≅ Xᘁ where
  hom := rightAdjointMate e.hom
  inv := rightAdjointMate e.inv
  hom_inv_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

/-- The canonical comparison $(X \otimes Y)^{**} \cong X^{**} \otimes Y^{**}$. -/
def rightDoubleDualTensorIso (X Y : C) :
    (rightDoubleDual C).obj (X ⊗ Y) ≅ (rightDoubleDual C).obj X ⊗ (rightDoubleDual C).obj Y :=
  (rightDualMapIso (rightDualTensorIso X Y).symm).trans (rightDualTensorIso (Yᘁ) (Xᘁ))

/-- The canonical comparison $\mathbf{1}^{**} \cong \mathbf{1}$. -/
def rightDoubleDualUnitIso (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :
    (rightDoubleDual C).obj (𝟙_ C) ≅ 𝟙_ C := by
  letI : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  let e : (𝟙_ C)ᘁ ≅ 𝟙_ C := rightDualIso HasRightDual.exact exactPairingUnit
  exact (rightDualMapIso e.symm).trans e

end RightRigid

section Rigid

variable [RigidCategory C]

/-- A pivotal structure on a rigid monoidal category is a natural isomorphism
$j : \mathrm{Id} \cong (-)^{**}$ compatible
with the canonical double-dual comparisons for tensor products and the tensor unit. The dual used
has evaluation $X^* \otimes X \to \mathbf{1}$ and coevaluation $\mathbf{1} \to X \otimes X^*$.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Sections 4.7.1–4.7.5)][etingof2015tensor] (not read; unverified). -/
structure PivotalStructure (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] where
  /-- The natural isomorphism from the identity to the double dual. -/
  iso : 𝟭 C ≅ rightDoubleDual C
  /-- Compatibility with the canonical comparison for tensor products. -/
  tensor : ∀ X Y : C,
    iso.hom.app (X ⊗ Y) ≫ (rightDoubleDualTensorIso X Y).hom = iso.hom.app X ⊗ₘ iso.hom.app Y
  /-- Compatibility with the canonical comparison for the tensor unit. -/
  unit : iso.hom.app (𝟙_ C) ≫ (rightDoubleDualUnitIso C).hom = 𝟙 (𝟙_ C)

/-- The left trace of an endomorphism $f : X \to X$ for a pivotal structure $j$ is the
endomorphism of the unit $\mathrm{ev}_{X^*} \circ ((j_X \circ f) \otimes \mathrm{id}_{X^*})
\circ \mathrm{coev}_X$.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Sections 4.7.1–4.7.5)][etingof2015tensor] (not read; unverified). -/
def PivotalStructure.leftTrace (j : PivotalStructure C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (Xᘁ) ≫ ((f ≫ (j.iso.app X).hom) ⊗ₘ 𝟙 (Xᘁ)) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ)

/-- The right trace of an endomorphism $f : X \to X$ for a pivotal structure $j$ is the
endomorphism of the unit $\mathrm{ev}_X \circ (\mathrm{id}_{X^*} \otimes (f \circ j_X^{-1}))
\circ \mathrm{coev}_{X^*}$.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Sections 4.7.1–4.7.5)][etingof2015tensor] (not read; unverified). -/
def PivotalStructure.rightTrace (j : PivotalStructure C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (𝟙 (Xᘁ) ⊗ₘ ((j.iso.app X).inv ≫ f)) ≫ ε_ X (Xᘁ)

end Rigid

/-- Over an algebraically closed field $k$, scalar multiplication on the identity of the tensor
unit identifies $k$ with the endomorphism algebra of that unit in a fusion category. -/
noncomputable def Fusion.unitEndAlgEquiv (k : Type*) [Field k] [IsAlgClosed k] (C : Type*)
    [Category* C] [Fusion k C] : k ≃ₐ[k] End (𝟙_ C) := by
  letI := Fusion.hom_finite (k := k) (C := C) (𝟙_ C) (𝟙_ C)
  letI := Fusion.simple_monoidal_unit (k := k) (C := C)
  refine AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C)))
    ⟨(algebraMap k (End (𝟙_ C))).injective, ?_⟩
  intro f
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f.asHom
  refine ⟨c, ?_⟩
  ext
  change (algebraMap k (End (𝟙_ C)) c).asHom = f.asHom
  simpa only [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom] using hc

/-- A spherical fusion category over $k$ is a fusion category with a pivotal structure $j$,
that is, a natural isomorphism from the identity to the double dual, compatible with the tensor
and unit comparisons. The dual has evaluation $X^* \otimes X \to \mathbf{1}$ and coevaluation
$\mathbf{1} \to X \otimes X^*$. For each endomorphism of each object, `j.leftTrace` and
`j.rightTrace` must agree as endomorphisms of the tensor unit. Over an algebraically closed field
these endomorphisms are identified with scalars by `Fusion.unitEndAlgEquiv`.

Source: [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*
(Sections 4.7.1–4.7.5)][etingof2015tensor] (not read; unverified).
[J. W. Barrett, B. W. Westbury, *Invariants of piecewise-linear 3-manifolds*
(Section 2)][barrettwestbury1996invariants] (not read; unverified). -/
structure SphericalFusionCategory (k : Type*) [Field k] (C : Type*) [Category* C] [Fusion k C] where
  /-- The pivotal structure of the fusion category. -/
  pivotal : PivotalStructure C
  /-- The two pivotal traces agree on every endomorphism. -/
  spherical : ∀ (X : C) (f : X ⟶ X), pivotal.leftTrace f = pivotal.rightTrace f

end MetaMathlibExt
