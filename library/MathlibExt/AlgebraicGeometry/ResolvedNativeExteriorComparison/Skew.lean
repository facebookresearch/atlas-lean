/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons

/-!
# Evaluating the native exterior splitting

Let `C` be a DG category over a commutative ℚ-algebra. At an object `o`, fix a derived
tensor model, a unit with underlying module equal to the regular module at `o`, and a
coherence model. Given a module exterior square of a cofibrant module, evaluating its
two DG boundaries at `o` gives the section and projector homotopies of cochain maps.
-/

set_option backward.isDefEq.respectTransparency false
public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Skew

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorCoherence
open MathlibExt.AlgebraicGeometry.DerivedCoefficientDualModels
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.DGSource
open CochainComplex.HomComplex

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {o : C}
    {T : DerivedTensorModel C o} {unit : DGDerivedModules k C}
    {unit_eq : unit.obj = regularModule C o} {B : CoherenceModel C o T unit unit_eq}
    {P : DGDerivedModules k C}

private theorem app_hom {M N : RightModule k C} (f : M ⟶ N) (x : Cᵒᵖ) :
    (DGFunctor.dgApp k 0 x ((DGFunctor.homEquivDGCycles k _ _) f).val : Cochain _ _ 0) =
      Cochain.ofHom (moduleComponent f x) := by
  rw [DGFunctor.dgApp_homEquivDGCycles_apply, moduleComponent, Cocycle.cochain_ofHom_homOf_eq_coe]
  exact (DGNatTrans.dgApp_eq_dgClosedHom f x).symm

private theorem app_comp {M N : RightModule k C} (a : DGHom k 0 M N)
    (b : DGHom k 0 N M) (x : Cᵒᵖ) :
    (DGFunctor.dgApp k 0 x (dgComp k a b (zero_add 0)) : Cochain _ _ 0) =
      (DGFunctor.dgApp k 0 x a : Cochain _ _ 0).comp
        (DGFunctor.dgApp k 0 x b : Cochain _ _ 0) (zero_add 0) := by
  rw [DGFunctor.dgApp_dgComp, dgComp_linearHomComplex, zero_mul,
    Int.negOnePow_zero, one_smul]

variable [Algebra ℚ k] (E : ModuleExteriorSquare C o T unit unit_eq B P)

/-- Given a module exterior square of a cofibrant module in a coherent derived tensor model
with regular unit over a commutative ℚ-algebra, evaluate its inclusion into the tensor square
at the coefficient object. -/
@[expose] def inc : value C o E.module.obj ⟶ value C o (T.functor.obj (P, P)).obj :=
  moduleComponent ((DGFunctor.homEquivDGCycles k _ _).symm
    ⟨E.inclusion, E.inclusion_closed⟩) (op o)

/-- Given a module exterior square of a cofibrant module in a coherent derived tensor model
with regular unit over a commutative ℚ-algebra, evaluate the projection from the tensor square
at the coefficient object. -/
@[expose] def proj : value C o (T.functor.obj (P, P)).obj ⟶ value C o E.module.obj :=
  moduleComponent ((DGFunctor.homEquivDGCycles k _ _).symm
    ⟨E.projection, E.projection_closed⟩) (op o)

/-- For a module exterior square of a cofibrant module in a coherent derived tensor model with
regular unit over a commutative ℚ-algebra, the section boundary gives a homotopy from the
evaluated inclusion followed by projection to the identity via `Cochain.equivHomotopy`. -/
def sectionHomotopy : Homotopy (inc E ≫ proj E) (𝟙 _) := by
  refine (Cochain.equivHomotopy _ _).symm ?_
  refine ⟨DGFunctor.dgApp k (-1) (op o) E.section_homotopy, ?_⟩
  have he := congrArg (DGFunctor.dgApp k 0 (op o)) E.section_identity
  erw [DGFunctor.dgApp_dgDifferential k E.section_homotopy, dgDifferential_linearHomComplex,
    map_sub, app_comp, DGFunctor.dgApp_dgId, dgId_linearHomComplex] at he
  rw [← sub_eq_iff_eq_add, Cochain.ofHom_comp]
  simp only [inc, proj, ← app_hom, Equiv.apply_symm_apply]
  exact he.symm

/-- For a module exterior square of a cofibrant module in a coherent derived tensor model with
regular unit over a commutative ℚ-algebra, the projector boundary gives a homotopy from the
evaluated projection followed by inclusion to half the difference of the identity and the
evaluated symmetry via `Cochain.equivHomotopy`. -/
def projectorHomotopy : Homotopy (proj E ≫ inc E)
    (algebraMap ℚ k (1 / 2 : ℚ) • (𝟙 _ - moduleComponent (B.symmetry P P).hom (op o))) := by
  refine (Cochain.equivHomotopy _ _).symm ?_
  refine ⟨DGFunctor.dgApp k (-1) (op o) E.projector_homotopy, ?_⟩
  have he := congrArg (DGFunctor.dgApp k 0 (op o)) E.projector_identity
  erw [DGFunctor.dgApp_dgDifferential k E.projector_homotopy, dgDifferential_linearHomComplex,
    map_sub, app_comp, moduleSkewProjector, map_smul, map_sub, DGFunctor.dgApp_dgId,
    dgId_linearHomComplex] at he
  rw [← sub_eq_iff_eq_add, Cochain.ofHom_comp, Cochain.ofHom_smul, Cochain.ofHom_sub]
  simp only [inc, proj, ← app_hom, Equiv.apply_symm_apply]
  exact he.symm

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Skew
