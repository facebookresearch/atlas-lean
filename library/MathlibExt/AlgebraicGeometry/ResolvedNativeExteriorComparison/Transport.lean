/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Action
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Alternating
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Simplex

/-!
# Comparing the full tensor squares

Over a commutative ring, fix an algebra replacement functor, a shuffle algebra functor,
an affine de Rham system, a simplicial algebra, a resolved cotangent module and a
derived tensor model on the replacement. The relative shuffle gives a quasi-isomorphism
on tensor squares. With a regular unit and coherence model it intertwines symmetry and
swap. Over a ℚ-algebra, given a module exterior square, a normalized wedge and a resolved
exterior comparison, projection followed by that comparison is chain homotopic to transport
followed by normalized exterior multiplication.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorCoherence
open MathlibExt.AlgebraicGeometry.DerivedCoefficientDualModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence (tensor_braid)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence renaming tensor_map → tensorMap_apply

universe u
variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k}
    {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {A : SAlg k}
    (P : ResolvedCotangentModule N D A)
    (T : DerivedTensorModel (coefficientCategory N (Q.functor.obj A)) PUnit.unit)

local notation "U" => family (D.forms A) 1
local notation "tensorPair" => Family.tmul U U

/-- For a simplicial commutative algebra with replacement, shuffle functor and affine de Rham
system, use a resolved cotangent module `P` and derived tensor model `T` on the replacement to
map the native tensor square to the normalized levelwise tensor square of one-forms. -/
def transport : value _ PUnit.unit (T.functor.obj (P.module, P.module)).obj ⟶
    normalizeModule (Family.tensor U U).val :=
  nativeTransport T P.module P.value (coefficients P T).right_linear
    ((coefficients P T).relative tensorPair)

/-- For a simplicial commutative algebra with replacement, shuffle functor and affine de Rham
system, the tensor comparison for a resolved cotangent module `P` and derived tensor model `T`
is a quasi-isomorphism by levelwise flatness on the cofibrant replacement. -/
theorem transport_quasiIso : QuasiIso (transport P T) := by
  have h := (coefficients P T).comparison_quasiIso (flat _ (Q.cofibrant A)) U
  unfold Coefficients.comparison at h
  unfold transport nativeTransport
  infer_instance

private theorem shuffle_lift {R : SAlg k} {X Y Z : Family R} (b : Pairing X Y Z)
    (N : ShuffleAlgebraFunctor k) {p q j : ℤ} (h : p + q = j)
    (x : (normalizeModule X.val).X p) (y : (normalizeModule Y.val).X q) :
    (Moore.map (Family.lift b).val).f j
      (((X.tmul Y).shuffle N).f j (tensorElement _ _ h x y)) =
      (b.shuffle N).f j (tensorElement _ _ h x y) := by
  have he := (X.tmul Y).shuffle_natural N b (𝟙 _) (𝟙 _) (Family.lift b).val
    (fun _ x y => Family.lift_tmul b x y)
  rw [Moore.map_id, Moore.map_id] at he
  exact Pairing.square_apply he h x y

variable {unit : DGDerivedModules k (coefficientCategory N (Q.functor.obj A))}
    {unit_eq : unit.obj = regularModule _ PUnit.unit}
    (B : CoherenceModel _ PUnit.unit T unit unit_eq)

/-- For a simplicial commutative algebra with replacement, shuffle functor and affine de Rham
system, fix a resolved cotangent module and a derived tensor model with regular unit and
coherence model. Transport intertwines the native symmetry with the normalized simplicial swap. -/
theorem transport_swap :
    moduleComponent (B.symmetry P.module P.module).hom (op PUnit.unit) ≫ transport P T =
      transport P T ≫ Moore.map (swap (D.forms A)).val := by
  apply nativeTransport_symmetry _ _ _ (coefficients P T).right_linear _ B
  intro p q j h x y
  have hs := shuffle_lift (tensorPair).transpose N h (P.value.hom.f p x) (P.value.hom.f q y)
  rw [Pairing.shuffle_transpose, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    tensor_braid, map_zsmul_unit] at hs
  exact hs.symm

variable [Algebra ℚ k] {P T B}

/-- Over a commutative ℚ-algebra, take a simplicial algebra with replacement, shuffle functor
and affine de Rham system, a resolved cotangent module, a derived tensor model with regular
unit and coherence model, a module exterior square and a normalized wedge. For any resolved
exterior comparison `C`, the evaluated projection followed by `C.map` is chain homotopic to
transport followed by normalized exterior multiplication. -/
theorem transport_project
    {E : ModuleExteriorSquare _ PUnit.unit T unit unit_eq B P.module}
    {W : NormalizedFormWedge (D.forms A)}
    (C : ResolvedExteriorFormComparison N D A P T unit unit_eq B E W) :
    Nonempty (Homotopy
      (moduleComponent ((DGFunctor.homEquivDGCycles k _ _).symm
        ⟨E.projection, E.projection_closed⟩) (op PUnit.unit) ≫ C.map)
      (transport P T ≫ Moore.map (project (D.forms A)).val)) := by
  obtain ⟨w, hw, ⟨H⟩⟩ := C.normalized
  let e := (T.value P.module P.module).comparison
  have he : e.hom ≫ w = transport P T ≫ Moore.map (project (D.forms A)).val := by
    apply nativeTransport_comp _ _ _ (coefficients P T).right_linear _
    intro p q j h x y
    erw [Iso.inv_hom_id_assoc, hw, HomologicalComplex.comp_f, ModuleCat.comp_apply,
      tensorMap_apply, wedge_eq _ N W]
    exact (shuffle_lift (pairing (D.forms A)) N h (P.value.hom.f p x) (P.value.hom.f q y)).symm
  exact ⟨(Homotopy.ofEq (e.hom_inv_id_assoc _).symm).trans
    ((H.compLeft e.hom).trans (Homotopy.ofEq he))⟩

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms
