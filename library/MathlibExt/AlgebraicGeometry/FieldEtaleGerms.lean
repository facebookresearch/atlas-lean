/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import MathlibExt.AlgebraicGeometry.NisnevichResidueFieldModels

/-!
# Sections and germs of étale module sheaves

The sheaf condition allows gluing on any jointly surjective family.
Equality at a geometric lift implies equality on a pointed neighbourhood,
which suffices on a one-point test.
-/

public section
namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.Opposite
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

variable {X : Scheme.{0}} {U : X.Etale} {Ω : Type} [Field Ω] [IsAlgClosed Ω]

/-- Compatible sections of a coefficient sheaf on the small étale site
glue uniquely over any jointly surjective family of morphisms of tests,
by `Presieve.isSheafFor_arrows_iff`. -/
theorem glueEtaleSections (F : Coefficients X) {I : Type*} {V : I → X.Etale}
    (f : ∀ i, V i ⟶ U) (hf : ∀ x : U.left, ∃ i y, (f i).left y = x)
    (a : ∀ i, F.obj.obj (op (V i)))
    (ha : ∀ i j (Z : X.Etale) (g : Z ⟶ V i) (h : Z ⟶ V j), g ≫ f i = h ≫ f j →
      F.obj.map g.op (a i) = F.obj.map h.op (a j)) :
    ∃! b : F.obj.obj (op U), ∀ i, F.obj.map (f i).op b = a i := by
  have hs := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{1} Scalar))).mp F.property
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact hf x)
  exact (Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate _).mpr ((isSheaf_iff_isSheaf_of_type _ _).mp hs _ hc)) a ha

/-- Equality of two sections of a coefficient sheaf on an étale test follows
from equality on some étale neighbourhood of each point of the test. -/
theorem etaleSectionExt (F : Coefficients X) {a b : F.obj.obj (op U)}
    (h : ∀ x : U.left, ∃ (V : X.Etale) (f : V ⟶ U) (y : V.left),
      f.left y = x ∧ F.obj.map f.op a = F.obj.map f.op b) : a = b := by
  choose V f y hy he using h
  have hc : ∀ x : U.left, ∃ i z, (f i).left z = x := fun x => ⟨x, y x, hy x⟩
  have hu := glueEtaleSections F f hc (fun i => F.obj.map (f i).op b) (by
    intro i j Z g h e
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, e])
  exact hu.unique he (fun _ => rfl)

/-- Every point of a scheme has a geometric point above it, by
`AlgebraicGeometry.Scheme.fromSpecAlgebraicClosure_apply`. -/
theorem geometricPointAbove (X : Scheme.{0}) (x : X) :
    ∃ (B : Type) (_ : Field B) (_ : IsAlgClosed B) (p : Spec (.of B) ⟶ X), p default = x :=
  ⟨AlgebraicClosure (X.residueField x), inferInstance, inferInstance,
    X.fromSpecAlgebraicClosure x, X.fromSpecAlgebraicClosure_apply x default⟩

/-- Sections of an étale coefficient sheaf are detected by their germs at
lifts from algebraically closed fields. This uses
`GrothendieckTopology.Point.toPresheafFiber_eq_iff'`. -/
theorem etaleGermExt (F : Coefficients X) {a b : F.obj.obj (op U)}
    (h : ∀ (B : Type) [Field B] [IsAlgClosed B] (p : Spec (.of B) ⟶ X)
      (t : GeometricLift p U), stalkSection p F U t a = stalkSection p F U t b) : a = b := by
  apply etaleSectionExt F
  intro x
  obtain ⟨B, _, _, z, hz⟩ := geometricPointAbove U.left x
  let p := z ≫ U.hom
  let t : GeometricLift p U := Over.homMk z
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits
    (forget (ModuleCat.{1} Scalar))
  obtain ⟨V, f, y, hy, hab⟩ :=
    ((Scheme.pointSmallEtale p).toPresheafFiber_eq_iff' (P := F.obj) U t a b).mp (h B p t)
  refine ⟨V, f, y.left (default : Spec (.of B)), ?_, hab⟩
  have e : y.left ≫ f.left = z := congrArg Over.Hom.left hy
  exact (congrArg (fun w : Spec (.of B) ⟶ U.left => w default) e).trans hz

/-- On a one-point étale test, the germ at any given geometric lift into
the test is injective, by `GrothendieckTopology.Point.toPresheafFiber_eq_iff'`. -/
theorem etaleGermInjective (F : Coefficients X) [Subsingleton U.left]
    (p : Spec (.of Ω) ⟶ X) (t : GeometricLift p U) :
    Function.Injective (stalkSection p F U t) := by
  intro a b e
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits
    (forget (ModuleCat.{1} Scalar))
  obtain ⟨V, f, y, _, hab⟩ :=
    ((Scheme.pointSmallEtale p).toPresheafFiber_eq_iff' (P := F.obj) U t a b).mp e
  exact etaleSectionExt F fun x =>
    ⟨V, f, y.left (default : Spec (.of Ω)), Subsingleton.elim .., hab⟩

/-- Sections of a coefficient sheaf on a family of open étale subobjects
glue uniquely without a compatibility hypothesis if each lift from an
algebraically closed field into the test factors through exactly one member. -/
theorem glueDisjointEtaleSections (F : Coefficients X) {I : Type*} {V : I → X.Etale}
    (d : ∀ i, V i ⟶ U) (hd : ∀ i, IsOpenImmersion (d i).left)
    (hc : ∀ (B : Type) [Field B] [IsAlgClosed B] (z : Spec (.of B) ⟶ U.left),
      ∃! i, ∃ w : Spec (.of B) ⟶ (V i).left, w ≫ (d i).left = z)
    (a : ∀ i, F.obj.obj (op (V i))) :
    ∃! b : F.obj.obj (op U), ∀ i, F.obj.map (d i).op b = a i := by
  apply glueEtaleSections
  · intro x
    obtain ⟨B, _, _, z, hz⟩ := geometricPointAbove _ x
    obtain ⟨i, ⟨w, hw⟩, _⟩ := hc B z
    exact ⟨i, w default, (congrArg (fun u : Spec (.of B) ⟶ U.left => u default) hw).trans hz⟩
  · intro i j Z g h e
    apply etaleGermExt
    intro B _ _ p t
    have e' : t.left ≫ g.left ≫ (d i).left = t.left ≫ h.left ≫ (d j).left :=
      congrArg (fun u : Z ⟶ U => t.left ≫ u.left) e
    have hij := (hc B (t.left ≫ h.left ≫ (d j).left)).unique
      (show ∃ w, w ≫ (d i).left = _ from ⟨t.left ≫ g.left, (Category.assoc ..).trans e'⟩)
      (show ∃ w, w ≫ (d j).left = _ from ⟨t.left ≫ h.left, Category.assoc ..⟩)
    subst j
    have eg : g = h := MorphismProperty.Over.Hom.ext
      ((cancel_mono (d i).left).mp (congrArg (fun u : Z ⟶ U => u.left) e))
    rw [eg]

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
