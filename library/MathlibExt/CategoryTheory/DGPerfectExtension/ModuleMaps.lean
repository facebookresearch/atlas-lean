/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGScalarExtensionModels

/-!
# Closed module maps and their homotopy classes

Pass from a closed degree-zero natural transformation to an ordinary module morphism and
from an ordinary module morphism to its class in the homotopy category.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open CochainComplex.HomComplex

namespace MathlibExt.DGPerfectExtension

universe u
variable {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f}

/-- The closed degree-zero elements of a coefficient complex. -/
abbrev cycles (X : Cochains k) := LinearMap.ker (X.d 0 1).hom

/-- View a DG cycle as an element of the kernel of the degree-zero differential. -/
def cycleCoordinates {A : Type*} [DGCategory k A] (X Y : A) :
    dgCycles k X Y ≃ cycles (dgHomComplex k X Y) :=
  Equiv.subtypeEquivRight fun _ => (mem_dgCycles k).trans LinearMap.mem_ker.symm

/-- The action of a chain map on degree-zero cycles. -/
def onCycles {X Y : Cochains k} (g : X ⟶ Y) (a : cycles X) : cycles Y :=
  ⟨g.f 0 a.val, by
    change (Y.d 0 1) ((g.f 0) a.val) = 0
    rw [← ConcreteCategory.comp_apply, g.comm, ConcreteCategory.comp_apply]
    exact (congrArg (g.f 1) (LinearMap.mem_ker.mp a.property)).trans (map_zero _)⟩

/-- The closed homogeneous morphism associated to an ordinary right-module map. -/
abbrev asCycle {C : DGCat k} {M N : RightModule k C} (m : M ⟶ N) :=
  DGFunctor.homEquivDGCycles k M N m

/-- The component of the associated cycle is the component of the original module map. -/
theorem asCycle_app {C : DGCat k} {M N : RightModule k C} (m : M ⟶ N) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (asCycle m).val = m.dgApp x := by
  rw [DGFunctor.dgApp_homEquivDGCycles_apply, DGNatTrans.dgApp_eq_dgClosedHom]

/-- The representable right module as an object of the cofibrant DG category. -/
abbrev generator (c : C) : DGDerivedModules k C :=
  ⟨(dgYoneda k).obj c, isCofibrantModule_dgRepresentable c⟩

/-- The localization of right modules at pointwise quasi-isomorphisms. -/
abbrev loc (C : DGCat k) := moduleQ (fun y : Cᵒᵖ => canonicalEvaluation (k := k) y)

open DGHomotopyCategory Localization.Construction

/-- Send a right module and an ordinary morphism to the degree-zero homotopy category. -/
def toH0 (C : DGCat k) : RightModule k C ⥤ DGHomotopyCategory k (RightModule k C) where
  obj M := of k M
  map m := homOf k (asCycle m).val (asCycle m).property
  map_id M := by simpa only [asCycle, DGFunctor.homEquivDGCycles_id] using homOf_dgId k M
  map_comp a b := by
    symm
    apply homOf_comp_eq_homOf_of_dgComp_eq
    simpa only [dgCompZero_def] using (DGFunctor.homEquivDGCycles_comp k a b).symm

/-- The weak equivalences determined by the canonical point evaluations. -/
abbrev weak (C : DGCat k) := moduleWeakEquivalences (fun x : Cᵒᵖ => canonicalEvaluation (k := k) x)

end MathlibExt.DGPerfectExtension
