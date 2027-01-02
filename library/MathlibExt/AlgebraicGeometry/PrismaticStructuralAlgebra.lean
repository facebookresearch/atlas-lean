/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PrismaticAlgebraHypermodels
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# The algebra structure on the relative prismatic structure sheaf

The structural algebra presheaf maps to a sheaf of algebras whose underlying module sheaf
is the relative prismatic structure sheaf, compatibly with the sheafification unit.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.PrismaticAlgebraModels

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.PadicFormalSchemes
open MathlibExt.AlgebraicGeometry.PrismaticCosimplicialAlgebras
open MathlibExt.AlgebraicGeometry.PrismaticAlgebraHypermodels
open MathlibExt.AlgebraicGeometry.RelativePrismaticSite

-- For module presheaves, local bijectivity can be checked on underlying types.
private theorem moduleW_of_forget {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    {A : Type} [Ring A] {F G : Cᵒᵖ ⥤ ModuleCat.{1} A} (f : F ⟶ G)
    (h : J.W (whiskerRight f (forget (ModuleCat.{1} A)))) : J.W f := by
  let : HasLimits (ModuleCat.{1} A) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  let : PreservesColimitsOfSize.{1, 1} (forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1, 0, 1, 1} A
  let : PreservesFilteredColimits (forget (ModuleCat.{1} A)) :=
    comp_preservesFilteredColimits.{1, 1} (forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1})
      (forget AddCommGrpCat.{1})
  rw [J.W_iff_isLocallyBijective, ← Presheaf.isLocallyInjective_forget_iff,
    Presheaf.isLocallySurjective_iff_whisker_forget]
  exact (J.W_iff_isLocallyBijective _).mp h

/-- The prismatic structure sheaf as a sheaf of algebras: let $p$ be a prime, $(A, I)$ a bounded
prism and $X$ a $p$-adic formal scheme over $\operatorname{Spf}(A/I)$ (`FormalScheme`, with levels
over $A/(I+(p)^{n+1})$). Then there are a sheaf of commutative $A$-algebras on the relative
prismatic site of $X$, an identification of its underlying sheaf of modules with the structure
sheaf $\mathcal{O}_\Delta$, and a map to it from the structure presheaf of algebras through which
this identification is the sheafification unit (`StructuralAlgebra`). -/
public def structuralAlgebra
    (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
    (X : FormalScheme p P.ring P.ideal) : StructuralAlgebra p P X := by
  let J := topology p P X
  let F := algebraPresheaf p P X
  let R := F ⋙ forget₂ (CommAlgCat.{1} P.ring) CommRingCat.{1}
  let S := sheafify J R
  let η := toSheafify J R
  letI (U : (Obj p P X)ᵒᵖ) : Algebra P.ring (S.obj U) :=
    ((η.app U).hom.comp (algebraMap P.ring (F.obj U))).toAlgebra
  let B : (Obj p P X)ᵒᵖ ⥤ CommAlgCat.{1} P.ring :=
    { obj U := CommAlgCat.of P.ring (S.obj U)
      map {U V} f := CommAlgCat.ofHom ⟨(S.map f).hom, by
        intro a
        exact (NatTrans.naturality_apply η f (algebraMap P.ring (F.obj U) a)).symm.trans
          (congrArg (η.app V).hom ((F.map f).hom.commutes a))⟩
      map_id U := by ext x; exact congrArg (fun g ↦ g.hom x) (S.map_id U)
      map_comp f g := by ext x; exact congrArg (fun k ↦ k.hom x) (S.map_comp f g) }
  let ι : F ⟶ B :=
    { app U := CommAlgCat.ofHom ⟨(η.app U).hom, fun _ ↦ rfl⟩
      naturality _ _ f := by ext x; exact NatTrans.naturality_apply η f x }
  have hB : Presheaf.IsSheaf J (B ⋙ algebraModules P.ring) := by
    let : HasLimits (ModuleCat.{1} P.ring) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
    apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget (ModuleCat.{1} P.ring))).mpr
    exact (Presheaf.isSheaf_iff_isSheaf_forget J S (forget _)).mp
      ((presheafToSheaf J _).obj R).property
  let T : AlgebraSheaf p P X := ⟨B, hB⟩
  let u := (underlyingPresheafIso p P X).inv ≫ whiskerRight ι (algebraModules P.ring)
  have hu : J.W u := by
    apply J.W.comp_mem _ _ (J.W.of_isIso _)
    apply moduleW_of_forget
    exact J.W_of_preservesSheafification (forget CommRingCat.{1}) η (J.W_toSheafify R)
  let e : structureSheaf p P X ⟶ (moduleSheaves p P X).obj T := ⟨sheafifyLift J u hB⟩
  have he : toSheafify J (structurePresheaf p P X) ≫ e.hom = u :=
    toSheafify_sheafifyLift J u hB
  have : IsIso e := by
    apply (J.W_sheafToPresheaf_map_iff_isIso e).mp
    apply (J.W.precomp_iff _ _ (J.W_toSheafify (structurePresheaf p P X))).mp
    exact he.symm ▸ hu
  refine ⟨T, (asIso e).symm, ι, ?_⟩
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (Iso.comp_inv_eq ((sheafToPresheaf J _).mapIso (asIso e))).mpr he.symm

end WantedExt.AlgebraicGeometry.PrismaticAlgebraModels
