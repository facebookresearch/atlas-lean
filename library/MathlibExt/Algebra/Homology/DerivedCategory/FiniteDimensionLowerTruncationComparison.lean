/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedTruncationAmplitude
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Actual lower-truncation comparison above finite derived amplitude

The canonical map `K → τ≥(b+1) K` induces an epimorphism on derived
cohomology in degrees `i ≥ b+d`, and an isomorphism in degrees `i>b+d`, under
the ordinary-derived coefficient bound `d`. The proof applies the long
exact cohomology sequence to the mapped truncation triangle. It earns the
comparison properties from the vanishing of the discarded upper-bounded piece.
The input remains bounded below; no expected comparison isomorphism is assumed.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- At the boundary `b+d`, the derived cohomology of the lower-truncation projection is an
epimorphism. -/
theorem epi_rightDerivedPlus_truncGEπ_homology_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b i : ℤ) (hi : b + (d : ℤ) ≤ i) :
    Epi ((DerivedCategory.Plus.homologyFunctor D i).map
      (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ (b+1)).app K))) := by
  let t : TStructure (DerivedCategory.Plus C) := DerivedCategory.Plus.TStructure.t
  let T := (t.triangleLTGE (b+1)).obj K
  let G := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let U := G.mapTriangle.obj T
  have hT : T ∈ distTriang (DerivedCategory.Plus C) :=
    t.triangleLTGE_distinguished (b+1) K
  have hU : U ∈ distTriang (DerivedCategory D) := G.map_distinguished T hT
  letI hupper : T.obj₁.IsLE b := by
    change t.IsLE ((t.truncLT (b+1)).obj K) b
    exact t.isLE_truncLT_obj K (b+1) b (by omega)
  letI := F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF T.obj₁ b
  have hz : IsZero ((DerivedCategory.homologyFunctor D (i+1)).obj U.obj₁) :=
    DerivedCategory.Plus.isZero_homology_of_isLE
      (F.rightDerivedFunctorPlus.obj T.obj₁) (b + (d : ℤ)) (i+1) (by omega)
  have hepi := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff U hU i (i+1) rfl).2
    (hz.eq_of_tgt _ _)
  exact hepi

/-- Strictly above `b+d`, the lower-truncation projection is
an isomorphism on derived cohomology. -/
theorem isIso_rightDerivedPlus_truncGEπ_homology_of_ordinary_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory.Plus C) (b i : ℤ) (hi : b + (d : ℤ) < i) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D i).map
      (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ (b+1)).app K))) := by
  let t : TStructure (DerivedCategory.Plus C) := DerivedCategory.Plus.TStructure.t
  let T := (t.triangleLTGE (b+1)).obj K
  let G := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let U := G.mapTriangle.obj T
  have hU : U ∈ distTriang (DerivedCategory D) :=
    G.map_distinguished T (t.triangleLTGE_distinguished (b+1) K)
  letI hupper : T.obj₁.IsLE b := by
    change t.IsLE ((t.truncLT (b+1)).obj K) b
    exact t.isLE_truncLT_obj K (b+1) b (by omega)
  letI := F.rightDerivedPlus_isLE_of_ordinary_bound_on_plus d hF T.obj₁ b
  have hz : IsZero ((DerivedCategory.homologyFunctor D i).obj U.obj₁) :=
    DerivedCategory.Plus.isZero_homology_of_isLE
      (F.rightDerivedFunctorPlus.obj T.obj₁) (b + (d : ℤ)) i hi
  have hmono := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff U hU i).2
    (hz.eq_of_src _ _)
  letI := hmono
  letI := F.epi_rightDerivedPlus_truncGEπ_homology_of_ordinary_bound d hF K b i (by omega)
  exact isIso_of_mono_of_epi _

end CategoryTheory.Functor
