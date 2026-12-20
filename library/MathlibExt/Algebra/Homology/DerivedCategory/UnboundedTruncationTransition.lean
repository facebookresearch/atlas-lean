/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedTruncationIntervalAmplitude
public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedTriangulated
public import MathlibExt.CategoryTheory.Triangulated.TStructure.TruncationTransitionFactorization

/-!
# Finite-dimension stability of unbounded truncation transitions

For an arbitrary derived complex `K`, the transition `τ≥a K → τ≥b K`
with `a ≤ b` is invertible on total derived cohomology in degree `i` when
`b-1+d < i`. Its bounded interval fiber has upper derived amplitude
`b-1+d`, and the long exact cohomology sequence gives invertibility of the
projection. A factorization through double truncation identifies this
projection with the canonical transition. Convergence to `K` is a separate claim.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- A primitive ordinary coefficient dimension bound earns invertibility on
total cohomology of the canonical transition between lower truncations of `K`. -/
theorem isIso_totalRightDerived_truncGE_transition_of_coefficient_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (a b i : ℤ) (hab : a ≤ b)
    (hi : b-1+(d : ℤ) < i) :
    IsIso ((DerivedCategory.homologyFunctor D i).map
      (RF.map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE a b hab).app K))) := by
  let t : TStructure (DerivedCategory C) := DerivedCategory.TStructure.t
  letI := F.totalRightDerived_isTriangulated_of_isGrothendieckAbelian
  let T := (t.triangleLTGE b).obj ((t.truncGE a).obj K)
  let U := RF.mapTriangle.obj T
  have hU : U ∈ distTriang (DerivedCategory D) :=
    RF.map_distinguished T (t.triangleLTGE_distinguished b ((t.truncGE a).obj K))
  have hz : IsZero ((DerivedCategory.homologyFunctor D i).obj U.obj₁) :=
    F.isZero_totalRightDerived_truncationInterval_homology_of_gt d hF K a b i hi
  have hz₁ : IsZero ((DerivedCategory.homologyFunctor D (i+1)).obj U.obj₁) :=
    F.isZero_totalRightDerived_truncationInterval_homology_of_gt d hF K a b (i+1) (by omega)
  have hmono := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff U hU i).2
    (hz.eq_of_src _ _)
  have hepi := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff U hU i (i+1) rfl).2
    (hz₁.eq_of_tgt _ _)
  letI := hmono
  letI := hepi
  have hprojection : IsIso ((DerivedCategory.homologyFunctor D i).map
      (RF.map ((t.truncGEπ b).app ((t.truncGE a).obj K)))) :=
    isIso_of_mono_of_epi _
  letI := hprojection
  letI := t.isIso_truncGE_map_truncGEπ_app b a hab K
  rw [← t.natTransTruncGEOfLE_factor_through_double_truncation a b hab K]
  simp only [Functor.map_comp]
  infer_instance

end CategoryTheory.Functor
