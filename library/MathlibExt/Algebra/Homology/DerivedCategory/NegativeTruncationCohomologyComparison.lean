/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NegativeTruncationCohomologyLimit
public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedFiniteDimensionAmplitude

/-!
# The cohomology comparison with the negative truncation limit

For a left-exact additive functor of finite ordinary coefficient dimension, the
upper amplitude bound applies to the lower tail τ<−N K of an unbounded complex.
Its two adjacent cohomology groups vanish past the dimension threshold. The
truncation triangle then makes Hⁱ(RF K) → Hⁱ(RF τ≥−N K) invertible.

The canonical map to the cohomology tower limit has the truncation projection
as its composition with each limit projection. At a stable index, both this
composition and the limit projection are invertible.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The negative truncation projection is invertible on total derived cohomology
after the finite coefficient-dimension threshold. -/
theorem isIso_totalRightDerived_negativeTruncation_projection (d : ℕ)
    (hF : ∀ p : ℕ, d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ) (N : ℕ) (hN : (d : ℤ) - i ≤ (N : ℤ)) :
    IsIso ((DerivedCategory.homologyFunctor D i).map
      (RF.map ((DerivedCategory.TStructure.t.truncGEπ (-(N : ℤ))).app K))) := by
  letI : RF.IsTriangulated :=
    F.totalRightDerived_isTriangulated_of_isGrothendieckAbelian
  let T₀ := (DerivedCategory.TStructure.t.triangleLTGE (-(N : ℤ))).obj K
  let T := RF.mapTriangle.obj T₀
  have hT : T ∈ distTriang _ := RF.map_distinguished T₀
    (DerivedCategory.TStructure.t.triangleLTGE_distinguished (-(N : ℤ)) K)
  have hz₀ : IsZero ((DerivedCategory.homologyFunctor D i).obj T.obj₁) := by
    change IsZero ((DerivedCategory.homologyFunctor D i).obj
      (RF.obj ((DerivedCategory.TStructure.t.truncLT (-(N : ℤ))).obj K)))
    exact F.isZero_totalRightDerived_homology_of_unbounded_coefficient_bound
      d hF _ (-(N : ℤ) - 1) i (by omega)
  have hz₁ : IsZero ((DerivedCategory.homologyFunctor D (i + 1)).obj T.obj₁) := by
    change IsZero ((DerivedCategory.homologyFunctor D (i + 1)).obj
      (RF.obj ((DerivedCategory.TStructure.t.truncLT (-(N : ℤ))).obj K)))
    exact F.isZero_totalRightDerived_homology_of_unbounded_coefficient_bound
      d hF _ (-(N : ℤ) - 1) (i + 1) (by omega)
  haveI : Mono ((DerivedCategory.homologyFunctor D i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT i).mpr
      (hz₀.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor D i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).mpr
      (hz₁.eq_of_tgt _ _)
  change IsIso ((DerivedCategory.homologyFunctor D i).map T.mor₂)
  exact isIso_of_mono_of_epi _

/-- The canonical cohomology map to the truncation tower limit is invertible
under the primitive coefficient-dimension bound. -/
theorem isIso_cohomologyToNegativeTruncationLimit (d : ℕ)
    (hF : ∀ p : ℕ, d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ)
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)] :
    IsIso (F.cohomologyToNegativeTruncationLimit i K) := by
  let N : ℕ := ((d : ℤ) - i).toNat
  have hN : (d : ℤ) - i ≤ (N : ℤ) := by dsimp [N]; omega
  haveI : IsIso (limit.π ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)
      (Opposite.op N)) :=
    F.isIso_totalRightDerivedNegativeTruncationHomology_limit_projection d hF K i N hN
  haveI : IsIso ((DerivedCategory.homologyFunctor D i).map
      (RF.map ((DerivedCategory.TStructure.t.truncGEπ (-(N : ℤ))).app K))) :=
    F.isIso_totalRightDerived_negativeTruncation_projection d hF K i N hN
  exact IsIso.of_isIso_fac_right
    (F.cohomologyToNegativeTruncationLimit_projection i K (Opposite.op N))

/-- The natural cohomology comparison is an isomorphism for finite coefficient dimension. -/
def cohomologyNegativeTruncationLimitIso (d : ℕ)
    (hF : ∀ p : ℕ, d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ)
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)] :
    (DerivedCategory.homologyFunctor D i).obj (RF.obj K) ≅
      limit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K) := by
  letI := F.isIso_cohomologyToNegativeTruncationLimit d hF K i
  exact asIso (F.cohomologyToNegativeTruncationLimit i K)

/-- The isomorphism retains the truncation comparison as its forward morphism. -/
theorem cohomologyNegativeTruncationLimitIso_hom (d : ℕ)
    (hF : ∀ p : ℕ, d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ)
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)] :
    (F.cohomologyNegativeTruncationLimitIso d hF K i).hom =
      F.cohomologyToNegativeTruncationLimit i K := rfl

end CategoryTheory.Functor
