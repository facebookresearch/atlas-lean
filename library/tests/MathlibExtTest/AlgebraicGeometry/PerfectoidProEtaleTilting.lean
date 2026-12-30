/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidProEtaleTilting

/-!
# Tests for the tilting of étale and pro-étale maps

The identity of every affine untilt is finite étale, étale and pro-étale, so the tilting theorems
apply to it. The tilting functors between small étale and pro-étale sites need no hypothesis.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.PerfectoidProEtaleTilting

open CategoryTheory
open MathlibExt.RingTheory.CompleteHuberPairModels MathlibExt.AlgebraicGeometry
open AffineUntiltingGeometry PerfectoidRationalTilting PerfectoidUntiltingSites
open PerfectoidFiniteEtaleTilting WantedExt.AlgebraicGeometry.PerfectoidGlobalTilting

variable {p : ℕ} [Fact p.Prime]

private theorem spa_id (P : AffineUntilting p) (x : P.pair.toHuberPair.Space) :
    (𝟙 P : P ⟶ P).original.spa x = x := rfl

/-- The rational subset with numerator and denominator `1` is the whole spectrum. -/
private theorem univ_eq (P : AffineUntilting p) : (Set.univ : Set P.pair.toHuberPair.Space) =
    {v | ¬ v.1.relation.vle 1 0 ∧ ∀ a ∈ ({1} : Finset P.pair.ring), v.1.relation.vle a 1} := by
  ext v
  refine ⟨fun _ ↦ ⟨v.1.relation.not_vle_one_zero, fun a ha ↦ ?_⟩, fun _ ↦ Set.mem_univ v⟩
  rw [Finset.mem_singleton.mp ha]
  exact (v.1.relation.vle_total 1 1).elim id id

/-- An affine untilt as a rational localization of itself. -/
private def wholeSpace (P : AffineUntilting p) : OriginalRationalModel p P where
  numerators := {1}
  denominator := 1
  open_ideal := by
    rw [Finset.coe_singleton, Ideal.span_singleton_one]
    exact isOpen_univ
  affine := P
  map := 𝟙 P
  fractions := ⟨1, (map_one _).symm, fun t ht ↦ by
    rw [Finset.mem_singleton.mp ht, map_one, inv_one, Units.val_one, one_mul]
    exact P.pair.plus.one_mem⟩
  universal _ f _ := ⟨f, RingHom.comp_id _, fun g hg ↦ RingMap.ext _ _ hg⟩
  point := (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (univ_eq P))
  point_normalized _ := rfl

private theorem isFiniteEtale_id (P : AffineUntilting p) : IsFiniteEtale p (𝟙 P) := by
  refine ⟨RingHom.Finite.id _, ?_, fun s ↦
    ⟨fun hs ↦ ⟨Polynomial.X - Polynomial.C ⟨s, hs⟩, Polynomial.monic_X_sub_C _, ?_⟩,
      Internal.mem_plus_of_isIntegralElem (𝟙 P : P ⟶ P).original⟩⟩
  · exact (inferInstance : Algebra.Etale P.pair.ring P.pair.ring)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact sub_self s

private theorem isEtale_id (P : AffineUntilting p) : IsEtale p (𝟙 P) := fun x ↦ ⟨{
  source := wholeSpace P
  point := ⟨x, rfl⟩
  target := wholeSpace P
  cover := P
  coverMap := 𝟙 P
  finite_etale := isFiniteEtale_id P
  opening := wholeSpace P
  identification := Iso.refl P
  square := rfl }⟩

private theorem isProEtale_id (P : AffineUntilting p) : IsProEtale p (𝟙 P) := fun x ↦ ⟨{
  source := wholeSpace P
  point := ⟨x, rfl⟩
  target := wholeSpace P
  map := 𝟙 P
  square := rfl
  presentation := {
    index := PUnit
    diagram := (Functor.const PUnit).obj P
    base := 𝟙 _
    etale := fun _ ↦ isEtale_id P
    cone := 𝟙 _
    triangle := fun _ ↦ rfl
    point :=
      { toFun := fun y ↦ ⟨fun _ ↦ y, fun _ ↦ rfl⟩
        invFun := fun y ↦ y.1 PUnit.unit
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := (continuous_apply PUnit.unit).comp continuous_subtype_val }
    point_normalized := fun _ _ ↦ rfl
    ring_universal := fun _ g _ ↦ ⟨g PUnit.unit, fun _ ↦ RingHom.comp_id _, fun _ hh ↦
      RingMap.ext _ _ (hh PUnit.unit)⟩ } }⟩

example (P : AffineUntilting p) : PerfectoidLocalModels.IsFiniteEtale
    (P := P.tilt.pair.toHuberPair) (Q := P.tilt.pair.toHuberPair) (𝟙 P.tilt.pair) :=
  isFiniteEtale_tilted (𝟙 P) (isFiniteEtale_id P)

example (P : AffineUntilting p) : PerfectoidLocalModels.IsEtale p (𝟙 P.tilt.pair) :=
  tiltingPreservesEtale p (𝟙 P) (isEtale_id P)

example (P : AffineUntilting p) : PerfectoidLocalModels.IsProEtale p (𝟙 P.tilt.pair) :=
  tiltingPreservesProEtale p (𝟙 P) (isProEtale_id P)

/-- The tilting functor between small étale sites. -/
example (K : AffineUntilting p) : EtaleSite p K ⥤ TiltEtaleSite p K :=
  etaleTilting p K (fun T h => tiltingPreservesEtale p T.hom h)

/-- The tilting functor between small pro-étale sites. -/
example (K : AffineUntilting p) : ProEtaleSite p K ⥤ TiltProEtaleSite p K :=
  proEtaleTilting p K (fun T h => tiltingPreservesProEtale p T.hom h)

end MathlibExtTest.AlgebraicGeometry.PerfectoidProEtaleTilting
