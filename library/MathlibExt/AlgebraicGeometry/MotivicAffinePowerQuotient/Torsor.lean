/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerQuotientModels
public import MathlibExt.AlgebraicGeometry.ProperDescent
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Finiteness and étaleness of a finite constant-group torsor

For a group torsor, the action graph is the kernel pair of its projection. For a smooth
free quotient by a finite étale constant group over a field, the projection is finite étale.
-/

@[expose] public noncomputable section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GroupTorsorGeometry MotivicFinitePermutationModels
open scoped MonObj

universe u

namespace MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient

variable {S : Scheme.{u}} {G B : Over S} [GrpObj G]

/-- The torsor action graph is the kernel pair of the torsor projection. -/
theorem torsorSquare (p : Torsor G B) : IsPullback (snd G p.total).left
    γ[G,p.total].left p.projection.left p.projection.left := by
  let f := relation G γ[G,p.total] p.projection p.invariant
  exact IsPullback.of_iso_pullback ⟨(congrArg Over.Hom.left p.invariant).symm⟩
    (asIso f) (pullback.lift_fst ..) (pullback.lift_snd ..)

variable {k H : Type} [Field k] [Group H] [C : ConstantGroupGeometry (k := k) (H := H)]

/-- The torsor projection in a smooth free quotient is quasi-compact. -/
theorem torsorProjection_quasiCompact (U : FreeQuotient (k := k) (H := H)) :
    QuasiCompact U.torsor.projection.left := by
  have e : U.totalIso.inv ≫ U.projection = U.torsor.projection := by
    simp [FreeQuotient.projection]
  rw [← e, Over.comp_left]
  infer_instance

private theorem geomProp (U : FreeQuotient (k := k) (H := H)) (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (h : P (constantScheme (k := k) (H := H)).hom) : P U.projection.left := by
  let G := constantScheme (k := k) (H := H)
  let p := U.torsor.projection.left
  have hp : P p := MorphismProperty.of_isPullback_of_descendsAlong (torsorSquare U.torsor)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨U.torsor.surjective, U.torsor.flat⟩, torsorProjection_quasiCompact U⟩
    (show P (pullback.snd G.hom U.torsor.total.hom) from MorphismProperty.pullback_snd _ _ h)
  change P (U.totalIso.hom.left ≫ p)
  rwa [P.cancel_left_of_respectsIso]

/-- The projection of a smooth free quotient by a finite étale constant group is finite étale. -/
theorem finiteEtale (U : FreeQuotient (k := k) (H := H)) :
    IsFinite U.projection.left ∧ Etale U.projection.left := by
  have hproper : IsProper U.projection.left := geomProp U _ (inferInstanceAs
    (IsProper (constantScheme (k := k) (H := H)).hom))
  have het : Etale U.projection.left := geomProp U _ C.etale
  refine ⟨?_, het⟩
  let G := constantScheme (k := k) (H := H)
  let p := U.torsor.projection.left
  let f := (snd G U.torsor.total).left
  have hf : IsFinite f := inferInstanceAs (IsFinite (pullback.snd G.hom U.torsor.total.hom))
  have hsmall : LocallyQuasiFinite p := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    obtain ⟨x, rfl⟩ := U.torsor.surjective.surj y
    rw [← Set.image_singleton, ← Scheme.image_preimage_eq_of_isPullback (torsorSquare U.torsor)]
    exact (f.finite_preimage_singleton x).image _
  have hq : LocallyQuasiFinite U.projection.left :=
    inferInstanceAs (LocallyQuasiFinite (U.totalIso.hom.left ≫ p))
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
