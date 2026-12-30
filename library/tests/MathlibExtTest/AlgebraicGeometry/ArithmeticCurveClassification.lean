/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.ArithmeticCurveClassification
import MathlibExt.AlgebraicGeometry.CurveVectorBundles
import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeIntegral
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.KrullDimension.PID

/-! # Tests for the classification of arithmetic model curves -/

open CategoryTheory TopologicalSpace AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries CurveVectorBundles
open ArithmeticModelHermitianMetrics ArithmeticModelCurveDegrees
open WantedExt.AlgebraicGeometry.HermitianModels

noncomputable section

section Classification

/-- `Spec ℤ` as a curve on itself. -/
private def integers : ModelCurve (Spec (.of ℤ)) where
  scheme := Spec (.of ℤ)
  inclusion := 𝟙 _
  proper := by
    rw [show integerMap (Spec (.of ℤ)) = 𝟙 _ from specZIsTerminal.hom_ext _ _]
    infer_instance
  dimension := (topologicalKrullDim_eq_krullDim _).symm.trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := ℤ)).trans
      (IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField))

-- `Spec ℤ` has no morphism to `Spec 𝔽_p`, so it is horizontal.
example : Horizontal integers := by
  refine (arithmeticCurveClassification integers _ (isLineBundle_structureModule _)).resolve_left ?_
  rintro ⟨p, hp, ⟨V⟩⟩
  let φ : ZMod p →+* ℤ := ((Scheme.ΓSpecIso (.of (ZMod p))).inv ≫ V.structureMap.appTop ≫
    (Scheme.ΓSpecIso (.of ℤ)).hom).hom
  have h := map_natCast φ p
  rw [ZMod.natCast_self, map_zero] at h
  exact hp.out.ne_zero (Int.natCast_eq_zero.mp h.symm)

variable {p : ℕ} [hp : Fact p.Prime] (W : WeierstrassCurve (ZMod p))

/-- A projective Weierstrass curve over `𝔽_p`, singular or not, as a curve on itself. -/
private def weierstrass : ModelCurve W.ProjectiveScheme where
  scheme := W.ProjectiveScheme
  inclusion := 𝟙 _
  noetherian :=
    { LocallyOfFiniteType.isLocallyNoetherian W.projectiveSchemeToSpec,
      (quasiCompact_iff_compactSpace W.projectiveSchemeToSpec).mp inferInstance with }
  proper := by
    rw [show integerMap W.ProjectiveScheme = W.projectiveSchemeToSpec ≫
      Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p))) from specZIsTerminal.hom_ext _ _]
    have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Int.castRingHom (ZMod p)))
      ZMod.intCast_surjective
    infer_instance
  dimension := (topologicalKrullDim_eq_krullDim _).symm.trans W.topologicalKrullDim_projectiveScheme

-- It is vertical, with residue characteristic `p`.
example : Nonempty (Vertical (weierstrass W) (structureModule _) p) := by
  have hp' : CharP Γ(W.ProjectiveScheme, ⊤) p := charP_of_injective_ringHom
    ((Scheme.ΓSpecIso (.of (ZMod p))).inv ≫ W.projectiveSchemeToSpec.appTop).hom.injective p
  rcases arithmeticCurveClassification (weierstrass W) _ (isLineBundle_structureModule _) with
    ⟨q, hq, ⟨V⟩⟩ | H
  · have hq' : CharP Γ(W.ProjectiveScheme, ⊤) q := charP_of_injective_ringHom
      ((Scheme.ΓSpecIso (.of (ZMod q))).inv ≫ V.structureMap.appTop).hom.injective q
    obtain rfl := CharP.eq _ hp' hq'
    exact ⟨V⟩
  · have : CharZero Γ(W.ProjectiveScheme, ⊤) := H.characteristic
    exact absurd (CharP.eq _ hp' (CharP.ofCharZero _)) hp.out.ne_zero

end Classification

section Weierstrass

universe u

variable {F : Type u} [Field F] (W : WeierstrassCurve F)

-- The auxiliary results on integral proper curves, over an arbitrary field. A projective
-- Weierstrass curve, singular or not, is covered by two affine opens whose intersection is a
-- principal open of both.
example : ∃ (U V : W.ProjectiveScheme.Opens) (t : Γ(W.ProjectiveScheme, U))
    (s : Γ(W.ProjectiveScheme, V)), IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
      W.ProjectiveScheme.basicOpen t = W.ProjectiveScheme.basicOpen s := by
  obtain ⟨U, V, t, s, hU, hV, hUV, ht, hs, -⟩ :=
    exists_affineCharts W.projectiveSchemeToSpec W.topologicalKrullDim_projectiveScheme
  exact ⟨U, V, t, s, hU, hV, hUV, ht.trans hs.symm⟩

-- An endomorphism of it is finite unless it contracts the curve to a closed point.
example (g : W.ProjectiveScheme ⟶ W.ProjectiveScheme)
    (hg : g ≫ W.projectiveSchemeToSpec = W.projectiveSchemeToSpec)
    (h : ¬ IsClosed {g (genericPoint W.ProjectiveScheme)}) : IsFinite g := by
  have : IsProper (g ≫ W.projectiveSchemeToSpec) := by
    rw [hg]
    infer_instance
  have : IsProper g := .of_comp g W.projectiveSchemeToSpec
  have : IsLocallyNoetherian W.ProjectiveScheme :=
    LocallyOfFiniteType.isLocallyNoetherian W.projectiveSchemeToSpec
  have : CompactSpace W.ProjectiveScheme :=
    (quasiCompact_iff_compactSpace W.projectiveSchemeToSpec).mp inferInstance
  have : IsNoetherian W.ProjectiveScheme := {}
  exact isFinite_of_isProper_of_topologicalKrullDim_le_one
    W.topologicalKrullDim_projectiveScheme.le g h

-- Its line bundles have finite-dimensional `H⁰` and `H¹`.
example (L : W.ProjectiveScheme.Modules) (hL : IsLineBundle L) :
    FiniteDimensional F (cohomology W.projectiveSchemeToSpec L 0) ∧
      FiniteDimensional F (cohomology W.projectiveSchemeToSpec L 1) := by
  have : IsProperCurve W.projectiveSchemeToSpec :=
    { topologicalKrullDim_eq_one := W.topologicalKrullDim_projectiveScheme }
  have hL := (isVectorBundle_one_iff L).mpr hL
  exact ⟨finiteDimensional_cohomology _ hL zero_le_one, finiteDimensional_cohomology _ hL le_rfl⟩

end Weierstrass
