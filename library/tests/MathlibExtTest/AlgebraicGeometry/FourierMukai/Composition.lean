/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.FourierMukai.Composition

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FourierMukai

universe u

attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}]

-- Base change applies to the chosen pullback along an open immersion, with no assumption that the
-- complexes are bounded.
noncomputable example {T V V' : Scheme.{u}} (p : T ⟶ V) (v : V' ⟶ V) [QuasiCompact p]
    [QuasiSeparated p] [IsOpenImmersion v] :
    (quasicoherent T).ι ⋙ derivedPushforward p ⋙ derivedPullback v ≅
      (quasicoherent T).ι ⋙ derivedPullback (pullback.fst p v) ⋙
        derivedPushforward (pullback.snd p v) :=
  derivedBaseChangeIso (IsPullback.of_hasPullback p v)

variable [HasDerivedTensors.{u}]

-- The projection formula applies to flat affine morphisms.
example {T V : Scheme.{u}} (p : T ⟶ V) [Flat p] [IsAffineHom p] (K : D V)
    (hK : quasicoherent V K) (M : D T) (hM : quasicoherent T M) :
    Nonempty ((tensorRightDerived V K).obj ((derivedPushforward p).obj M) ≅
      (derivedPushforward p).obj ((tensorRightDerived T ((derivedPullback p).obj K)).obj M)) :=
  ⟨(derivedProjectionFormulaIso p K hK).app ⟨M, hM⟩⟩

-- On a single complex with quasi-coherent cohomology, for affine schemes flat over an affine base.
example {R A B C : CommRingCat.{u}} (a : R ⟶ A) (b : R ⟶ B) (c : R ⟶ C) (ha : a.hom.Flat)
    (hb : b.hom.Flat) (hc : c.hom.Flat) (K : D (pullback (Spec.map a) (Spec.map b)))
    (K' : D (pullback (Spec.map b) (Spec.map c))) (hK : quasicoherent _ K)
    (hK' : quasicoherent _ K') (M : D (Spec A)) (hM : quasicoherent _ M) :
    Nonempty ((fourierMukai (Spec.map b) (Spec.map c) K').obj
        ((fourierMukai (Spec.map a) (Spec.map b) K).obj M) ≅
      (fourierMukai (Spec.map a) (Spec.map c)
        (convolution (Spec.map a) (Spec.map b) (Spec.map c) K K')).obj M) := by
  have := Flat.SpecMap_iff.2 ha
  have := Flat.SpecMap_iff.2 hb
  have := Flat.SpecMap_iff.2 hc
  obtain ⟨e⟩ := WantedExt.AlgebraicGeometry.FourierMukaiWanted.fourierMukai_comp_of_flat
    (Spec.map a) (Spec.map b) (Spec.map c) K K' hK hK'
  exact ⟨e.app ⟨M, hM⟩⟩
