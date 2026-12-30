/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.TransferComponentHeight

open CategoryTheory CategoryTheory.Limits

example {R S T : CommRingCat.{0}} [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    (f : R ⟶ S) (g : R ⟶ T) (hf : Function.Injective f.hom)
    (hi : f.hom.IsIntegral) (hg : Function.Surjective g.hom) :
    GeneralizingMap (PrimeSpectrum.comap (pushout.inr f g).hom) :=
  CommRingCat.generalizingMap_pushout_of_integral (.of_hasPushout f g)
    hf hi (RingHom.FiniteType.of_surjective _ hg)

example {R S T D : CommRingCat.{0}} [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    {f : R ⟶ S} {g : R ⟶ T} {i : S ⟶ D} {j : T ⟶ D} (H : IsPushout f g i j)
    (hf : Function.Injective f.hom) (hi : f.hom.IsIntegral) (hg : g.hom.FiniteType)
    (Q : PrimeSpectrum D) (p : PrimeSpectrum T) (hp : p ≤ PrimeSpectrum.comap j.hom Q) :
    ∃ P ≤ Q, PrimeSpectrum.comap j.hom P = p := by
  obtain ⟨P, hP, he⟩ := CommRingCat.generalizingMap_pushout_of_integral H hf hi hg
    ((PrimeSpectrum.le_iff_specializes _ _).mp hp)
  exact ⟨P, (PrimeSpectrum.le_iff_specializes _ _).mpr hP, he⟩
