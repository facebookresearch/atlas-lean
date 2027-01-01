/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CoherentHigherGTheoryZariskiDescent

/-!
# Tests for Zariski descent of the coherent S-construction

Suppose that the restriction of sheaves of modules along open immersions is additive and exact and
preserves finite presentation. The tests apply Zariski descent, under this hypothesis, to the
spectrum of the integers, covered by the open subschemes where `2` and where `3` are invertible, and
to a Noetherian scheme covered by itself twice. Without this hypothesis, restriction along the open
immersion from the spectrum of the integers with `2` inverted satisfies the Artin–Rees condition for
coherent sheaves.
-/

open CategoryTheory Limits AlgebraicGeometry MathlibExt.AlgebraicGeometry.CoherentGTheory
open WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted

/-- The open subscheme of the spectrum of the integers where `n` is invertible. -/
abbrev inverted (n : ℤ) : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen n

/-- The source of an open immersion to a Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_openImmersion {X Y : Scheme.{0}} [IsNoetherian X] (f : Y ⟶ X)
    [IsOpenImmersion f] : IsNoetherian Y :=
  have := isLocallyNoetherian_of_isOpenImmersion f
  have := f.isOpenEmbedding.isInducing.noetherianSpace
  { }

/-- Every prime of the integers misses `2` or `3`. -/
theorem range_union_range_inverted :
    Set.range (inverted 2).ι ∪ Set.range (inverted 3).ι = Set.univ := by
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  refine Set.eq_univ_of_forall fun x => ?_
  by_contra h
  simp only [Set.mem_union, not_or] at h
  have h2 : (2 : ℤ) ∈ x.asIdeal := not_not.mp h.1
  have h3 : (3 : ℤ) ∈ x.asIdeal := not_not.mp h.2
  exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using x.asIdeal.sub_mem h3 h2))

/-- Suppose that restriction along open immersions is additive and exact and preserves finite
presentation. The realization of the S-construction of the coherent sheaves on the spectrum of the
integers has the homotopy type of the homotopy pullback of the realizations for the open subschemes
where `2` and where `3` are invertible, over that for their intersection. -/
example (hO : ∀ {Y V : Scheme.{0}} (k : V ⟶ Y) [IsOpenImmersion k],
      OpenRestrictionFinitePresentation k) :
    Nonempty (ContinuousMap.HomotopyEquiv (gSpace (Spec (.of ℤ)))
      (homotopyPullback
        (@openRestriction _ _ (pullback.fst (inverted 2).ι (inverted 3).ι) _ (hO _))
        (@openRestriction _ _ (pullback.snd (inverted 2).ι (inverted 3).ι) _ (hO _)))) := by
  have h₂ : IsNoetherian (inverted 2 : Scheme) := isNoetherian_of_openImmersion (inverted 2).ι
  have h₃ : IsNoetherian (inverted 3 : Scheme) := isNoetherian_of_openImmersion (inverted 3).ι
  have h₆ : IsNoetherian (pullback (inverted 2).ι (inverted 3).ι) :=
    isNoetherian_of_openImmersion (pullback.fst (inverted 2).ι (inverted 3).ι)
  obtain ⟨e, -⟩ := zariski_descent _ _ _ _ (inverted 2).ι (inverted 3).ι
    (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    range_union_range_inverted hO
  exact ⟨e⟩

/-- Under the same hypothesis, Zariski descent for a Noetherian scheme covered by itself twice. -/
example (X : Scheme.{0}) [IsNoetherian X]
    (hO : ∀ {Y V : Scheme.{0}} (k : V ⟶ Y) [IsOpenImmersion k],
      OpenRestrictionFinitePresentation k) :
    Nonempty (ContinuousMap.HomotopyEquiv (gSpace X)
      (homotopyPullback (@openRestriction X X (𝟙 X) _ (hO _))
        (@openRestriction X X (𝟙 X) _ (hO _)))) := by
  obtain ⟨e, -⟩ := zariski_descent X X X X (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) (IsPullback.of_horiz_isIso ⟨rfl⟩)
    (by simp) hO
  exact ⟨e⟩

/-- The spectrum of the integers with `2` inverted is an open subscheme of the spectrum of the
integers, and restriction to it satisfies the Artin–Rees condition for coherent sheaves. -/
example : MathlibExt.ArtinRees.IsArtinReesLocalization
    (fun F : (Spec (.of ℤ)).Modules => Scheme.Modules.ZeroOrFP F)
    (fun F : (Spec (.of (Localization.Away (2 : ℤ)))).Modules => Scheme.Modules.ZeroOrFP F)
    (Scheme.Modules.restrictFunctor
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ)))))) :=
  Scheme.Modules.isArtinReesLocalization_restrictFunctor_of_isOpenImmersion _
