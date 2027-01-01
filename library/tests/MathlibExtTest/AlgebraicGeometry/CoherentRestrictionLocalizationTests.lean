/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CoherentRestrictionLocalization

/-!
# Tests for the restriction of coherent sheaves to an open subscheme

On the spectrum of the integers, the restriction to the open subscheme where `2` is invertible
satisfies `IsArtinReesLocalization` for coherent sheaves, and every coherent sheaf on this open
subscheme extends. Restriction to the whole scheme kills only the zero sheaves, and restriction to
the empty subscheme kills all coherent sheaves.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MathlibExt.ArtinRees

universe u

/-- The open subscheme of the spectrum of the integers where `2` is invertible. -/
abbrev invertTwo : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (2 : ℤ)

/-- The restriction to the open subscheme where `2` is invertible satisfies
`IsArtinReesLocalization` for the sheaves which are zero or finitely presented. -/
example : IsArtinReesLocalization (fun F : (Spec (.of ℤ)).Modules => ZeroOrFP F)
    (fun F : (invertTwo : Scheme).Modules => ZeroOrFP F) (restrictFunctor invertTwo.ι) :=
  isArtinReesLocalization_restrictFunctor invertTwo

/-- Coherent sheaves extend from the open subscheme where `2` is invertible. -/
example (V : (invertTwo : Scheme).Modules) (hV : SheafOfModules.IsFinitePresentation V) :
    ∃ A : (Spec (.of ℤ)).Modules, ZeroOrFP A ∧ Nonempty ((restrictFunctor invertTwo.ι).obj A ≅ V) :=
  exists_extension invertTwo V (.inr hV)

variable (X : Scheme.{u}) (F : X.Modules)

/-- Restriction to the whole scheme kills only the zero sheaves. -/
example : killed (fun F : X.Modules => ZeroOrFP F) (restrictFunctor (⊤ : X.Opens).ι) F ↔ IsZero F :=
  ⟨fun h => h.elim id fun h =>
    isZero_of_sections F fun O => subsingleton_sections_of_le h.2 O le_top, .inl⟩

/-- Restriction to the empty subscheme kills all coherent sheaves. -/
example (hF : ZeroOrFP F) :
    killed (fun F : X.Modules => ZeroOrFP F) (restrictFunctor (⊥ : X.Opens).ι) F := by
  refine .inr ⟨hF, isZero_of_sections _ fun O => ?_⟩
  have h : IsEmpty ((⊥ : X.Opens) : Scheme) := ⟨fun x => x.2⟩
  obtain rfl : O = ⊥ := TopologicalSpace.Opens.ext (Set.eq_empty_of_isEmpty _)
  exact AddCommGrpCat.subsingleton_of_isZero
    (TopCat.Sheaf.isTerminalOfEmpty ⟨_, ((restrictFunctor (⊥ : X.Opens).ι).obj F).isSheaf⟩).isZero
