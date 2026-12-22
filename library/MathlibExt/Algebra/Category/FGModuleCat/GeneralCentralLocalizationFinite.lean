/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationBasic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite generation of actual central module localizations

The images of an original generating family under the original linear
unit generate the actual localized module over the actual localized ring.
Every fraction is an inverse denominator acting on such a unit value.
Consequently a finite original module has finite actual localization.

The ring and module carrier universes remain independent. This is the
finite-module prerequisite in Weibel, II.Application 6.4.1, printed page 120.
-/

@[expose] public section

set_option autoImplicit false

namespace FGModuleCat

universe uR uM

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- An original generating family generates the actual localized module through its unit. -/
theorem generalCentralLocalization_span_unit_eq_top (G : Set M)
    (hG : Submodule.span R G = ⊤) :
    Submodule.span (GeneralCentralLocalizationRing S) (generalCentralLocalizationUnit S '' G) =
      (⊤ : Submodule (GeneralCentralLocalizationRing S) (GeneralCentralLocalization S M)) := by
  let Q : Submodule (GeneralCentralLocalizationRing S) (GeneralCentralLocalization S M) :=
    Submodule.span (GeneralCentralLocalizationRing S) (generalCentralLocalizationUnit S '' G)
  have hu (m : M) : generalCentralLocalizationUnit S m ∈ Q := by
    have hle : Submodule.span R G ≤
        (Q.restrictScalars R).comap (generalCentralLocalizationUnit S) := by
      apply Submodule.span_le.mpr
      intro n hn
      change generalCentralLocalizationUnit S n ∈ Q
      exact Submodule.subset_span ⟨n, hn, rfl⟩
    have hm : m ∈ Submodule.span R G := by
      rw [hG]
      exact Submodule.mem_top
    exact hle hm
  apply top_unique
  intro x _
  change x ∈ Q
  induction x using OreLocalization.ind with
  | _ m s =>
    obtain ⟨s, rfl⟩ := generalCentralLocalizationDenominatorMap_surjective S s
    change generalCentralLocalizationMk S m s ∈ Q
    rw [generalCentralLocalizationMk_as_smul_unit]
    exact Q.smul_mem _ (hu m)

/-- The original finite generators give finite generation over the actual localized ring. -/
theorem generalCentralLocalization_finite [Module.Finite R M] :
    Module.Finite (GeneralCentralLocalizationRing S) (GeneralCentralLocalization S M) := by
  obtain ⟨G, hfin, hG⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := M))
  apply Module.Finite.of_fg_top
  exact Submodule.fg_def.mpr
    ⟨generalCentralLocalizationUnit S '' G, hfin.image _,
      generalCentralLocalization_span_unit_eq_top S G hG⟩

/-- Finite original modules carry the earned finite instance on their actual localization. -/
instance generalCentralLocalizationModuleFinite [Module.Finite R M] :
    Module.Finite (GeneralCentralLocalizationRing S) (GeneralCentralLocalization S M) :=
  generalCentralLocalization_finite S

end FGModuleCat
