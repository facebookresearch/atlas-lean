/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationExact
public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationFinite
public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationRestrictEquivalence

/-!
# Actual finite-span descent of central-localized modules

Take the original R-span of an original generating family of an actual
localized-ring module. Localize its original subtype inclusion by the
native universal lift. The map is injective by the original localized
subtype injection and the earned restriction equivalence. Its range
contains every original generator, so it is surjective.

For a finite target module this constructs a finite original R-module
whose actual native localization is the original target module. The
source submodule retains the target carrier universe; native localization
has the ring/module maximum universe. The full categorical quotient uses
the separate containing-world bookkeeping.

Source: Weibel, II.Application 6.4.1, printed page 120.
-/

@[expose] public section

set_option autoImplicit false

namespace FGModuleCat

universe uR uN

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
variable {N : Type uN} [AddCommGroup N] [Module (GeneralCentralLocalizationRing S) N]

/-- The actual localization of the original span inclusion, evaluated in its original target. -/
def generalCentralLocalizationSpanLift (G : Set N) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    GeneralCentralLocalization S (Submodule.span R G) →ₗ[GeneralCentralLocalizationRing S] N := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  exact generalCentralLocalizationLift S (Submodule.span R G).subtype

/-- The actual evaluated span inclusion retains every original source unit value. -/
theorem generalCentralLocalizationSpanLift_unit (G : Set N) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ m : Submodule.span R G,
      generalCentralLocalizationSpanLift S G (generalCentralLocalizationUnit S m) = (m : N) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro m
  exact generalCentralLocalizationLift_unit S (Submodule.span R G).subtype m

/-- The evaluated map uses the original localized subtype and restriction equivalence. -/
theorem generalCentralLocalizationSpanLift_comp (G : Set N) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    generalCentralLocalizationSpanLift S G =
      (generalCentralLocalizationRestrictEquiv S).toLinearMap.comp
        (generalCentralLocalizationMap S (Submodule.span R G).subtype) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  symm
  apply generalCentralLocalizationLift_unique S
  intro m
  rw [LinearMap.comp_apply, generalCentralLocalizationMap_unit]
  exact generalCentralLocalizationRestrictEquiv_unit S (m : N)

/-- The original evaluated span inclusion is injective on the actual native carrier. -/
theorem generalCentralLocalizationSpanLift_injective (G : Set N) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    Function.Injective (generalCentralLocalizationSpanLift S G) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro x y h
  rw [generalCentralLocalizationSpanLift_comp] at h
  have hLocal : generalCentralLocalizationMap S (Submodule.span R G).subtype x =
      generalCentralLocalizationMap S (Submodule.span R G).subtype y :=
    (generalCentralLocalizationRestrictEquiv S).injective h
  exact generalCentralLocalizationMap_injective S (Submodule.span R G).subtype
    Subtype.val_injective hLocal

/-- Original target generators give surjectivity of the same evaluated span inclusion. -/
theorem generalCentralLocalizationSpanLift_surjective (G : Set N)
    (hG : Submodule.span (GeneralCentralLocalizationRing S) G = ⊤) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    Function.Surjective (generalCentralLocalizationSpanLift S G) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hG]
  apply Submodule.span_le.mpr
  intro n hn
  refine ⟨generalCentralLocalizationUnit S
    (⟨n, Submodule.subset_span hn⟩ : Submodule.span R G), ?_⟩
  exact generalCentralLocalizationSpanLift_unit S G ⟨n, Submodule.subset_span hn⟩

/-- The actual original span inclusion yields its earned localized linear equivalence. -/
noncomputable def generalCentralLocalizationSpanEquiv (G : Set N)
    (hG : Submodule.span (GeneralCentralLocalizationRing S) G = ⊤) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    GeneralCentralLocalization S (Submodule.span R G) ≃ₗ[GeneralCentralLocalizationRing S] N := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  exact LinearEquiv.ofBijective (generalCentralLocalizationSpanLift S G)
    ⟨generalCentralLocalizationSpanLift_injective S G,
      generalCentralLocalizationSpanLift_surjective S G hG⟩

/-- The whole equivalence forward is the original evaluated subtype-localization map. -/
theorem generalCentralLocalizationSpanEquiv_apply (G : Set N)
    (hG : Submodule.span (GeneralCentralLocalizationRing S) G = ⊤) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ x : GeneralCentralLocalization S (Submodule.span R G),
      generalCentralLocalizationSpanEquiv S G hG x = generalCentralLocalizationSpanLift S G x := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro x
  rfl

/-- Every source fraction is evaluated using its original numerator and native denominator unit. -/
theorem generalCentralLocalizationSpanEquiv_oreDiv (G : Set N)
    (hG : Submodule.span (GeneralCentralLocalizationRing S) G = ⊤) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (m : Submodule.span R G) (s : generalCentralLocalizationDenominators S),
      generalCentralLocalizationSpanEquiv S G hG (m /ₒ s) =
        (OreLocalization.numeratorUnit s)⁻¹ • (m : N) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro m s
  rw [generalCentralLocalizationSpanEquiv_apply]
  exact generalCentralLocalizationLift_oreDiv_unit S (Submodule.span R G).subtype m s

/-- Every original finite localized-ring module descends to an actual finite R-submodule. -/
theorem generalCentralLocalization_exists_finite_span
    [Module.Finite (GeneralCentralLocalizationRing S) N] :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∃ P : Submodule R N, Module.Finite R P ∧
      Nonempty (GeneralCentralLocalization S P ≃ₗ[GeneralCentralLocalizationRing S] N) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  obtain ⟨G, hfin, hG⟩ := Submodule.fg_def.mp
    (Module.Finite.fg_top (R := GeneralCentralLocalizationRing S) (M := N))
  exact ⟨Submodule.span R G, Module.Finite.span_of_finite R hfin,
    ⟨generalCentralLocalizationSpanEquiv S G hG⟩⟩

end FGModuleCat
