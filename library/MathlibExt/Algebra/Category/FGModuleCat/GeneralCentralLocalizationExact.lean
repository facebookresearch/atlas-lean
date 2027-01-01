/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationMap
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of original central Ore module localization

The original localized maps preserve injections, surjections and exact
pairs over an associative unital ring. A fraction in the kernel has its
numerator killed by one actual central member after applying the original
map. Clear that member before using original exactness, and retain it in
the denominator of the actual lifted fraction.

This earns exactness of the actual module localization in the quotient
of Weibel, II.Application 6.4.1, printed page 120. No flatness, quotient
equivalence or denominator-clearing outcome is supplied as an input.
The module universes remain independent, and zero denominators are allowed.
-/

@[expose] public section

set_option autoImplicit false

namespace FGModuleCat

universe uR uM uN uP

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
variable {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]

/-- The actual localization of an original injection has zero kernel. -/
theorem generalCentralLocalizationMap_eq_zero_of_injective (f : M →ₗ[R] N)
    (hf : Function.Injective f) (x : GeneralCentralLocalization S M)
    (hx : generalCentralLocalizationMap S f x = 0) : x = 0 := by
  induction x using OreLocalization.ind with
  | _ m s =>
    obtain ⟨s, rfl⟩ := generalCentralLocalizationDenominatorMap_surjective S s
    change generalCentralLocalizationMap S f (generalCentralLocalizationMk S m s) = 0 at hx
    rw [generalCentralLocalizationMap_mk] at hx
    obtain ⟨t, ht⟩ := (generalCentralLocalizationMk_eq_zero_iff S (f m) s).mp hx
    have htm : (t.val : R) • m = 0 := by
      apply hf
      simpa only [map_smul, map_zero] using ht
    exact (generalCentralLocalizationMk_eq_zero_iff S m s).mpr ⟨t, htm⟩

/-- An original injection remains injective on the actual localized module carriers. -/
theorem generalCentralLocalizationMap_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective (generalCentralLocalizationMap S f) := by
  intro x y h
  have hz : generalCentralLocalizationMap S f (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (generalCentralLocalizationMap_eq_zero_of_injective S f hf _ hz)

/-- An original surjection lifts every actual localized fraction with its same denominator. -/
theorem generalCentralLocalizationMap_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Surjective (generalCentralLocalizationMap S f) := by
  intro x
  induction x using OreLocalization.ind with
  | _ n s =>
    obtain ⟨m, hm⟩ := hf n
    refine ⟨m /ₒ s, ?_⟩
    rw [generalCentralLocalizationMap_oreDiv, hm]

/-- The original central Ore localization preserves every actual exact pair of module maps. -/
theorem generalCentralLocalizationMap_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hfg : Function.Exact f g) :
    Function.Exact (generalCentralLocalizationMap S f) (generalCentralLocalizationMap S g) := by
  intro z
  constructor
  · intro hz
    induction z using OreLocalization.ind with
    | _ n s =>
      obtain ⟨s, rfl⟩ := generalCentralLocalizationDenominatorMap_surjective S s
      change generalCentralLocalizationMap S g (generalCentralLocalizationMk S n s) = 0 at hz
      rw [generalCentralLocalizationMap_mk] at hz
      obtain ⟨t, ht⟩ := (generalCentralLocalizationMk_eq_zero_iff S (g n) s).mp hz
      have hgn : g ((t.val : R) • n) = 0 := by
        simpa only [map_smul] using ht
      obtain ⟨m, hm⟩ := (hfg ((t.val : R) • n)).mp hgn
      refine ⟨generalCentralLocalizationMk S m (t * s), ?_⟩
      rw [generalCentralLocalizationMap_mk, hm]
      change ((t.val : R) • n) /ₒ generalCentralLocalizationDenominatorMap S (t * s) =
        n /ₒ generalCentralLocalizationDenominatorMap S s
      rw [map_mul]
      exact (OreLocalization.expand' n (generalCentralLocalizationDenominatorMap S s)
        (generalCentralLocalizationDenominatorMap S t)).symm
  · rintro ⟨x, rfl⟩
    induction x using OreLocalization.ind with
    | _ m s =>
      rw [generalCentralLocalizationMap_oreDiv, generalCentralLocalizationMap_oreDiv,
        hfg.apply_apply_eq_zero, OreLocalization.zero_oreDiv]

end FGModuleCat
