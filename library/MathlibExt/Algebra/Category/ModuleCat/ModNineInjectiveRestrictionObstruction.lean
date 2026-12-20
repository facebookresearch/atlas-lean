/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Injective objects after restriction from integers modulo nine

Every restricted module is killed by the integer nine. A nonzero element therefore
defines a map from the domain of multiplication by nine that has no extension across
that monomorphism. The restricted module cannot be injective over the integers.

An injective presentation of the nonzero residue module gives an injective module
whose restriction is not injective. Consequently the scalar-restriction functor
has no left adjoint that preserves monomorphisms, and its extension-of-scalars
left adjoint fails that preservation condition.
-/

@[expose] public noncomputable section

namespace ModuleCat.ModNineInjectiveRestriction

open CategoryTheory

local notation "A" => ZMod 9
local notation "ρ" => ModuleCat.restrictScalars.{0} (Int.castRingHom A)

/-- Every restricted residue-module element is annihilated by the integer nine. -/
theorem nine_smul_restricted (M : ModuleCat.{0} A) (x : ρ.obj M) :
    (9 : ℤ) • x = 0 := by
  change (ρ.obj M).smul (9 : ℤ) x = 0
  rw [ModuleCat.smul_restrictScalars]
  have h9 : Int.castRingHom A (9 : ℤ) = 0 := by
    change (9 : A) = 0
    decide
  change (Int.castRingHom A (9 : ℤ)) • x = 0
  rw [h9, zero_smul]

/-- A nonzero residue-module element obstructs extension across multiplication by nine.

The given map sends one to `x`; a factorization through multiplication by nine
would have to send nine to this nonzero element.
-/
theorem no_extension_across_nine (M : ModuleCat.{0} A) (x : ρ.obj M) (hx : x ≠ 0) :
    ¬ ∃ g : ModuleCat.of ℤ ℤ ⟶ ρ.obj M,
      ModuleCat.ofHom (LinearMap.mulLeft ℤ (9 : ℤ)) ≫ g =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ρ.obj M) x) := by
  rintro ⟨g, hg⟩
  have hvalue := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ρ.obj M => f (1 : ℤ)) hg
  have h9 : g (9 : ℤ) = x := by
    simpa [ModuleCat.comp_apply] using hvalue
  have hlinear : g (9 : ℤ) = (9 : ℤ) • g (1 : ℤ) := by
    simpa only [zsmul_eq_mul, mul_one] using g.hom.map_smul (9 : ℤ) (1 : ℤ)
  exact hx (h9.symm.trans (hlinear.trans (nine_smul_restricted M (g (1 : ℤ)))))

/-- A nonzero residue module cannot become an injective integer module under restriction. -/
theorem not_injective_restricted (M : ModuleCat.{0} A) (x : ρ.obj M) (hx : x ≠ 0) :
    ¬ Injective (ρ.obj M) := by
  intro h
  letI : Injective (ρ.obj M) := h
  let e : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom (LinearMap.mulLeft ℤ (9 : ℤ))
  let f : ModuleCat.of ℤ ℤ ⟶ ρ.obj M :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ρ.obj M) x)
  haveI : Mono e := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    change (9 : ℤ) * a = 9 * b at hab
    exact mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0) hab
  obtain ⟨g, hg⟩ := Injective.factors f e
  exact no_extension_across_nine M x hx ⟨g, hg⟩

/-- The scalar-restriction functor fails to preserve injective objects.

The witness is an injective object under the free residue module, with a nonzero
element supplied by its monomorphic presentation map.
-/
theorem exists_injective_with_noninjective_restriction :
    ∃ M : ModuleCat.{0} A, Injective M ∧ ¬ Injective (ρ.obj M) := by
  let X := ModuleCat.of A A
  let M := Injective.under X
  let i : X ⟶ M := Injective.ι X
  let x : ρ.obj M := i (1 : A)
  have hx : x ≠ 0 := by
    intro h
    have hi := (ModuleCat.mono_iff_injective i).mp (inferInstance : Mono i)
    have he : i (1 : A) = i (0 : A) := by
      simpa only [x, map_zero] using h
    have h10 : (1 : A) = 0 := hi he
    exact (by decide : (1 : A) ≠ 0) h10
  exact ⟨M, inferInstance, not_injective_restricted M x hx⟩

/-- No left adjoint to this restriction functor can preserve monomorphisms. -/
theorem no_mono_preserving_left_adjoint :
    ¬ ∃ L : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} A,
      L.PreservesMonomorphisms ∧ Nonempty (L ⊣ ρ) := by
  rintro ⟨L, hL, ⟨h⟩⟩
  letI : L.PreservesMonomorphisms := hL
  obtain ⟨M, hM, hn⟩ := exists_injective_with_noninjective_restriction
  exact hn (h.map_injective M hM)

/-- Extension of scalars from integers to integers modulo nine fails to preserve monos. -/
theorem extendScalars_not_preservesMonomorphisms :
    ¬ (ModuleCat.extendScalars.{0} (Int.castRingHom A)).PreservesMonomorphisms := by
  intro h
  exact no_mono_preserving_left_adjoint
    ⟨ModuleCat.extendScalars.{0} (Int.castRingHom A), h,
      ⟨ModuleCat.extendRestrictScalarsAdj (Int.castRingHom A)⟩⟩

end ModuleCat.ModNineInjectiveRestriction
