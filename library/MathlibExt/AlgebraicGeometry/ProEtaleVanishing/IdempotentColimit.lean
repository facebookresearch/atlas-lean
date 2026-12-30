/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.IdempotentNbhd
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Quotients as colimits over idempotent neighbourhoods

Let `φ : B → C` be a surjective ring homomorphism whose kernel is killed by idempotents that `φ`
sends to `1`. Then `C` is the filtered colimit of the localizations `B[1/c]` at these idempotents.
This applies to the local ring `B_𝔪` of an integral algebra `B` over a henselian local ring.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C)

-- The idempotents sent to `1`, ordered by divisibility: `c ≤ c'` when `c' * c = c'`.
abbrev IdemNbhd : Type u := {c : B // IsIdempotentElem c ∧ φ c = 1}

namespace IdemNbhd

variable {φ}

scoped instance instPreorderIdemNbhd : Preorder (IdemNbhd φ) where
  le c c' := c'.1 * c.1 = c'.1
  le_refl c := c.2.1.eq
  le_trans c c' c'' h₁ h₂ := by
    rw [← h₂, mul_assoc]
    change c''.1 * (c'.1 * c.1) = c''.1 * c'.1
    rw [h₁]

-- The product of two idempotent neighbourhoods.
def mul (c c' : IdemNbhd φ) : IdemNbhd φ :=
  ⟨c.1 * c'.1, c.2.1.mul c'.2.1, by rw [map_mul, c.2.2, c'.2.2, one_mul]⟩

theorem le_mul_left (c c' : IdemNbhd φ) : c ≤ mul c c' := by
  change c.1 * c'.1 * c.1 = c.1 * c'.1
  rw [mul_comm c.1 c'.1, mul_assoc, c.2.1.eq]

theorem le_mul_right (c c' : IdemNbhd φ) : c' ≤ mul c c' := by
  change c.1 * c'.1 * c'.1 = c.1 * c'.1
  rw [mul_assoc, c'.2.1.eq]

scoped instance instIsDirectedIdemNbhd : IsDirected (IdemNbhd φ) (· ≤ ·) :=
  ⟨fun c c' ↦ ⟨mul c c', le_mul_left c c', le_mul_right c c'⟩⟩

-- The neighbourhood `1`.
def one : IdemNbhd φ :=
  ⟨1, IsIdempotentElem.one, map_one φ⟩

scoped instance instNonemptyIdemNbhd : Nonempty (IdemNbhd φ) := ⟨one⟩

theorem one_le (c : IdemNbhd φ) : one ≤ c := by
  change c.1 * 1 = c.1
  rw [mul_one]

-- An idempotent becomes `1` after inverting a smaller idempotent.
theorem algebraMap_eq_one_of_le {c c' : IdemNbhd φ} (h : c ≤ c') :
    algebraMap B (Localization.Away c'.1) c.1 = 1 := by
  have hu : IsUnit (algebraMap B (Localization.Away c'.1) c'.1) :=
    IsLocalization.Away.algebraMap_isUnit c'.1
  have h1 : algebraMap B (Localization.Away c'.1) c'.1 * algebraMap B _ c.1 =
      algebraMap B (Localization.Away c'.1) c'.1 * 1 := by
    rw [← map_mul, mul_one]
    exact congrArg _ h
  rwa [hu.mul_right_inj] at h1

theorem isUnit_of_le {c c' : IdemNbhd φ} (h : c ≤ c') :
    IsUnit (algebraMap B (Localization.Away c'.1) c.1) := by
  rw [algebraMap_eq_one_of_le h]
  exact isUnit_one

theorem isUnit_map (c : IdemNbhd φ) : IsUnit (φ c.1) := by
  rw [c.2.2]
  exact isUnit_one

theorem ringHom_ext {c : IdemNbhd φ} {P : Type*} [CommRing P] {f g : Localization.Away c.1 →+* P}
    (h : ∀ b : B, f (algebraMap B _ b) = g (algebraMap B _ b)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers c.1) (RingHom.ext h)

-- The transition maps.
noncomputable def trans {c c' : IdemNbhd φ} (h : c ≤ c') :
    Localization.Away c.1 →+* Localization.Away c'.1 :=
  IsLocalization.Away.lift c.1 (isUnit_of_le h)

@[simp]
theorem trans_algebraMap {c c' : IdemNbhd φ} (h : c ≤ c') (b : B) :
    trans h (algebraMap B _ b) = algebraMap B _ b :=
  IsLocalization.Away.lift_eq _ _ b

-- The maps to the quotient.
noncomputable def toLoc (c : IdemNbhd φ) : Localization.Away c.1 →+* C :=
  IsLocalization.Away.lift c.1 (isUnit_map c)

@[simp]
theorem toLoc_algebraMap (c : IdemNbhd φ) (b : B) :
    toLoc c (algebraMap B _ b) = φ b :=
  IsLocalization.Away.lift_eq _ _ b

theorem trans_comp_algebraMap {c c' : IdemNbhd φ} (h : c ≤ c') :
    (trans h).comp (algebraMap B (Localization.Away c.1)) = algebraMap B _ :=
  RingHom.ext (trans_algebraMap h)

theorem toLoc_comp_algebraMap (c : IdemNbhd φ) :
    (toLoc c).comp (algebraMap B (Localization.Away c.1)) = φ :=
  RingHom.ext (toLoc_algebraMap c)

variable (φ) in
-- The localizations at the idempotent neighbourhoods.
noncomputable def diagram : IdemNbhd φ ⥤ CommRingCat.{u} where
  obj c := CommRingCat.of (Localization.Away c.1)
  map {c c'} h := CommRingCat.ofHom (trans (leOfHom h))
  map_id c := by
    refine CommRingCat.hom_ext (ringHom_ext fun b ↦ ?_)
    exact trans_algebraMap (le_refl c) b
  map_comp {c c' c''} h h' := by
    refine CommRingCat.hom_ext (ringHom_ext fun b ↦ ?_)
    change trans (leOfHom (h ≫ h')) (algebraMap B _ b) =
      trans (leOfHom h') (trans (leOfHom h) (algebraMap B _ b))
    simp

variable (φ) in
-- The quotient as a cocone over the localizations at idempotent neighbourhoods.
noncomputable def cocone : Cocone (diagram φ) where
  pt := CommRingCat.of C
  ι :=
    { app := fun c ↦ CommRingCat.ofHom (toLoc c)
      naturality := fun c c' h ↦ by
        refine CommRingCat.hom_ext (ringHom_ext fun b ↦ ?_)
        change toLoc c' (trans (leOfHom h) (algebraMap B _ b)) = toLoc c (algebraMap B _ b)
        simp }

-- **The quotient is the colimit of the idempotent neighbourhoods.**
theorem nonempty_isColimit_cocone (hφ : Function.Surjective φ)
    (hker : ∀ b, φ b = 0 → ∃ c, IsIdempotentElem c ∧ φ c = 1 ∧ c * b = 0) :
    Nonempty (IsColimit (cocone φ)) := by
  refine ReflectsColimit.reflects (F := forget CommRingCat)
    (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro x
    obtain ⟨b, rfl⟩ := hφ x
    exact ⟨one, algebraMap B (Localization.Away (1 : B)) b, (toLoc_algebraMap (φ := φ) one b).symm⟩
  · intro c x y hxy
    let x' : Localization.Away c.1 := x
    let y' : Localization.Away c.1 := y
    change toLoc c x' = toLoc c y' at hxy
    obtain ⟨⟨b, sb⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers c.1) (x' - y')
    obtain ⟨n, hn⟩ := sb.2
    have hz' : IsLocalization.mk' (Localization.Away c.1) b sb = x' - y' := hz
    have hn' : c.1 ^ n = sb.1 := hn
    have hspec := IsLocalization.mk'_spec (Localization.Away c.1) b sb
    rw [hz'] at hspec
    have hb : φ b = 0 := by
      have h1 := congrArg (toLoc c) hspec
      rw [map_mul, map_sub, hxy, sub_self, zero_mul, toLoc_algebraMap] at h1
      exact h1.symm
    obtain ⟨e, he, heφ, heb⟩ := hker b hb
    let ce : IdemNbhd φ := ⟨e, he, heφ⟩
    let k := mul c ce
    refine ⟨k, homOfLE (le_mul_left c ce), ?_⟩
    change trans (le_mul_left c ce) x' = trans (le_mul_left c ce) y'
    rw [← sub_eq_zero, ← map_sub]
    have h2 : algebraMap B (Localization.Away k.1) b = 0 := by
      rw [← one_mul (algebraMap B _ b), ← algebraMap_eq_one_of_le (le_mul_right c ce), ← map_mul]
      change algebraMap B _ (e * b) = 0
      rw [heb, map_zero]
    have h3 := congrArg (trans (le_mul_left c ce)) hspec
    rw [map_mul, trans_algebraMap, trans_algebraMap, h2, ← hn', map_pow,
      algebraMap_eq_one_of_le (le_mul_left c ce), one_pow, mul_one] at h3
    exact h3

end IdemNbhd

section Localization

variable (A : Type*) [CommRing A] [HenselianLocalRing A] [Algebra A B] [Algebra.IsIntegral A B]
  (𝔪 : Ideal B) [𝔪.IsMaximal]

include A in
-- The kernel of the localization at a maximal ideal is killed by idempotents.
theorem exists_idempotent_mul_eq_zero (b : B) (hb : algebraMap B (Localization.AtPrime 𝔪) b = 0) :
    ∃ c, IsIdempotentElem c ∧ algebraMap B (Localization.AtPrime 𝔪) c = 1 ∧ c * b = 0 := by
  obtain ⟨⟨m, hm⟩, hmb⟩ := (IsLocalization.map_eq_zero_iff 𝔪.primeCompl _ b).1 hb
  obtain ⟨e, b', he, he𝔪, hmb'⟩ := exists_mul_eq_isIdempotentElem A 𝔪 m hm
  refine ⟨e, he, algebraMap_eq_one_of_isIdempotentElem 𝔪 he he𝔪, ?_⟩
  have : m * b = 0 := hmb
  rw [← hmb', mul_comm m, mul_assoc, this, mul_zero]

end Localization

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
