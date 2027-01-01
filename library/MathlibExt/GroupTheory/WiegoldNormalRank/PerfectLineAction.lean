/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.RationalExtension
public import MathlibExt.GroupTheory.WiegoldNormalRank.FreeProduct
import MathlibExt.GroupTheory.PerfectRightOrderableGroup
import MathlibExt.GroupTheory.WiegoldNormalRank.SeparateLetters
import MathlibExt.GroupTheory.WiegoldNormalRank.ShortRelators
import Mathlib.Order.Hom.Lex
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Rat.Denumerable
import Mathlib.SetTheory.Cardinal.Free

/-!
# A faithful real-line action for the perfect factor

Thicken each point of a countable right-ordered group to a rational line in lexicographic order.
This countable dense order without endpoints is isomorphic to the rationals. Inverse right
translations act faithfully on it, and their extensions to the reals are still faithful.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Function Monoid.Coprod

private def translation {A : Type*} [Group A] [LinearOrder A]
    (ho : ∀ x y c : A, x ≤ y → x * c ≤ y * c) (g : A) : A ≃o A where
  toEquiv := Equiv.mulRight g⁻¹
  map_rel_iff' {x y} := ⟨fun h ↦ by simpa using ho _ _ g h, ho x y g⁻¹⟩

private def lexRegular {A : Type*} [Group A] [LinearOrder A]
    (ho : ∀ x y c : A, x ≤ y → x * c ≤ y * c) : A →* (A ×ₗ ℚ) ≃o (A ×ₗ ℚ) where
  toFun g := Prod.Lex.prodLexCongr (translation ho g) (OrderIso.refl ℚ)
  map_one' := by
    ext x
    apply Prod.ext
    · change (ofLex x).1 * (1 : A)⁻¹ = (ofLex x).1
      simp
    · rfl
  map_mul' g h := by
    ext x
    apply Prod.ext
    · change (ofLex x).1 * (g * h)⁻¹ = (ofLex x).1 * h⁻¹ * g⁻¹
      simp [mul_assoc]
    · rfl

/-- A countable group with a right-invariant linear order admits a faithful action by order
automorphisms of the real line. -/
public theorem faithful_line_action {A : Type*} [Group A] [LinearOrder A] [Countable A]
    (ho : ∀ x y c : A, x ≤ y → x * c ≤ y * c) : ∃ ρ : A →* ℝ ≃o ℝ, Injective ρ := by
  have hcard : Countable (A ×ₗ ℚ) := Countable.of_equiv (A × ℚ) toLex
  obtain ⟨e⟩ := Order.iso_of_countable_dense (A ×ₗ ℚ) ℚ
  let σ := pullOrderAction (lexRegular ho) e.symm
  refine ⟨extendRational.comp σ, extendRational_injective.comp ?_⟩
  intro g h he
  let base : A ×ₗ ℚ := toLex (1, 0)
  have hpt := DFunLike.congr_fun he (e base)
  change e (lexRegular ho g (e.symm (e base))) = e (lexRegular ho h (e.symm (e base))) at hpt
  rw [e.symm_apply_apply] at hpt
  have hv := congrArg (fun z : A ×ₗ ℚ ↦ (ofLex z).1) (e.injective hpt)
  change 1 * g⁻¹ = 1 * h⁻¹ at hv
  simpa using hv

/-- A nontrivial finitely generated perfect group with its faithful real-line action. -/
public theorem perfect_factor_with_line_action :
    ∃ (A : Type) (_ : Group A), Nontrivial A ∧ Infinite A ∧ Group.FG A ∧ Group.IsPerfect A ∧
      ∃ ρ : A →* ℝ ≃o ℝ, Injective ρ := by
  obtain ⟨A, gA, hA, fgA, ⟨ordA, ho⟩, hpA⟩ :=
    PerfectRightOrderableGroupKourovka2Problem71Wanted.perfectRightOrderableGroupExists_holds
  obtain ⟨T, ft, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fgA
  have hcount : Countable A := hf.countable
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have hi : Injective (fun i : ℤ ↦ a ^ i) :=
    injective_zpow_iff_not_isOfFinOrder.mpr (infinite_order_of_right_order ho ha)
  exact ⟨A, gA, hA, Infinite.of_injective _ hi, fgA, Group.isPerfect_def.mpr hpA,
    faithful_line_action ho⟩

end MathlibExt.GroupTheory.WiegoldNormalRank
