/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Left skew fields of fractions and Ore's localization theorem

This module defines left skew fields of fractions (`IsLeftSkewFieldOfFractions`) and proves Ore's
localization theorem: a domain has a left skew field of fractions exactly when it satisfies the
left Ore condition (`exists_isLeftSkewFieldOfFractions_iff`), and such a skew field is unique up to
an isomorphism compatible with the embeddings (`IsLeftSkewFieldOfFractions.exists_ringEquiv`).

The left Ore condition is stated in the explicit form of the page: for all nonzero `a, b` there are
nonzero `u, v` with `u * a = v * b`. In a domain it is the condition that the nonzero elements form
a left Ore set, `OreLocalization.OreSet (nonZeroDivisors A)`, by
`OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors`, and the skew field of fractions is the Ore
localization `OreLocalization (nonZeroDivisors A) A`, with its numerator homomorphism.
-/

@[expose] public section

universe u

/-- **Left skew field of fractions.** A ring homomorphism $f : A \to Q$ into a division ring $Q$
makes $Q$ a left skew field of fractions of $A$ when $f$ is injective (an embedding of $A$ into
$Q$) and every element of $Q$ has the form $f(a)^{-1} f(b)$ with $a \in A \setminus \{0\}$ and
$b \in A$.

Source: as defined on the repository page
`graph/roadmap/Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/`
`left-ore-condition-and-skew-fraction-field.md`, which credits [Ø. Ore, *Linear equations in
non-commutative fields* (Theorem 1)][ore1931linear] (not read; unverified). -/
def IsLeftSkewFieldOfFractions {A Q : Type*} [NonAssocSemiring A] [DivisionRing Q]
    (f : A →+* Q) : Prop :=
  Function.Injective f ∧ ∀ q : Q, ∃ a b : A, a ≠ 0 ∧ q = (f a)⁻¹ * f b

open OreLocalization nonZeroDivisors

variable {A : Type u} [Ring A]

/-- A left skew field of fractions gives the left Ore condition. -/
private theorem leftOre_of_isLeftSkewFieldOfFractions [NoZeroDivisors A] {Q : Type*}
    [DivisionRing Q] {f : A →+* Q} (hf : IsLeftSkewFieldOfFractions f) :
    ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ u v : A, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b := by
  intro a b ha hb
  have hf0 (x : A) (hx : x ≠ 0) : f x ≠ 0 := fun h => hx (hf.1 (h.trans (map_zero f).symm))
  obtain ⟨u, v, hu, huv⟩ := hf.2 (f a * (f b)⁻¹)
  have h1 := (eq_inv_mul_iff_mul_eq₀ (hf0 u hu)).mp huv
  have key : f (u * a) = f (v * b) := by
    rw [map_mul, map_mul, ← h1, mul_assoc, mul_assoc, inv_mul_cancel₀ (hf0 b hb), mul_one]
  have hv : v ≠ 0 := by
    rintro rfl
    rw [zero_mul, map_zero, ← map_zero f] at key
    exact mul_ne_zero hu ha (hf.1 key)
  exact ⟨u, v, hu, hv, hf.1 key⟩

/-- The left Ore condition gives Mathlib's Ore condition for the nonzero elements. -/
private theorem oreCondition_of_leftOre [IsDomain A]
    (h : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ u v : A, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b) :
    ∀ (r : A) (s : A⁰), ∃ (r' : A) (s' : A⁰), s' * r = r' * s := by
  intro r s
  by_cases hr : r = 0
  · exact ⟨0, 1, by simp [hr]⟩
  · obtain ⟨u, v, hu, -, huv⟩ := h r s hr (nonZeroDivisors.coe_ne_zero s)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, huv⟩

/-- The left Ore condition makes the nonzero elements of a domain a left Ore set. -/
private theorem nonempty_oreSet_of_leftOre [IsDomain A]
    (h : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ u v : A, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b) :
    Nonempty (OreSet A⁰) :=
  nonempty_oreSet_iff_of_noZeroDivisors.mpr (oreCondition_of_leftOre h)

/-- Every non-zero-divisor is left regular. -/
private theorem nonZeroDivisors_le_left : A⁰ ≤ nonZeroDivisorsLeft A := fun _ hx =>
  isLeftRegular_iff_mem_nonZeroDivisorsLeft.mp (isRegular_iff_mem_nonZeroDivisors.mpr hx).left

/-- Every element of the Ore localization of a domain at its nonzero elements is a left
fraction of numerators. -/
private theorem exists_eq_inv_mul_numeratorRingHom [IsDomain A] [OreSet A⁰]
    (q : OreLocalization A⁰ A) :
    ∃ a b : A, a ≠ 0 ∧ q = (numeratorRingHom a)⁻¹ * numeratorRingHom b := by
  have hinj : Function.Injective (numeratorRingHom : A →+* OreLocalization A⁰ A) :=
    numeratorHom_inj nonZeroDivisors_le_left
  induction q using OreLocalization.ind with | _ r s => ?_
  have hs : (s : A) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hs' : (numeratorRingHom (s : A) : OreLocalization A⁰ A) ≠ 0 := fun h0 =>
    hs (hinj (h0.trans (map_zero _).symm))
  refine ⟨s, r, hs, (eq_inv_mul_iff_mul_eq₀ hs').mpr ?_⟩
  rw [numeratorRingHom_apply, numeratorRingHom_apply, oreDiv_mul_char (s : A) r 1 s 1 1 (by simp),
    one_mul, mul_one]

/-- **Ore's localization theorem.** A (not necessarily commutative) domain $A$ embeds into a
division ring $Q$ whose elements all take the form $a^{-1} b$ ($a \in A \setminus \{0\}$,
$b \in A$) if and only if $A$ satisfies the left Ore condition: for all nonzero $a, b \in A$ there
exist nonzero $u, v \in A$ such that $u a = v b$.

Source: as stated on the repository page
`graph/roadmap/Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/`
`left-ore-condition-and-skew-fraction-field.md`, which credits [Ø. Ore, *Linear equations in
non-commutative fields* (Theorem 1)][ore1931linear] (not read; unverified). -/
theorem exists_isLeftSkewFieldOfFractions_iff [IsDomain A] :
    (∃ (Q : Type u) (_ : DivisionRing Q) (f : A →+* Q), IsLeftSkewFieldOfFractions f) ↔
      ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ u v : A, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b := by
  refine ⟨fun ⟨_, _, _, hf⟩ => leftOre_of_isLeftSkewFieldOfFractions hf, fun h => ?_⟩
  obtain ⟨_⟩ := nonempty_oreSet_iff_of_noZeroDivisors.mpr (oreCondition_of_leftOre h)
  exact ⟨OreLocalization A⁰ A, inferInstance, numeratorRingHom,
    numeratorHom_inj nonZeroDivisors_le_left, exists_eq_inv_mul_numeratorRingHom⟩

namespace IsLeftSkewFieldOfFractions

/-- The lift of a left skew field of fractions to the Ore localization. -/
private noncomputable def lift [IsDomain A] [OreSet A⁰] {Q : Type*} [DivisionRing Q]
    {f : A →+* Q} (hf : IsLeftSkewFieldOfFractions f) : OreLocalization A⁰ A →+* Q :=
  have hu (s : A⁰) : IsUnit ((f.toMonoidHom.comp A⁰.subtype) s) :=
    Ne.isUnit fun h0 => nonZeroDivisors.coe_ne_zero s (hf.1 (h0.trans (map_zero f).symm))
  universalHom f (IsUnit.liftRight (f.toMonoidHom.comp A⁰.subtype) hu) fun s =>
    (IsUnit.coe_liftRight (f.toMonoidHom.comp A⁰.subtype) hu s).symm

private theorem lift_bijective [IsDomain A] [OreSet A⁰] {Q : Type*} [DivisionRing Q]
    {f : A →+* Q} (hf : IsLeftSkewFieldOfFractions f) : Function.Bijective hf.lift := by
  refine ⟨RingHom.injective _, fun q => ?_⟩
  obtain ⟨a, b, ha, rfl⟩ := hf.2 q
  refine ⟨b /ₒ ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, (universalHom_apply _ _ _).trans ?_⟩
  rw [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]
  rfl

private theorem lift_numerator [IsDomain A] [OreSet A⁰] {Q : Type*} [DivisionRing Q]
    {f : A →+* Q} (hf : IsLeftSkewFieldOfFractions f) (a : A) :
    hf.lift (numeratorHom a) = f a :=
  universalHom_commutes _ _ _

/-- **Uniqueness of the left skew field of fractions.** If a domain $A$ has left skew fields of
fractions $f_1 : A \to Q_1$ and $f_2 : A \to Q_2$, then there is a ring isomorphism
$e : Q_1 \to Q_2$ with $e(f_1(a)) = f_2(a)$ for every $a \in A$.

Source: as stated on the repository page
`graph/roadmap/Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/`
`left-ore-condition-and-skew-fraction-field.md`, which credits [Ø. Ore, *Linear equations in
non-commutative fields* (Theorem 1)][ore1931linear] (not read; unverified). -/
theorem exists_ringEquiv [IsDomain A] {Q₁ Q₂ : Type*} [DivisionRing Q₁] [DivisionRing Q₂]
    {f₁ : A →+* Q₁} {f₂ : A →+* Q₂} (h₁ : IsLeftSkewFieldOfFractions f₁)
    (h₂ : IsLeftSkewFieldOfFractions f₂) : ∃ e : Q₁ ≃+* Q₂, ∀ a, e (f₁ a) = f₂ a := by
  obtain ⟨_⟩ := nonempty_oreSet_of_leftOre (leftOre_of_isLeftSkewFieldOfFractions h₁)
  let e₁ := RingEquiv.ofBijective h₁.lift h₁.lift_bijective
  let e₂ := RingEquiv.ofBijective h₂.lift h₂.lift_bijective
  refine ⟨e₁.symm.trans e₂, fun a => ?_⟩
  have h : e₁.symm (f₁ a) = numeratorHom a :=
    (RingEquiv.symm_apply_eq e₁).mpr (h₁.lift_numerator a).symm
  rw [RingEquiv.trans_apply, h, RingEquiv.ofBijective_apply, h₂.lift_numerator]

end IsLeftSkewFieldOfFractions
