/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Localization.Saturation

/-!
# Localization at a cofinal element

An element `e` of an additive monoid is cofinal when every element has an
additive complement to an additive multiple of `e`.  Under a multiplicative
map from the tagged monoid `Multiplicative P` to any monoid, the saturation of
the full image then agrees with the saturation of the powers of the image of
`e`.  No commutativity is needed; the commutative case is a special case.

The final sections specialize this denominator comparison to additive monoid
algebras over semirings and transfer `IsLocalization` instances across it
over commutative semirings (in particular over commutative rings).
-/

@[expose] public section

noncomputable section

universe u v w

namespace AddMonoid

/-- An element of an additive monoid is cofinal when every monoid element has an additive
complement on the right to a natural multiple of it. -/
def IsCofinalElement {P : Type u} [AddMonoid P] (e : P) : Prop :=
  ∀ p : P, ∃ (n : ℕ) (q : P), p + q = n • e

namespace IsCofinalElement

variable {P : Type u} [AddMonoid P]
  {M : Type v} [Monoid M]

/-- A cofinal element generates, after saturation, the full image of any
multiplicative monoid map into any monoid, not necessarily commutative; the
commutative case is a special case. -/
theorem saturation_range_eq_powers
    (phi : Multiplicative P →* M) {e : P}
    (he : IsCofinalElement e) :
    (MonoidHom.mrange phi).saturation =
      (Submonoid.powers (phi (Multiplicative.ofAdd e))).saturation := by
  apply le_antisymm
  · apply Submonoid.saturation_le_of_le
    intro x hx
    obtain ⟨p, rfl⟩ := MonoidHom.mem_mrange.mp hx
    obtain ⟨n, q, hpq⟩ := he p.toAdd
    change phi p ∈
      (Submonoid.powers (phi (Multiplicative.ofAdd e))).saturation
    have hmem : phi p * phi (Multiplicative.ofAdd q) ∈
        (Submonoid.powers (phi (Multiplicative.ofAdd e))).saturation := by
      apply Submonoid.le_toSubmonoid_saturation
      apply (Submonoid.mem_powers_iff _ _).2
      refine ⟨n, ?_⟩
      rw [← phi.map_pow, ← ofAdd_nsmul,
        ← hpq, ofAdd_add, phi.map_mul, ofAdd_toAdd]
    exact ((Submonoid.powers (phi (Multiplicative.ofAdd e))).saturation.mulSaturated hmem).1
  · apply Submonoid.saturation_le_of_le
    intro x hx
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hx
    exact Submonoid.le_toSubmonoid_saturation
      (MonoidHom.mem_mrange.mpr
        ⟨(Multiplicative.ofAdd e) ^ n, phi.map_pow _ n⟩)

end IsCofinalElement
end AddMonoid

namespace AddMonoidAlgebra

section Semiring

variable (k : Type u) (P : Type v) [Semiring k] [AddMonoid P]

/-- The submonoid of all monomials with coefficient one, over any semiring `k` and additive
monoid `P`. -/
abbrev monomialSubmonoid : Submonoid (AddMonoidAlgebra k P) :=
  MonoidHom.mrange (AddMonoidAlgebra.of k P)

/-- Cofinality identifies all monomial denominators with powers of the
cofinal monomial after saturation, over any semiring `k` and additive monoid `P`. -/
theorem monomialSubmonoid_saturation_eq_powers
    {e : P} (he : AddMonoid.IsCofinalElement e) :
    (monomialSubmonoid k P).saturation =
      (Submonoid.powers (AddMonoidAlgebra.of' k P e)).saturation := by
  simpa [AddMonoidAlgebra.of'_eq_of] using
    AddMonoid.IsCofinalElement.saturation_range_eq_powers
      (AddMonoidAlgebra.of k P) he

end Semiring

section Localization

variable (k : Type u) (P : Type v) [CommSemiring k] [AddCommMonoid P]
  {A : Type w} [CommSemiring A]
  [Algebra (AddMonoidAlgebra k P) A]

/-- Localizing an additive monoid algebra over a commutative semiring at all monomials is
equivalent to localizing at powers of one cofinal monomial. The case of commutative rings `k`
and `A` is a special case. -/
theorem isLocalization_monomialSubmonoid_iff_powers
    {e : P} (he : AddMonoid.IsCofinalElement e) :
    IsLocalization (monomialSubmonoid k P) A ↔
      IsLocalization (Submonoid.powers
        (AddMonoidAlgebra.of' k P e)) A := by
  have key : ∀ M : Submonoid (AddMonoidAlgebra k P),
      IsLocalization M A ↔ IsLocalization M.saturation.toSubmonoid A := by
    intro M
    constructor
    · intro hM
      refine IsLocalization.of_le M _ Submonoid.le_toSubmonoid_saturation fun r hr => ?_
      obtain ⟨t, ht⟩ := Submonoid.mem_saturation_iff.mp hr
      have hu := IsLocalization.map_units A (⟨r * t, ht⟩ : M)
      rw [map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
    · intro hM
      refine ⟨⟨fun y => IsLocalization.map_units (M := M.saturation.toSubmonoid) A
        ⟨y, Submonoid.le_toSubmonoid_saturation y.2⟩, fun z => ?_, fun {x y} hxy => ?_⟩⟩
      · obtain ⟨⟨x, s, hs⟩, hz⟩ := IsLocalization.surj M.saturation.toSubmonoid z
        obtain ⟨t, ht⟩ := Submonoid.mem_saturation_iff.mp hs
        refine ⟨(x * t, ⟨s * t, ht⟩), ?_⟩
        simp only [map_mul] at hz ⊢
        rw [← mul_assoc, hz]
      · obtain ⟨⟨c, hc⟩, hcxy⟩ :=
          IsLocalization.exists_of_eq (M := M.saturation.toSubmonoid) (S := A) hxy
        obtain ⟨t, ht⟩ := Submonoid.mem_saturation_iff.mp hc
        refine ⟨⟨c * t, ht⟩, ?_⟩
        simp only at hcxy ⊢
        calc c * t * x = t * (c * x) := by rw [mul_comm c t, mul_assoc]
          _ = t * (c * y) := by rw [hcxy]
          _ = c * t * y := by rw [mul_comm c t, mul_assoc]
  rw [key, monomialSubmonoid_saturation_eq_powers k P he, ← key]

end Localization

end AddMonoidAlgebra

end
