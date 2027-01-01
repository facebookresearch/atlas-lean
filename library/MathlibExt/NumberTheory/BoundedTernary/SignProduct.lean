/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SignCharacter
import MathlibExt.NumberTheory.DirichletCharacter.PrimitiveUniqueness
import MathlibExt.NumberTheory.SumsOfCyclicNumbers

/-!
# Product of two distinct primitive real characters

Changing both levels to their product preserves the identity for pointwise
products on all natural numbers, including those not coprime to both levels.
Equality of the lifted characters would imply equality of their conductors.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.SignCharacter

open DirichletCharacter

/-- For primitive sign characters, equality after changing to the product level
implies equality by `DirichletCharacter.conductor_eq_of_isPrimitive_changeLevel`
and `DirichletCharacter.changeLevel_injective`. -/
private lemma equal_of_lift (ψ φ : SignCharacter) (hp : ψ.χ.IsPrimitive)
    (hp' : φ.χ.IsPrimitive)
    (he : changeLevel (ψ.q.dvd_mul_right φ.q) ψ.χ = changeLevel (φ.q.dvd_mul_left ψ.q) φ.χ) :
    ψ = φ := by
  have hq : ψ.q = φ.q :=
    (conductor_eq_of_isPrimitive_changeLevel _ hp _ he).trans
      (conductor_eq_of_isPrimitive_changeLevel _ hp' (φ.q.dvd_mul_left ψ.q) rfl).symm
  cases ψ with
  | mk q h χ hn hχ =>
    cases φ with
    | mk r hr ρ hm hρ =>
      change q = r at hq
      subst r
      have : NeZero q := ⟨h.ne'⟩
      have he' : χ = ρ := changeLevel_injective (q.dvd_mul_right q) he
      subst ρ
      rfl

/-- Distinct primitive sign characters have a nonprincipal sign character at the
product level whose value at every natural number is the product of their values. -/
public theorem exists_product (ψ φ : SignCharacter) (hp : ψ.χ.IsPrimitive)
    (hp' : φ.χ.IsPrimitive) (hne : ψ ≠ φ) :
    ∃ θ : SignCharacter, θ.q = ψ.q * φ.q ∧ ∀ m, θ.value m = ψ.value m * φ.value m := by
  let f := changeLevel (ψ.q.dvd_mul_right φ.q) ψ.χ
  let g := changeLevel (φ.q.dvd_mul_left ψ.q) φ.χ
  have hf : f ^ 2 = 1 := by unfold f; rw [← map_pow, ψ.quad.sq_eq_one, map_one]
  have hg : g ^ 2 = 1 := by unfold g; rw [← map_pow, φ.quad.sq_eq_one, map_one]
  have h : f * g ≠ 1 := by
    intro he
    apply hne
    apply equal_of_lift ψ φ hp hp'
    exact (mul_eq_one_iff_eq_inv.mp he).trans (MulChar.isQuadratic_iff_sq_eq_one.mpr hg).inv
  have hfg : (f * g).IsQuadratic :=
    MulChar.isQuadratic_iff_sq_eq_one.mpr (by rw [mul_pow, hf, hg, one_mul])
  let θ : SignCharacter := ⟨_, Nat.mul_pos ψ.pos φ.pos, f * g, h, hfg⟩
  refine ⟨θ, rfl, fun m => Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_mul, θ.coe_value, ψ.coe_value, φ.coe_value]
  exact MetaMathlibExt.CyclicPowerSums.prodChar_apply ψ.χ φ.χ m

end MathlibExt.NumberTheory.BoundedTernary.SignCharacter
