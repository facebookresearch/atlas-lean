/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.ProjectiveRelation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Projective relations between fields: the projective identity relation, the multiplicative form of
the fundamental theorem of projective geometry, and linear independence of three elements.
-/

set_option autoImplicit false

open MathlibExt.FieldTheory

namespace MathlibExtTest.ProjectiveRelation

variable {F : Type*} [Field F]

/-- The projective identity: `ψ` is a nonzero multiple of `φ ≠ 0` by an element of `k`. -/
def projId (k : Subfield F) (φ ψ : F) : Prop := φ ≠ 0 ∧ ∃ c ∈ k, c ≠ 0 ∧ ψ = c * φ

theorem projId_projRel (k : Subfield F) : ProjRel k k (projId k) where
  ne_zero φ ψ := by
    rintro ⟨hφ, c, -, hc, rfl⟩
    exact ⟨hφ, mul_ne_zero hc hφ⟩
  exists_right φ hφ := ⟨φ, hφ, 1, k.one_mem, one_ne_zero, (one_mul φ).symm⟩
  exists_left ψ hψ := ⟨ψ, hψ, 1, k.one_mem, one_ne_zero, (one_mul ψ).symm⟩
  unique_right φ ψ ψ' := by
    rintro ⟨hφ, c, hc, hc0, rfl⟩ ⟨-, c', hc', -, rfl⟩
    exact ⟨c' / c, k.div_mem hc' hc, by field_simp⟩
  unique_left φ φ' ψ := by
    rintro ⟨hφ, c, hc, hc0, rfl⟩ ⟨hφ', c', hc', hc'0, e⟩
    exact ⟨c / c', k.div_mem hc hc', by field_simp; linear_combination -e⟩
  smul_right φ ψ c := by
    rintro ⟨hφ, d, hd, hd0, rfl⟩ hc hc0
    exact ⟨hφ, c * d, k.mul_mem hc hd, mul_ne_zero hc0 hd0, by ring⟩
  smul_left φ ψ a := by
    rintro ⟨hφ, d, hd, hd0, rfl⟩ ha ha0
    exact ⟨mul_ne_zero ha0 hφ, d / a, k.div_mem hd ha, div_ne_zero hd0 ha0, by field_simp⟩
  one := ⟨one_ne_zero, 1, k.one_mem, one_ne_zero, (one_mul 1).symm⟩
  mul φ φ' ψ ψ' := by
    rintro ⟨hφ, c, hc, hc0, rfl⟩ ⟨hφ', c', hc', hc'0, rfl⟩
    exact ⟨mul_ne_zero hφ hφ', c * c', k.mul_mem hc hc', mul_ne_zero hc0 hc'0, by ring⟩
  lin φ₁ φ₂ a b ψ₁ ψ₂ ψ₃ ha hb := by
    rintro ⟨-, c₁, hc₁, hc₁0, rfl⟩ ⟨-, c₂, hc₂, hc₂0, rfl⟩ ⟨-, c₃, hc₃, -, rfl⟩
    exact ⟨c₃ * a / c₁, k.div_mem (k.mul_mem hc₃ ha) hc₁, c₃ * b / c₂,
      k.div_mem (k.mul_mem hc₃ hb) hc₂, by field_simp⟩
  lin' ψ₁ ψ₂ c d φ₁ φ₂ φ₃ hc hd := by
    rintro ⟨-, c₁, hc₁, -, rfl⟩ ⟨-, c₂, hc₂, -, rfl⟩ ⟨-, c₃, hc₃, hc₃0, e⟩
    exact ⟨c * c₁ / c₃, k.div_mem (k.mul_mem hc hc₁) hc₃, d * c₂ / c₃,
      k.div_mem (k.mul_mem hd hc₂) hc₃, by field_simp; linear_combination -e⟩

-- The projective identity relation comes from a ring automorphism scaling by elements of `k`.
example (k : Subfield F) (hdim : ∀ χ : F, χ ∉ k → ∃ χ', ProjRel.Indep3 k 1 χ χ') {φ₀ : F}
    (hφ₀ : φ₀ ∉ k) : ∃ Φ : F ≃+* F, ∀ φ, φ ≠ 0 → ∃ c ∈ k, c ≠ 0 ∧ Φ φ = c * φ :=
  ((projId_projRel k).exists_ringEquiv hdim hφ₀).imp fun _ h φ hφ ↦ (h φ hφ).2

example (k : Subfield F) (x y z : F) : ProjRel.Indep3 k x y z ↔ LinearIndependent k ![x, y, z] :=
  ProjRel.Indep3.iff_linearIndependent

-- Three elements one of which is zero are dependent.
example (k : Subfield F) (x y : F) : ¬ ProjRel.Indep3 k x y 0 :=
  fun h ↦ one_ne_zero (h 0 k.zero_mem 0 k.zero_mem 1 k.one_mem (by ring)).2.2

example {k : Subfield F} {χ χ' : F} (h : ProjRel.Indep3 k 1 χ χ') : χ ∉ k := h.not_mem

example {k : Subfield F} {χ χ' : F} (h : ProjRel.Indep3 k 1 χ χ') :
    ProjRel.Indep3 k 1 (1 + χ) χ' :=
  h.of_eq_add k.one_mem k.one_mem one_ne_zero (by ring)

-- An element `χ` outside `k` with `1, χ, 0` dependent: `0` lies in `k + k χ`.
example {k : Subfield F} {χ : F} (hχ : χ ∉ k) : ∃ a ∈ k, ∃ b ∈ k, (0 : F) = a + b * χ :=
  ProjRel.exists_eq_of_not_indep3 hχ fun h ↦
    one_ne_zero (h 0 k.zero_mem 0 k.zero_mem 1 k.one_mem (by ring)).2.2

end MathlibExtTest.ProjectiveRelation
