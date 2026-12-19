/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Valuation.ExtensionIndex

@[expose] public section

open scoped WithZero

open Valuation

namespace MathlibExtTest.RingTheory.Valuation.ExtensionIndex

variable {K : Type*} [Field K]

/-- The constructor `HasExtensionWithIndex.mk` builds the identity extension. -/
example (v : Valuation K ℤᵐ⁰) : HasExtensionWithIndex v v 1 :=
  HasExtensionWithIndex.mk one_pos (fun x => by
    rw [Algebra.algebraMap_self_apply, pow_one])

/-- First projection: an indexed extension carries positivity of the index. -/
example (v : Valuation K ℤᵐ⁰) (h : HasExtensionWithIndex v v 1) : 0 < 1 :=
  h.index_pos

/-- Second projection: an indexed extension carries the restriction formula. -/
example (v : Valuation K ℤᵐ⁰) (h : HasExtensionWithIndex v v 1) (x : K) :
    v (algebraMap K K x) = v x ^ 1 :=
  h.val_map x

/-- The unfolding `HasExtensionWithIndex_iff` characterizes the proposition. -/
example (v : Valuation K ℤᵐ⁰) :
    HasExtensionWithIndex v v 1 ↔
      0 < 1 ∧ ∀ x : K, v (algebraMap K K x) = v x ^ 1 :=
  HasExtensionWithIndex_iff

/-- Reflexivity at index `1`. -/
example (v : Valuation K ℤᵐ⁰) : HasExtensionWithIndex v v 1 :=
  HasExtensionWithIndex.refl v

/-- An indexed extension yields the existing `Valuation.HasExtension`. -/
example (v : Valuation K ℤᵐ⁰) : v.HasExtension v :=
  (HasExtensionWithIndex.refl v).toHasExtension

section Tower

variable {L M : Type*} [Field L] [Field M]
variable [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

/-- Indexed extensions compose in towers with multiplied indices. -/
example (vK : Valuation K ℤᵐ⁰) (vL : Valuation L ℤᵐ⁰) (vM : Valuation M ℤᵐ⁰)
    {e₁ e₂ : ℕ} (h₁ : HasExtensionWithIndex vK vL e₁)
    (h₂ : HasExtensionWithIndex vL vM e₂) :
    HasExtensionWithIndex vK vM (e₁ * e₂) :=
  h₁.trans h₂

/-- Reflexivity composes with itself at index `1 * 1`. -/
example (v : Valuation K ℤᵐ⁰) : HasExtensionWithIndex v v (1 * 1) :=
  (HasExtensionWithIndex.refl v).trans (HasExtensionWithIndex.refl v)

end Tower

/-- The index is unique given a witness value other than `0` or `1`. -/
example (v : Valuation K ℤᵐ⁰) {e : ℕ} (h : HasExtensionWithIndex v v e)
    {x : K} (hx0 : v x ≠ 0) (hx1 : v x ≠ 1) : e = 1 :=
  ((HasExtensionWithIndex.refl v).unique h hx0 hx1).symm

section Bridge

/-- Canonical primes-over example: a height-one prime of `ℤ` lies over itself,
so its adic valuation on `ℚ` is an indexed self-extension with the current
`Ideal.ramificationIdx`. -/
example (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    HasExtensionWithIndex (v.valuation ℚ) (v.valuation ℚ)
      (v.asIdeal.ramificationIdx ℤ) := by
  have : v.asIdeal.LiesOver v.asIdeal := ⟨by simp [Ideal.under_def]⟩
  exact HasExtensionWithIndex.ofHeightOneSpectrum v v

end Bridge

end MathlibExtTest.RingTheory.Valuation.ExtensionIndex
