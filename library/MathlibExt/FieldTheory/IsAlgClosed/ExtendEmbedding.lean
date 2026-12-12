/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Embeddings of a countable field into an uncountable algebraically closed field

* `IsAlgClosed.exists_ringEquiv_comp_eq_of_countable`: two embeddings of a countable field into an
  uncountable algebraically closed field `Ω`, such as `ℂ`, differ by an automorphism of `Ω`. This
  extends `IsAlgClosed.exists_ringEquiv_restrict_eq`, the case of an automorphism of one subfield,
  to embeddings with different images.
-/

@[expose] public section

set_option autoImplicit false

open Cardinal

namespace IsAlgClosed

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

/-- **Embeddings of a countable field into an uncountable algebraically closed field differ by an
automorphism.** Let `Ω` be an algebraically closed field of uncountable cardinality, such as `ℂ`,
`F` a countable field and `ι₁, ι₂ : F →+* Ω` two embeddings. Then there is a field automorphism `σ`
of `Ω` with `σ (ι₁ x) = ι₂ x` for every `x ∈ F`.

The proof is standard: a transcendence basis of `Ω` over each image of `F` has the cardinality of
`Ω`, the two polynomial rings over the images are isomorphic compatibly with `ι₂ ∘ ι₁⁻¹`, and `Ω`
is an algebraic closure of each (`IsAlgClosure.equivOfEquiv`). -/
theorem exists_ringEquiv_comp_eq_of_countable (hΩ : ℵ₀ < #Ω) {F : Type*} [Field F] [Countable F]
    (ι₁ ι₂ : F →+* Ω) : ∃ σ : Ω ≃+* Ω, ∀ x, σ (ι₁ x) = ι₂ x := by
  classical
  set E₁ := ι₁.fieldRange
  set E₂ := ι₂.fieldRange
  let f₁ : F ≃+* E₁ := RingEquiv.ofBijective ι₁.rangeRestrictField
    ⟨fun a b h ↦ ι₁.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let f₂ : F ≃+* E₂ := RingEquiv.ofBijective ι₂.rangeRestrictField
    ⟨fun a b h ↦ ι₂.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let e₀ : E₂ ≃+* E₁ := f₂.symm.trans f₁
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E₁ Ω
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E₂ Ω
  have hE₁ : #E₁ ≤ ℵ₀ := by
    have : Countable E₁ := Function.Surjective.countable (f := f₁) f₁.surjective
    exact mk_le_aleph0
  have hE₂ : #E₂ ≤ ℵ₀ := by
    have : Countable E₂ := Function.Surjective.countable (f := f₂) f₂.surjective
    exact mk_le_aleph0
  have hst : #s = #t := by
    have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hs hE₁ hΩ
    have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ ht hE₂ hΩ
    simp only [lift_id] at h1 h2
    rw [← h1, ← h2]
  obtain ⟨e⟩ := Cardinal.eq.mp hst
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let eR : Algebra.adjoin E₂ (Set.range ((↑) : t → Ω)) ≃+*
      Algebra.adjoin E₁ (Set.range ((↑) : s → Ω)) :=
    ht.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv t e₀).trans
      ((MvPolynomial.renameEquiv E₁ e.symm).toRingEquiv.trans hs.1.aevalEquiv.toRingEquiv))
  have heR : ∀ y : E₂, eR (algebraMap E₂ _ y) = algebraMap E₁ _ (e₀ y) := by
    intro y
    simp only [eR, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  refine ⟨(IsAlgClosure.equivOfEquiv Ω Ω eR).symm, fun x ↦ ?_⟩
  rw [RingEquiv.symm_apply_eq]
  have h := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω eR (algebraMap E₂ _ (f₂ x))
  rw [heR] at h
  have h1 : algebraMap (Algebra.adjoin E₂ (Set.range ((↑) : t → Ω))) Ω
      (algebraMap E₂ _ (f₂ x)) = ι₂ x := rfl
  have h2 : algebraMap (Algebra.adjoin E₁ (Set.range ((↑) : s → Ω))) Ω
      (algebraMap E₁ _ (e₀ (f₂ x))) = ι₁ x := by
    change ((f₁ (f₂.symm (f₂ x)) : E₁) : Ω) = ι₁ x
    rw [RingEquiv.symm_apply_apply]
    rfl
  rw [h1, h2] at h
  exact h.symm

end IsAlgClosed
