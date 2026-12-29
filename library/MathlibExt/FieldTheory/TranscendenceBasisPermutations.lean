/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import MathlibExt.FieldTheory.IsAlgClosed.ExtendAutomorphism

/-!
# Permutations of transcendence bases of the complex numbers
-/

@[expose] public section

namespace Complex

/-- If `A` is a transcendence basis of `ℂ` over `ℚ`, every permutation `α` of `A` induces a
field automorphism of `ℚ(A)` agreeing with `α` on `A`. This automorphism is the restriction of
a field automorphism of `ℂ`.

Source: [J. S. Milne, *Fields and Galois Theory* (version 5.10, Chapter 9, Remark 9.18,
p. 117)][milne2022fields] (not read; unverified). -/
theorem exists_ringEquiv_of_transcendenceBasis_perm {A : Set ℂ}
    (hA : IsTranscendenceBasis ℚ (Subtype.val : A → ℂ)) (α : Equiv.Perm A) :
    ∃ σ : IntermediateField.adjoin ℚ A ≃+* IntermediateField.adjoin ℚ A,
      (∀ x : A, (σ ⟨x, IntermediateField.subset_adjoin ℚ A x.property⟩ : ℂ) = α x) ∧
      ∃ τ : ℂ ≃+* ℂ, ∀ x : IntermediateField.adjoin ℚ A, τ x = σ x := by
  let K := FractionRing (MvPolynomial A ℚ)
  -- Use the localization's ℚ-algebra structure, as in `aevalEquivField`.
  let : Algebra ℚ K := OreLocalization.instAlgebra
  let e₀ := hA.1.aevalEquivField
  have hAdjoin : IntermediateField.adjoin ℚ (Set.range (Subtype.val : A → ℂ)) =
      IntermediateField.adjoin ℚ A := by rw [Subtype.range_val]
  let e : K ≃+* IntermediateField.adjoin ℚ A :=
    e₀.toRingEquiv.trans (IntermediateField.equivOfEq hAdjoin).toRingEquiv
  have he (x : A) : (e (algebraMap (MvPolynomial A ℚ) K (MvPolynomial.X x)) : ℂ) = x := by
    change (e₀ (algebraMap (MvPolynomial A ℚ) K (MvPolynomial.X x)) : ℂ) = x
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  let r : K ≃+* K :=
    IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv ℚ α).toRingEquiv
  let σ := (e.symm.trans r).trans e
  obtain ⟨τ, hτ⟩ :=
    IsAlgClosed.exists_ringEquiv_restrict_eq (IntermediateField.adjoin ℚ A).toSubfield σ
  refine ⟨σ, ?_, τ, hτ⟩
  intro x
  have hx : e (algebraMap (MvPolynomial A ℚ) K (MvPolynomial.X x)) =
      ⟨x, IntermediateField.subset_adjoin ℚ A x.property⟩ := Subtype.ext (he x)
  rw [← hx]
  simpa only [σ, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, r,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, AlgEquiv.coe_toRingEquiv,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X] using he (α x)

end Complex
