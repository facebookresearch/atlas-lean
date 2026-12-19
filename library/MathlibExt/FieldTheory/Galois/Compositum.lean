/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic

/-!
# The Galois group of a compositum with a finite Galois extension

Let `K` and `L` be intermediate fields of `E / F` with `K / F` finite Galois, `K ⊔ L = ⊤` and
`K ⊓ L = ⊥`. Mathlib's `IntermediateField.restrictRestrictAlgEquivMapHom F K L E` restricts an
automorphism of `E` over `L` to `K`; Mathlib proves it injective when `K ⊔ L = ⊤`
(`IntermediateField.restrictRestrictAlgEquivMapHom_injective`) and surjective when `K ⊓ L = ⊥` and
`E / L` is finite Galois (`IntermediateField.restrictRestrictAlgEquivMapHom_surjective`). Here
`E / L` is Galois as `E` is generated over `L` by the finite Galois `K` (`IsGalois.sup_right`),
and finite as its Galois group injects into the finite `Gal(K / F)`
(`IsGalois.finiteDimensional_of_finite`), so restriction is a bijection `Gal(E / L) → Gal(K / F)`
(`IntermediateField.restrictRestrictAlgEquivMapHom_bijective`), bundled as a group isomorphism
(`IntermediateField.restrictRestrictAlgEquivMapMulEquiv`).

This is the case of Milne's Proposition 3.19, `Gal(EL / L) ≅ Gal(E / E ∩ L)`, where the two
factors meet in the base field, used in Fontaine–Ouyang's proof of Lemma 1.84 for
`Gal(L K' / K') = Gal(L / K)`.

## Main results

* `IntermediateField.restrictRestrictAlgEquivMapHom_bijective`: restriction
  `Gal(E / L) → Gal(K / F)` is bijective.
* `IntermediateField.restrictRestrictAlgEquivMapMulEquiv`: the isomorphism
  `Gal(E / L) ≃* Gal(K / F)`.

## References

* J. S. Milne, *Fields and Galois Theory* (v5.10), Proposition 3.19.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Lemma 1.84, p. 33.
-/

@[expose] public section

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Galois group of a compositum with a finite Galois extension** (Milne, *Fields and Galois
Theory*, Proposition 3.19, the case where the two factors meet in the base field). Let `K` and `L`
be intermediate fields of `E / F` with `K / F` finite Galois, `K ⊔ L = ⊤` and `K ⊓ L = ⊥`. Then
restriction to `K`, `restrictRestrictAlgEquivMapHom F K L E : Gal(E / L) →* Gal(K / F)`, is
bijective. -/
theorem restrictRestrictAlgEquivMapHom_bijective (K L : IntermediateField F E) [IsGalois F K]
    [FiniteDimensional F K] (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥) :
    Function.Bijective (restrictRestrictAlgEquivMapHom F K L E) := by
  have hinj := restrictRestrictAlgEquivMapHom_injective K L hsup
  have : IsGalois L E := IsGalois.sup_right K L hsup
  have : Finite Gal(E/L) := Finite.of_injective _ hinj
  have : FiniteDimensional L E := IsGalois.finiteDimensional_of_finite L E
  exact ⟨hinj, restrictRestrictAlgEquivMapHom_surjective K L hinf⟩

/-- **Restriction to a finite Galois factor of a compositum, as an isomorphism.** Let `K` and `L`
be intermediate fields of `E / F` with `K / F` finite Galois, `K ⊔ L = ⊤` and `K ⊓ L = ⊥`. Then
restriction to `K` is a group isomorphism `Gal(E / L) ≃* Gal(K / F)`. -/
noncomputable def restrictRestrictAlgEquivMapMulEquiv (K L : IntermediateField F E)
    [IsGalois F K] [FiniteDimensional F K] (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥) :
    Gal(E/L) ≃* Gal(K/F) :=
  MulEquiv.ofBijective _ (restrictRestrictAlgEquivMapHom_bijective K L hsup hinf)

end IntermediateField
