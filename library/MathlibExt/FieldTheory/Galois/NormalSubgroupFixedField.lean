/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Galois.Basic

/-!
# Normal subgroups and Galois fixed fields

Let `E/F` be a finite Galois extension with Galois group `G = Gal(E/F)`, let `H ≤ G` be a
subgroup and let `E^H` be its fixed field (`IntermediateField.fixedField H`). This file states,
in one theorem, the part of the fundamental theorem of Galois theory about normal subgroups:

* `E^H/F` is normal if and only if `H` is a normal subgroup of `G`;
* when `H` is normal in `G`, the extension `E^H/F` is Galois, and restriction of automorphisms
  induces a group isomorphism `G/H ≃* Gal(E^H/F)`, `σH ↦ σ|_{E^H}`.

## Main results

* `IsGalois.normal_fixedField_iff_and_quotient_mulEquiv`: both statements above.

## Implementation notes

The theorem assembles results of Mathlib. `IsGalois.of_fixedField_normal_subgroup` says that the
fixed field of a normal subgroup is Galois over `F`, hence normal. Conversely, an intermediate
field of the separable extension `E/F` is separable over `F`, so a normal `E^H/F` is Galois; then
its fixing subgroup is normal (`IsGalois.fixingSubgroup_normal_of_isGalois`), and that subgroup is
`H` (`IntermediateField.fixingSubgroup_fixedField`, which uses that `E/F` is finite). The
isomorphism is `IsGalois.normalAutEquivQuotient`, whose value at the coset of `σ` is the
restriction of `σ` (`IsGalois.normalAutEquivQuotient_apply`, `AlgEquiv.restrictNormalHom_apply`).
-/

@[expose] public section

open IntermediateField

namespace IsGalois

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Normality of the fixed field of a subgroup of a finite Galois group.**

Let $E/F$ be a finite Galois extension of fields, let $G = \operatorname{Gal}(E/F)$ be the group of
automorphisms of the field $E$ that fix $F$ pointwise, let $H \le G$ be a subgroup, and let $E^H$
be the intermediate field of $E/F$ fixed by $H$, made of the elements $x \in E$ with
$\tau(x) = x$ for every $\tau \in H$. Then $E^H$ is a normal extension of $F$ if and only if $H$
is a normal subgroup of $G$. Moreover, when $H$ is normal in $G$, the extension $E^H/F$ is Galois
and there is a group isomorphism $e \colon G/H \to \operatorname{Gal}(E^H/F)$ that maps the coset
$\sigma H$ of each $\sigma \in G$ to the restriction of $\sigma$ to $E^H$:
$e(\sigma H)(x) = \sigma(x)$ for every $x \in E^H$.

Source: derived here from Mathlib's `IsGalois.of_fixedField_normal_subgroup`,
`IsGalois.fixingSubgroup_normal_of_isGalois`, `IntermediateField.fixingSubgroup_fixedField`,
`IsGalois.normalAutEquivQuotient` and `AlgEquiv.restrictNormalHom_apply`. -/
theorem normal_fixedField_iff_and_quotient_mulEquiv [FiniteDimensional F E] [IsGalois F E]
    (H : Subgroup Gal(E/F)) :
    (Normal F (fixedField H) ↔ H.Normal) ∧
      ∀ [H.Normal], IsGalois F (fixedField H) ∧
        ∃ e : Gal(E/F) ⧸ H ≃* Gal(fixedField H/F),
          ∀ (σ : Gal(E/F)) (x : fixedField H), (e σ x : E) = σ x := by
  refine ⟨⟨fun hN ↦ ?_, fun _ ↦ inferInstance⟩, ⟨inferInstance, normalAutEquivQuotient H,
    fun σ x ↦ AlgEquiv.restrictNormalHom_apply (fixedField H) σ x⟩⟩
  have : IsGalois F (fixedField H) := isGalois_iff.mpr ⟨inferInstance, hN⟩
  rw [← fixingSubgroup_fixedField H]
  exact fixingSubgroup_normal_of_isGalois (fixedField H)

end IsGalois
