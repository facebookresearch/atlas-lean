/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Extension.BusbyDefs
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Unitary equivalence and literal lifts of Busby homomorphisms

The predicates use actual multiplier or outer-multiplier unitaries and actual
multiplier-valued star-homomorphic lifts. They require only the algebraic
source of `BusbyHom`. All coefficient operations and the quotient map are
those of the existing multiplier algebra.

The strong-equivalence calculus preserves the explicit Section 15 unitary
proof chain. No stable sum, quotient class, source proof, or inverse theorem
is imported or assumed. The quotient C-star factory is activated only locally.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped CStarAlgebra MultiplierAlgebra

namespace CStarExtension

universe uA uB

variable {A : Type uA} {B : Type uB}
variable [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [StarAddMonoid A]
variable [NonUnitalCStarAlgebra B]

attribute [local instance] CStarExtension.outerCStarAlgebra

/-- **Strong unitary equivalence of Busby maps.** Let `A` be a nonunital, possibly nonassociative
semiring with a distributive complex scalar action and an additive star operation, and let `B` be a
nonunital complex C*-algebra. A Busby homomorphism is a complex nonunital star homomorphism `A →
M(B)/B`, where `M(B)` is the multiplier algebra. Two such homomorphisms are strongly unitarily
equivalent when one is obtained from the other by conjugation by the image in `M(B)/B` of a unitary
of `M(B)`. -/
def StronglyUnitaryEquivalent (tau₁ tau₂ : BusbyHom A B) : Prop :=
  ∃ u : unitary 𝓜(ℂ, B), ∀ a : A,
    tau₂ a = outerQuotientMap (u : 𝓜(ℂ, B)) * tau₁ a *
      star (outerQuotientMap (u : 𝓜(ℂ, B)))

/-- **Weak unitary equivalence of Busby maps.** Let `A` be a nonunital, possibly nonassociative semiring
with a distributive complex scalar action and an additive star operation, and let `B` be a nonunital
complex C*-algebra. A Busby homomorphism is a complex nonunital star homomorphism `A → M(B)/B`,
where `M(B)` is the multiplier algebra. Two such homomorphisms are weakly unitarily equivalent when
one is obtained from the other by conjugation by a unitary of `M(B)/B`. -/
def WeaklyUnitaryEquivalent (tau₁ tau₂ : BusbyHom A B) : Prop :=
  ∃ v : unitary (OuterMultiplier B), ∀ a : A,
    tau₂ a = (v : OuterMultiplier B) * tau₁ a * star (v : OuterMultiplier B)

/-- **Trivial Busby homomorphism.** Let `A` be a nonunital, possibly nonassociative semiring with a
distributive complex scalar action and an additive star operation, and let `B` be a nonunital
complex C*-algebra. A Busby homomorphism is a complex nonunital star homomorphism `A → M(B)/B`,
where `M(B)` is the multiplier algebra. It is trivial when it lifts to a nonunital complex star
homomorphism `A → M(B)` through the quotient `M(B) → M(B)/B`. -/
def IsTrivial (tau : BusbyHom A B) : Prop :=
  ∃ rho : A →⋆ₙₐ[ℂ] 𝓜(ℂ, B),
    (outerQuotientMap (A := B)).toNonUnitalStarAlgHom.comp rho = tau

/-- **Reflexivity of strong Busby equivalence.** Let `A` be a nonunital, possibly nonassociative
semiring with a distributive complex scalar action and an additive star operation, and let `B` be a
nonunital complex C*-algebra. A Busby homomorphism is a complex nonunital star homomorphism `A →
M(B)/B`, where `M(B)` is the multiplier algebra. Strong unitary equivalence, defined by
multiplier-unitary conjugation, is reflexive. -/
theorem strongly_unitary_equivalent_refl
    (tau : BusbyHom A B) :
    StronglyUnitaryEquivalent tau tau := by
  let _ : CStarAlgebra (OuterMultiplier B) := outerMultiplierCStarAlgebra B
  refine ⟨1, ?_⟩
  intro a
  change tau a = outerQuotientMap (1 : 𝓜(ℂ, B)) * tau a *
    star (outerQuotientMap (1 : 𝓜(ℂ, B)))
  rw [map_one, star_one, one_mul, mul_one]

/-- Let `A` be a nonunital, possibly nonassociative semiring with a distributive complex scalar
action and an additive star operation, and let `B` be a nonunital complex C*-algebra. Let `tau₁`
and `tau₂` be Busby homomorphisms from `A` to `M(B)/B`. Strong unitary equivalence, restated with
conjugation by the outer unitary as the star algebra automorphism `Unitary.conjStarAlgAut`:
`tau₁` and `tau₂` are strongly unitarily equivalent iff, for some unitary `u` of `M(B)`, `tau₂`
is `tau₁` followed by conjugation by the image of `u` in `M(B)/B`. -/
private lemma stronglyUnitaryEquivalent_iff_conjStarAlgAut {tau₁ tau₂ : BusbyHom A B} :
    StronglyUnitaryEquivalent tau₁ tau₂ ↔ ∃ u : unitary 𝓜(ℂ, B), ∀ a : A,
      tau₂ a = Unitary.conjStarAlgAut ℂ (OuterMultiplier B)
        (Unitary.map (StarMonoidHom.ofClass (outerQuotientMap (A := B))) u) (tau₁ a) := by
  simp only [StronglyUnitaryEquivalent, Unitary.conjStarAlgAut_apply, Unitary.coe_map,
    StarMonoidHom.ofClass_coe]

/-- **Symmetry of strong Busby equivalence.** Let `A` be a nonunital, possibly nonassociative semiring
with a distributive complex scalar action and an additive star operation, and let `B` be a nonunital
complex C*-algebra. A Busby homomorphism is a complex nonunital star homomorphism `A → M(B)/B`,
where `M(B)` is the multiplier algebra. If two Busby homomorphisms are strongly unitarily
equivalent, they are strongly unitarily equivalent in the opposite order. -/
theorem strongly_unitary_equivalent_symm
    {tau₁ tau₂ : BusbyHom A B}
    (h : StronglyUnitaryEquivalent tau₁ tau₂) :
    StronglyUnitaryEquivalent tau₂ tau₁ := by
  rw [stronglyUnitaryEquivalent_iff_conjStarAlgAut] at h ⊢
  obtain ⟨u, hu⟩ := h
  refine ⟨star u, fun a => ?_⟩
  rw [hu a, map_star, ← Unitary.conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]

/-- **Transitivity of strong Busby equivalence.** Let `A` be a nonunital, possibly nonassociative
semiring with a distributive complex scalar action and an additive star operation, and let `B` be a
nonunital complex C*-algebra. A Busby homomorphism is a complex nonunital star homomorphism `A →
M(B)/B`, where `M(B)` is the multiplier algebra. If the first and second Busby homomorphisms are
strongly unitarily equivalent, and the second and third are strongly unitarily equivalent, so are
the first and third. -/
theorem strongly_unitary_equivalent_trans
    {tau₁ tau₂ tau₃ : BusbyHom A B}
    (h₁₂ : StronglyUnitaryEquivalent tau₁ tau₂)
    (h₂₃ : StronglyUnitaryEquivalent tau₂ tau₃) :
    StronglyUnitaryEquivalent tau₁ tau₃ := by
  rw [stronglyUnitaryEquivalent_iff_conjStarAlgAut] at h₁₂ h₂₃ ⊢
  obtain ⟨u, hu⟩ := h₁₂
  obtain ⟨v, hv⟩ := h₂₃
  refine ⟨v * u, fun a => ?_⟩
  rw [hv a, hu a, map_mul, Unitary.conjStarAlgAut_mul_apply]

/-- **Zero Busby homomorphism is trivial.** Let `A` be a nonunital, possibly nonassociative semiring
with a distributive complex scalar action and an additive star operation, and let `B` be a nonunital
complex C*-algebra. A Busby homomorphism is a complex nonunital star homomorphism `A → M(B)/B`,
where `M(B)` is the multiplier algebra. The zero Busby homomorphism lifts to the zero homomorphism
into `M(B)`. -/
theorem zero_is_trivial : IsTrivial (0 : BusbyHom A B) := by
  refine ⟨0, ?_⟩
  apply NonUnitalStarAlgHom.ext
  intro a
  change outerQuotientMap (0 : 𝓜(ℂ, B)) = (0 : OuterMultiplier B)
  exact map_zero (outerQuotientMap (A := B))

end CStarExtension
