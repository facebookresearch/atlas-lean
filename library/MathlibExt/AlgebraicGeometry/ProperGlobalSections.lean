/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Global functions on a universally closed integral scheme with a rational point

Let `K` be a field and `X` an integral scheme, universally closed (for example proper) over `K`,
with a `K`-rational point. Then the structure map `K → Γ(X, O_X)` is an isomorphism.

The ring `Γ(X, O_X)` is a field (Mathlib's `AlgebraicGeometry.isField_of_universallyClosed`). The
rational point `s : Spec K ⟶ X` gives a ring map `Γ(X, O_X) → K` that is a left inverse of the
structure map. It is injective, being a ring map out of a field, so the structure map is also
surjective.

## Main results

* `AlgebraicGeometry.isIso_appTop_of_isIntegral_of_universallyClosed`: for an integral scheme `X`
  universally closed (for example proper) over a field `K` with a `K`-rational point, the
  structure map `K → Γ(X, O_X)` is an isomorphism.

## References

* B. Conrad, *Minimal models for elliptic curves* (21 November 2015), proof of Theorem 2.6, p. 3.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Global functions on a universally closed integral scheme with a rational point.** Let `K` be
a field and `X` an integral scheme with a universally closed (for example proper) morphism
`f : X ⟶ Spec K` and a `K`-rational point, a section `s : Spec K ⟶ X` of `f`. Then the structure
map `K → Γ(X, O_X)` is an isomorphism.

This is the step `K = H⁰(E, O_E)` for an elliptic curve `E` over `K` in the proof of Theorem 2.6
in B. Conrad, *Minimal models for elliptic curves* (21 November 2015), p. 3. -/
theorem isIso_appTop_of_isIntegral_of_universallyClosed {K : Type u} [Field K] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed f]
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    IsIso ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop) := by
  set φ := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop with hφ
  set σ := s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom with hσ
  -- `σ` is a left inverse of `φ`
  have hσφ : φ ≫ σ = 𝟙 _ := by
    rw [hφ, hσ, Category.assoc, ← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, hs]
    simp
  have hφinj : Function.Injective φ.hom := by
    intro a b hab
    have := congrArg σ.hom hab
    rwa [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, hσφ, CommRingCat.id_apply,
      CommRingCat.id_apply] at this
  -- `Γ(X, O_X)` is a field, so `σ` is injective, and `φ` is surjective
  have hfield : IsField Γ(X, ⊤) := isField_of_universallyClosed K f
  let := hfield.toField
  have hσinj : Function.Injective σ.hom := σ.hom.injective
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨hφinj, fun a => ⟨σ.hom a, hσinj ?_⟩⟩
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, hσφ, Category.comp_id]

end AlgebraicGeometry
