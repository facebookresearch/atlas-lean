/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedAlgebraMaps
public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Equivariant coefficient maps on ideal-power quotients

Let groups or monoids act by algebra automorphisms preserving the ideals under
consideration. An algebra map intertwining the actions, possibly after restriction
along a monoid homomorphism, induces an intertwining map on every ideal-power
quotient. The degree-zero unit class is invariant and its scalar map intertwines
the trivial coefficient action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR uS uG uH

namespace Representation.StableIdealPowerProducts

variable (k : Type uK) [CommRing k]
  {R : Type uR} [CommRing R] [Algebra k R]
  {S : Type uS} [CommRing S] [Algebra k S]
  {G : Type uG} [Monoid G] {H : Type uH} [Monoid H]

/-- An equivariant algebra coefficient map induces an intertwining map on ideal-power
 quotients, with source action restricted along `φ`. -/
def gradedMapIntertwining
    (α : G →* (R ≃ₐ[k] R)) (β : H →* (S ≃ₐ[k] S))
    (I : Ideal R) (J : Ideal S)
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)
    (hJ : ∀ h : H, ∀ ⦃x : S⦄, x ∈ J → β h x ∈ J)
    (f : R →ₐ[k] S) (hIJ : Ideal.map f.toRingHom I ≤ J)
    (φ : H →* G) (hf : ∀ h : H, ∀ x : R, f (α (φ h) x) = β h (f x)) (n : ℕ) :
    ((gradedAction α I hI n).comp φ).IntertwiningMap (gradedAction β J hJ n) where
  toLinearMap := gradedMap k f I J hIJ n
  isIntertwining' h := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, gradedAction,
      Subrepresentation.quotient_apply_mk, gradedMap_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    simpa only [powerMap_val] using hf h (x : R)

/-- Inclusion of stable ideals induces an intertwining map for the same algebra action. -/
def gradedInclusionIntertwining (α : G →* (R ≃ₐ[k] R)) (I J : Ideal R)
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)
    (hJ : ∀ g : G, ∀ ⦃x : R⦄, x ∈ J → α g x ∈ J)
    (hIJ : I ≤ J) (n : ℕ) :
    (gradedAction α I hI n).IntertwiningMap (gradedAction α J hJ n) where
  toLinearMap := gradedInclusion k I J hIJ n
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    rfl

/-- Transport of ideal degree commutes with the action on quotient classes. -/
theorem gradedCast_action (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)
    {a b : ℕ} (h : a = b) (g : G) (x : gradedPiece k I a) :
    gradedCast k I h (gradedAction α I hI a g x) =
      gradedAction α I hI b g (gradedCast k I h x) := by
  cases h
  rfl

/-- Equality transport in ideal degree is an intertwining coefficient map. -/
def gradedCastIntertwining (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I) {a b : ℕ} (h : a = b) :
    (gradedAction α I hI a).IntertwiningMap (gradedAction α I hI b) where
  toLinearMap := gradedCast k I h
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact gradedCast_action k α I hI h g x

/-- The degree-zero unit class is fixed by the induced action. -/
theorem gradedOne_fixed (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I) (g : G) :
    gradedAction α I hI 0 g (oneClass k I) = oneClass k I := by
  rw [oneClass]
  simp only [gradedAction, Subrepresentation.quotient_apply_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change α g (1 : R) = 1
  exact (α g).map_one

/-- The scalar unit map intertwines the trivial action on `k` with the quotient action. -/
def gradedUnitIntertwining (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I) :
    (Representation.trivial k G k).IntertwiningMap (gradedAction α I hI 0) where
  toLinearMap := unitMap k I
  isIntertwining' g := by
    apply LinearMap.ext
    intro r
    change unitMap k I r = gradedAction α I hI 0 g (unitMap k I r)
    simp only [unitMap_apply, map_smul, gradedOne_fixed]

end Representation.StableIdealPowerProducts
