/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedActionMaps
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Functors of ideal-power quotient coefficients

For fixed ideal degree, ideal inclusions form a functor to `k`-modules. Restricting
to ideals stable under an algebra-automorphism action gives a functor to the
representations of that monoid. Its morphisms are the quotient maps induced
by inclusion; their identity and composition laws are those of these maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR uG

namespace Representation.StableIdealPowerProducts

open CategoryTheory

variable (k : Type uK) [CommRing k] (R : Type uR) [CommRing R] [Algebra k R]

/-- The degree-`n` ideal-power quotient as a functor of the ideal under inclusion. -/
def gradedCoefficientFunctor (n : ℕ) : Ideal R ⥤ ModuleCat.{uR} k where
  obj I := ModuleCat.of k (gradedPiece k I n)
  map {I J} h := ModuleCat.ofHom (gradedInclusion k I J h.le n)
  map_id I := by
    apply ModuleCat.hom_ext
    exact gradedInclusion_refl k I n
  map_comp {I J K} h h' := by
    apply ModuleCat.hom_ext
    exact (gradedInclusion_comp k I J h.le K h'.le n).symm

/-- The underlying module map of the ideal-inclusion coefficient functor. -/
@[simp] theorem gradedCoefficientFunctor_map {I J : Ideal R} (h : I ⟶ J) (n : ℕ) :
    ((gradedCoefficientFunctor k R n).map h).hom = gradedInclusion k I J h.le n := rfl

variable {G : Type uG} [Monoid G] (α : G →* (R ≃ₐ[k] R))

/-- Ideals preserved by the given algebra-automorphism action. -/
abbrev StableIdeals := {I : Ideal R // ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I}

/-- The degree-`n` quotient representation as a functor of a stable ideal. -/
def stableGradedCoefficientFunctor (n : ℕ) : StableIdeals k R α ⥤ Rep.{uR} k G where
  obj I := Rep.of (gradedAction α I.val I.property n)
  map {I J} h := Rep.ofHom
    (gradedInclusionIntertwining k α I.val J.val I.property J.property h.le n)
  map_id I := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact gradedInclusion_refl k I.val n
  map_comp {I J K} h h' := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact (gradedInclusion_comp k I.val J.val h.le K.val h'.le n).symm

/-- The underlying linear map of the stable-ideal coefficient functor is the quotient
 inclusion map. -/
@[simp] theorem stableGradedCoefficientFunctor_map
    {I J : StableIdeals k R α} (h : I ⟶ J) (n : ℕ) :
    ((stableGradedCoefficientFunctor k R α n).map h).hom.toLinearMap =
      gradedInclusion k I.val J.val h.le n := rfl

end Representation.StableIdealPowerProducts
