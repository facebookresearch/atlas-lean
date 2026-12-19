/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedActionMaps

/-!
# Algebra equivalences on ideal-power quotient coefficients

A `k`-algebra equivalence carrying `I` onto `J` induces linear equivalences of
all their ideal-power quotients. The inverse is induced by the inverse
algebra map. These equivalences preserve multiplication, and intertwine monoid
actions whenever the original algebra equivalence does.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR uS uG

namespace Representation.StableIdealPowerProducts

open scoped TensorProduct

variable (k : Type uK) [CommRing k]
  {R : Type uR} [CommRing R] [Algebra k R]
  {S : Type uS} [CommRing S] [Algebra k S]
  (f : R ≃ₐ[k] S) (I : Ideal R) (J : Ideal S)
  (hIJ : Ideal.map f.toRingHom I = J)

private theorem inverse_image_le : Ideal.map f.symm.toRingHom J ≤ I := by
  rw [← hIJ, Ideal.map_map]
  have he : f.symm.toRingHom.comp f.toRingHom = RingHom.id R := by
    ext x
    exact f.symm_apply_apply x
  simpa only [he, Ideal.map_id] using (le_refl I)

/-- The equivalence of quotient coefficients induced by an algebra equivalence carrying
 the source ideal onto the target ideal. -/
def gradedEquiv (n : ℕ) : gradedPiece k I n ≃ₗ[k] gradedPiece k J n where
  __ := gradedMap k f.toAlgHom I J hIJ.le n
  invFun := gradedMap k f.symm.toAlgHom J I (by exact inverse_image_le k f I J hIJ) n
  left_inv := by
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    simp only [gradedMap_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    simpa only [powerMap_val] using f.symm_apply_apply (x : R)
  right_inv := by
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    simp only [gradedMap_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    simpa only [powerMap_val] using f.apply_symm_apply (x : S)

/-- A quotient representative is carried to the class of its algebra-equivalence image. -/
@[simp] theorem gradedEquiv_mk (n : ℕ) (x : powerSubmodule k I n) :
    gradedEquiv k f I J hIJ n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (powerMap k f.toAlgHom I J hIJ.le n x) := rfl

/-- The induced quotient equivalences preserve ideal-power multiplication. -/
theorem gradedEquiv_product (a b : ℕ) :
    (gradedEquiv k f I J hIJ (a + b)).toLinearMap.comp (gradedProduct k I a b) =
      (gradedProduct k J a b).comp
        (TensorProduct.map (gradedEquiv k f I J hIJ a).toLinearMap
          (gradedEquiv k f I J hIJ b).toLinearMap) :=
  gradedMap_product k f.toAlgHom I J hIJ.le a b

variable {G : Type uG} [Monoid G]

/-- An algebra equivalence compatible with the actions induces an equivalence of the
 ideal-power quotient representations. -/
def gradedActionEquiv (α : G →* (R ≃ₐ[k] R)) (β : G →* (S ≃ₐ[k] S))
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)
    (hJ : ∀ g : G, ∀ ⦃x : S⦄, x ∈ J → β g x ∈ J)
    (hf : ∀ g : G, ∀ x : R, f (α g x) = β g (f x)) (n : ℕ) :
    (gradedAction α I hI n).Equiv (gradedAction β J hJ n) :=
  Representation.Equiv.mk (gradedEquiv k f I J hIJ n) (fun g =>
    (gradedMapIntertwining k α β I J hI hJ f.toAlgHom hIJ.le
      (MonoidHom.id G) hf n).isIntertwining' g)

end Representation.StableIdealPowerProducts
