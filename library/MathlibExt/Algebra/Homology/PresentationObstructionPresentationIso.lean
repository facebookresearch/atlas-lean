/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationObstructionSourceNaturality

/-!
# Invariance under isomorphisms of presentations

An isomorphism of presentations gives inverse correction-cokernel maps by
contravariant source transport. The resulting isomorphism reflects the zero
obstruction class of an original stage lift. Its quotient component also gives
the corresponding equivalence of actual quotient-object liftability.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  {S T : ShortComplex D} {U V : D} (B : U ⟶ V)

/-- Inverse source maps give the complete obstruction isomorphism of a presentation isomorphism. -/
def presentationObstructionPresentationIso (e : S ≅ T) :
    cokernel (T.presentationCorrectionMap B) ≅ cokernel (S.presentationCorrectionMap B) where
  hom := presentationObstructionPullback B e.hom
  inv := presentationObstructionPullback B e.inv
  hom_inv_id := by
    rw [← presentationObstructionPullback_comp, Iso.inv_hom_id, presentationObstructionPullback_id]
  inv_hom_id := by
    rw [← presentationObstructionPullback_comp, Iso.hom_inv_id, presentationObstructionPullback_id]

/-- The obstruction isomorphism retains the actual quotient and middle presentation components. -/
theorem presentationObstructionPresentationIso_class (e : S ≅ T)
    (y : T.X₃ ⟶ V) (z : T.X₂ ⟶ U) (hz : z ≫ B = T.g ≫ y) :
    (presentationObstructionPresentationIso B e).hom (T.presentationObstructionClass B y z hz) =
      S.presentationObstructionClass B (e.hom.τ₃ ≫ y) (e.hom.τ₂ ≫ z)
        (by rw [Category.assoc, hz, ← Category.assoc, e.hom.comm₂₃, Category.assoc]) :=
  presentationObstructionPullback_class B e.hom y z hz

/-- A presentation isomorphism reflects zero complete obstruction, including all kernel
corrections. -/
theorem presentationObstructionPresentationIso_zero_iff (e : S ≅ T)
    (y : T.X₃ ⟶ V) (z : T.X₂ ⟶ U) (hz : z ≫ B = T.g ≫ y) :
    S.presentationObstructionClass B (e.hom.τ₃ ≫ y) (e.hom.τ₂ ≫ z)
        (by rw [Category.assoc, hz, ← Category.assoc, e.hom.comm₂₃, Category.assoc]) = 0 ↔
      T.presentationObstructionClass B y z hz = 0 := by
  constructor
  · intro h
    have hi := (ModuleCat.mono_iff_injective (presentationObstructionPresentationIso B e).hom).1
      (inferInstance : Mono (presentationObstructionPresentationIso B e).hom)
    apply hi
    rw [presentationObstructionPresentationIso_class, h, map_zero]
  · intro h
    rw [← presentationObstructionPresentationIso_class B e y z hz, h, map_zero]

/-- The quotient component of a presentation isomorphism preserves and reflects liftability. -/
theorem presentationIso_quotient_lift_iff (e : S ≅ T) (y : T.X₃ ⟶ V) :
    (∃ q : S.X₃ ⟶ U, q ≫ B = e.hom.τ₃ ≫ y) ↔
      ∃ q : T.X₃ ⟶ U, q ≫ B = y := by
  have h₃ : e.inv.τ₃ ≫ e.hom.τ₃ = 𝟙 T.X₃ :=
    congrArg (fun f => f.τ₃) e.inv_hom_id
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨e.inv.τ₃ ≫ q, ?_⟩
    rw [Category.assoc, hq, ← Category.assoc, h₃, Category.id_comp]
  · rintro ⟨q, hq⟩
    refine ⟨e.hom.τ₃ ≫ q, ?_⟩
    rw [Category.assoc, hq]

end CategoryTheory.ShortComplex
