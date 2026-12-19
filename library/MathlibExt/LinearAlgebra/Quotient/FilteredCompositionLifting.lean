/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCriteria

/-!
# Structural conditions giving composition lifts

A strict right arrow and coverage of G by the image of f lift every
composite preimage through f⁻¹(G), modulo ker(g ∘ f). Global injectivity of
the right arrow gives another lifting condition. These conditions make the
composition comparison surjective, and give strict composites when f is
strict. The lifting property follows from image, kernel and filtration data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)

/-- Coverage of G and strictness of g lift a composite preimage modulo the composite kernel. -/
theorem compositionLift_of_middleCovered
    (hcover : G ≤ f.range) (hg : g.IsStrictAt G H)
    (x : M) (hx : g (f x) ∈ H) :
    ∃ a : M, f a ∈ G ∧ ∃ b : M, g (f b) = 0 ∧ a + b = x := by
  have he : H.comap g = G ⊔ g.ker :=
    (g.isStrictAt_iff_preimage_eq_sup G H hG).mp hg
  have hfx : f x ∈ G ⊔ g.ker := he ▸ hx
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hfx
  obtain ⟨a, ha⟩ := hcover hy
  refine ⟨a, ha ▸ hy, x - a, ?_, ?_⟩
  · rw [f.map_sub, g.map_sub, ha, ← hyz, g.map_add]
    change g z = 0 at hz
    rw [hz]
    simp
  · abel

/-- The composition residual vanishes under middle-image coverage and right strictness. -/
theorem compositionResidual_subsingleton_of_middleCovered
    (hcover : G ≤ f.range) (hg : g.IsStrictAt G H) :
    Subsingleton (f.CompositionResidual g F G H) := by
  apply (f.compositionResidual_subsingleton_iff g F G H hF hG).mpr
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ :=
      f.compositionLift_of_middleCovered g G H hG hcover hg x hx
    exact Submodule.mem_sup.mpr
      ⟨a, ha, b, (le_sup_right : (g.comp f).ker ≤ F ⊔ (g.comp f).ker) hb, hab⟩
  · exact f.filteredCompositionImage_le_preimage g F G H hF hG

/-- The comparison is surjective under middle-image coverage and right strictness. -/
theorem compositionComparison_surjective_of_middleCovered
    (hcover : G ≤ f.range) (hg : g.IsStrictAt G H) :
    Function.Surjective (f.compositionObstructionMap g F G H hG) :=
  (f.compositionObstructionMap_surjective_iff g F G H hF hG).mpr
    (f.compositionResidual_subsingleton_of_middleCovered g F G H hF hG hcover hg)

/-- Two strict maps compose strictly when f covers the middle filtration. -/
theorem strict_comp_of_middleCovered
    (hf : f.IsStrictAt F G) (hg : g.IsStrictAt G H) (hcover : G ≤ f.range) :
    (g.comp f).IsStrictAt F H :=
  (f.isStrictAt_comp_iff_residual g F G H hF hG hf).mpr
    (f.compositionResidual_subsingleton_of_middleCovered g F G H hF hG hcover hg)

/-- Surjectivity of f supplies middle-filtration coverage. -/
theorem strict_comp_of_left_surjective
    (hf : f.IsStrictAt F G) (hg : g.IsStrictAt G H) (hs : Function.Surjective f) :
    (g.comp f).IsStrictAt F H := by
  apply f.strict_comp_of_middleCovered g F G H hF hG hf hg
  rw [LinearMap.range_eq_top.mpr hs]
  exact le_top

/-- A strict injective right map identifies its target preimage with G. -/
theorem compositionPreimage_eq_of_right_injective
    (hg : g.IsStrictAt G H) (hi : Function.Injective g) :
    H.comap (g.comp f) = G.comap f := by
  have he : H.comap g = G :=
    (g.isStrictAt_iff_preimage_eq_of_injective G H hG hi).mp hg
  simpa only [Submodule.comap_comap] using congrArg (fun S => S.comap f) he

/-- The composition residual vanishes for a strict injective right map. -/
theorem compositionResidual_subsingleton_of_right_injective
    (hg : g.IsStrictAt G H) (hi : Function.Injective g) :
    Subsingleton (f.CompositionResidual g F G H) := by
  apply (f.compositionResidual_subsingleton_iff g F G H hF hG).mpr
  have he := f.compositionPreimage_eq_of_right_injective g G H hG hg hi
  rw [he]
  symm
  apply sup_eq_left.mpr
  rw [← he]
  exact f.filteredCompositionDenominator_le_preimage g F G H hF hG

/-- A strict injective right arrow preserves strictness under composition. -/
theorem strict_comp_of_right_injective
    (hf : f.IsStrictAt F G) (hg : g.IsStrictAt G H) (hi : Function.Injective g) :
    (g.comp f).IsStrictAt F H :=
  (f.isStrictAt_comp_iff_residual g F G H hF hG hf).mpr
    (f.compositionResidual_subsingleton_of_right_injective g F G H hF hG hg hi)

/-- A strict injective right arrow gives an isomorphism on strictness obstruction modules. -/
def compositionObstructionEquiv_of_right_injective
    (hg : g.IsStrictAt G H) (hi : Function.Injective g) :
    f.StrictnessObstruction F G ≃ₗ[R] (g.comp f).StrictnessObstruction F H := by
  apply f.compositionObstructionEquiv_of_restriction_injective g F G H hF hG
  · intro y hy hzero
    apply hi
    simpa only [g.map_zero] using hzero
  · exact (f.compositionResidual_subsingleton_iff_preimage g F G H hF hG).mp
      (f.compositionResidual_subsingleton_of_right_injective g F G H hF hG hg hi)

end LinearMap
