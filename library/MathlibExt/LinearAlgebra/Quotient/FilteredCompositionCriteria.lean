/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionExactness
public import Mathlib.Tactic

/-!
# Lifting and strictness criteria for filtered composition

The residual quotient vanishes exactly when every composite preimage is a
sum of a first-map preimage and a composite-kernel element. This is also
the surjectivity criterion for O(f) → O(g ∘ f). If f is strict, it is the
strictness criterion for the composite. Injectivity of g on G gives a
separate injectivity criterion for the comparison map.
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

/-- A residual representative is zero precisely when it belongs to S + D₂. -/
theorem compositionResidual_mk_eq_zero (x : H.comap (g.comp f)) :
    (Submodule.Quotient.mk x : f.CompositionResidual g F G H) = 0 ↔
      (x : M) ∈ G.comap f ⊔ (F ⊔ (g.comp f).ker) := by
  exact Submodule.Quotient.mk_eq_zero _

/-- The residual quotient has one element precisely when its denominator equals T. -/
theorem compositionResidual_subsingleton_iff :
    Subsingleton (f.CompositionResidual g F G H) ↔
      H.comap (g.comp f) = G.comap f ⊔ (F ⊔ (g.comp f).ker) := by
  constructor
  · intro hz
    apply le_antisymm
    · intro x hx
      exact (f.compositionResidual_mk_eq_zero g F G H ⟨x, hx⟩).mp
        (hz.elim _ _)
    · exact f.filteredCompositionImage_le_preimage g F G H hF hG
  · intro he
    refine ⟨?_⟩
    intro x y
    obtain ⟨a, rfl⟩ :=
      ((G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap
        (H.comap (g.comp f)).subtype).mkQ_surjective x
    obtain ⟨b, rfl⟩ :=
      ((G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap
        (H.comap (g.comp f)).subtype).mkQ_surjective y
    exact ((f.compositionResidual_mk_eq_zero g F G H a).mpr
      (he ▸ a.property)).trans
        ((f.compositionResidual_mk_eq_zero g F G H b).mpr (he ▸ b.property)).symm

/-- Compatibility expresses residual vanishing without the redundant F summand. -/
theorem compositionResidual_subsingleton_iff_preimage :
    Subsingleton (f.CompositionResidual g F G H) ↔
      H.comap (g.comp f) = G.comap f ⊔ (g.comp f).ker := by
  rw [f.compositionResidual_subsingleton_iff g F G H hF hG,
    f.filteredCompositionImage_eq g F G hF]

/-- The comparison map is surjective exactly when the residual quotient vanishes. -/
theorem compositionObstructionMap_surjective_iff :
    Function.Surjective (f.compositionObstructionMap g F G H hG) ↔
      Subsingleton (f.CompositionResidual g F G H) := by
  constructor
  · intro hs
    have hz : ∀ x : f.CompositionResidual g F G H, x = 0 := by
      intro x
      obtain ⟨y, rfl⟩ := f.compositionResidualProjection_surjective g F G H x
      obtain ⟨z, rfl⟩ := hs y
      exact congrArg (fun a => a z)
        (f.compositionObstructionMap_residualProjection g F G H hG)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro hz x
    have hx : x ∈ (f.compositionResidualProjection g F G H).ker := hz.elim _ _
    rw [← f.compositionObstructionMap_range_eq_kernel g F G H hF hG] at hx
    exact hx

/-- When f is strict, the composite is strict exactly when the composition residual vanishes. -/
theorem isStrictAt_comp_iff_residual (hf : f.IsStrictAt F G) :
    (g.comp f).IsStrictAt F H ↔ Subsingleton (f.CompositionResidual g F G H) := by
  have hs : G.comap f = F ⊔ f.ker :=
    (f.isStrictAt_iff_preimage_eq_sup F G hF).mp hf
  have hden : G.comap f ⊔ (F ⊔ (g.comp f).ker) = F ⊔ (g.comp f).ker := by
    apply sup_eq_right.mpr
    rw [hs]
    exact f.filteredCompositionDenominator_le g F
  rw [(g.comp f).isStrictAt_iff_preimage_eq_sup F H
    (f.filteredCompositionSource_le g F G H hF hG),
    f.compositionResidual_subsingleton_iff g F G H hF hG, hden]

/-- Strictness of f reduces strictness of the composite to an element-lifting criterion. -/
theorem isStrictAt_comp_iff_lift_mod_kernel (hf : f.IsStrictAt F G) :
    (g.comp f).IsStrictAt F H ↔
      ∀ x : M, g (f x) ∈ H →
        ∃ a : M, f a ∈ G ∧ ∃ b : M, g (f b) = 0 ∧ a + b = x := by
  rw [f.isStrictAt_comp_iff_residual g F G H hF hG hf,
    f.compositionResidual_subsingleton_iff_preimage g F G H hF hG]
  constructor
  · intro he x hx
    have hm : x ∈ G.comap f ⊔ (g.comp f).ker := he ▸ hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
    exact ⟨a, ha, b, hb, hab⟩
  · intro hl
    apply le_antisymm
    · intro x hx
      obtain ⟨a, ha, b, hb, hab⟩ := hl x hx
      exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, hab⟩
    · apply sup_le (f.filteredCompositionPreimage_le g G H hG)
      intro x hx
      change g (f x) ∈ H
      change g (f x) = 0 at hx
      rw [hx]
      exact H.zero_mem

/-- Injectivity of g on G identifies the restricted first and composite denominators. -/
theorem compositionDenominator_eq_of_restriction_injective
    (hg : ∀ y : N, y ∈ G → g y = 0 → y = 0) :
    (F ⊔ f.ker).comap (G.comap f).subtype =
      (F ⊔ (g.comp f).ker).comap (G.comap f).subtype := by
  apply le_antisymm (Submodule.comap_mono (f.filteredCompositionDenominator_le g F))
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  have hfb : f b ∈ G := by
    have he : f b = f (x : M) - f a := by rw [← hab, f.map_add]; abel
    rw [he]
    exact G.sub_mem x.property (hF ha)
  have hb0 : f b = 0 := hg (f b) hfb hb
  exact Submodule.mem_sup.mpr ⟨a, ha, b, hb0, hab⟩

/-- Injectivity of g on G makes the comparison map injective. -/
theorem compositionObstructionMap_injective_of_restriction_injective
    (hg : ∀ y : N, y ∈ G → g y = 0 → y = 0) :
    Function.Injective (f.compositionObstructionMap g F G H hG) := by
  have hfactor := (f.compositionImageFactor_injective_iff g F G).mpr
    (f.compositionDenominator_eq_of_restriction_injective g F G hF hg)
  have hcell := (ModuleCat.mono_iff_injective
    (f.compositionCellRow g F G H hF hG).f).mp
      (f.compositionCellRow_shortExact g F G H hF hG).mono_f
  rw [f.compositionObstructionMap_factor g F G H hF hG]
  exact hcell.comp ((f.compositionImageEquiv g F G).injective.comp hfactor)

/-- Injectivity on G and residual vanishing make the comparison an isomorphism of modules. -/
def compositionObstructionEquiv_of_restriction_injective
    (hg : ∀ y : N, y ∈ G → g y = 0 → y = 0)
    (hl : H.comap (g.comp f) = G.comap f ⊔ (g.comp f).ker) :
    f.StrictnessObstruction F G ≃ₗ[R] (g.comp f).StrictnessObstruction F H :=
  LinearEquiv.ofBijective (f.compositionObstructionMap g F G H hG)
    ⟨f.compositionObstructionMap_injective_of_restriction_injective g F G H hF hG hg,
      (f.compositionObstructionMap_surjective_iff g F G H hF hG).mpr
        ((f.compositionResidual_subsingleton_iff_preimage g F G H hF hG).mpr hl)⟩

end LinearMap
