/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionBounds

/-!
# The second-isomorphism image cell for filtered composition

The comparison from the obstruction of f to that of g ∘ f factors through
S/(S ∩ D₂). The second isomorphism theorem identifies this quotient with
(S + D₂)/D₂. Its map is the inclusion of represented elements of S.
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

/-- The comparison first quotients S by the larger kernel denominator D₂. -/
def compositionImageFactor :
    f.StrictnessObstruction F G →ₗ[R] f.CompositionImageQuotient g F G :=
  Submodule.factor (Submodule.comap_mono (f.filteredCompositionDenominator_le g F))

/-- The image factor preserves representatives of S. -/
theorem compositionImageFactor_mk (x : G.comap f) :
    f.compositionImageFactor g F G (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x : f.CompositionImageQuotient g F G) :=
  Submodule.factor_mk _ x

/-- The image factor is surjective. -/
theorem compositionImageFactor_surjective :
    Function.Surjective (f.compositionImageFactor g F G) :=
  Submodule.factor_surjective _

/-- Normalize the source denominator of the second isomorphism theorem. -/
theorem compositionImageDenominator_eq :
    (F ⊔ (g.comp f).ker).comap (G.comap f).subtype =
      (G.comap f).comap (G.comap f).subtype ⊓
        (F ⊔ (g.comp f).ker).comap (G.comap f).subtype := by
  rw [Submodule.comap_subtype_self, top_inf_eq]

/-- The second isomorphism theorem gives the comparison's image-cell isomorphism. -/
def compositionImageEquiv :
    f.CompositionImageQuotient g F G ≃ₗ[R] f.CompositionImageCell g F G :=
  (Submodule.quotEquivOfEq _ _ (f.compositionImageDenominator_eq g F G)).trans
    (LinearMap.quotientInfEquivSupQuotient
      (G.comap f) (F ⊔ (g.comp f).ker))

/-- The image isomorphism sends a class in S to its class in S + D₂. -/
theorem compositionImageEquiv_mk (x : G.comap f) :
    f.compositionImageEquiv g F G (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (⟨(x : M), (le_sup_left :
          G.comap f ≤ G.comap f ⊔ (F ⊔ (g.comp f).ker)) x.property⟩ :
          G.comap f ⊔ (F ⊔ (g.comp f).ker)) := by
  simp only [compositionImageEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotientInfEquivSupQuotient_apply_mk]
  all_goals rfl

/-- The kernel contribution and image factor form the nested quotient row inside S. -/
def compositionImageRow :
    CategoryTheory.ShortComplex (ModuleCat.{uM} R) :=
  CategoryTheory.ShortComplex.relativeSubmoduleRow
    (Submodule.comap_mono (f.filteredCompositionDenominator_le g F))

/-- The nested quotient row inside S is short exact. -/
theorem compositionImageRow_shortExact :
    (f.compositionImageRow g F G).ShortExact :=
  CategoryTheory.ShortComplex.relativeSubmoduleRow_shortExact _

/-- The first map of the image row sends a contribution representative to its obstruction class. -/
theorem compositionImageRow_f_mk
    (x : (F ⊔ (g.comp f).ker).comap (G.comap f).subtype) :
    (f.compositionImageRow g F G).f (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (x : G.comap f) : f.StrictnessObstruction F G) :=
  Submodule.relativeQuotientInclusion_mk _ x

/-- The final map of the image row is the image factor. -/
theorem compositionImageRow_g :
    (f.compositionImageRow g F G).g.hom = f.compositionImageFactor g F G := rfl

/-- A comparison representative is in the factor kernel exactly when it lies in D₂. -/
theorem compositionImageFactor_mk_eq_zero (x : G.comap f) :
    f.compositionImageFactor g F G (Submodule.Quotient.mk x) = 0 ↔
      (x : M) ∈ F ⊔ (g.comp f).ker := by
  rw [f.compositionImageFactor_mk]
  exact Submodule.Quotient.mk_eq_zero _

/-- The image factor is injective precisely when its two restricted denominators agree. -/
theorem compositionImageFactor_injective_iff :
    Function.Injective (f.compositionImageFactor g F G) ↔
      (F ⊔ f.ker).comap (G.comap f).subtype =
        (F ⊔ (g.comp f).ker).comap (G.comap f).subtype := by
  constructor
  · intro hi
    apply le_antisymm (Submodule.comap_mono (f.filteredCompositionDenominator_le g F))
    intro x hx
    have hz : f.compositionImageFactor g F G (Submodule.Quotient.mk x) =
        f.compositionImageFactor g F G 0 := by
      rw [map_zero]
      exact (f.compositionImageFactor_mk_eq_zero g F G x).mpr hx
    exact (Submodule.Quotient.mk_eq_zero _).mp (hi hz)
  · intro he
    intro x y hxy
    obtain ⟨a, rfl⟩ :=
      ((F ⊔ f.ker).comap (G.comap f).subtype).mkQ_surjective x
    obtain ⟨b, rfl⟩ :=
      ((F ⊔ f.ker).comap (G.comap f).subtype).mkQ_surjective y
    rw [f.compositionImageFactor_mk, f.compositionImageFactor_mk] at hxy
    apply (Submodule.Quotient.eq _).mpr
    rw [he]
    exact (Submodule.Quotient.eq _).mp hxy

end LinearMap
