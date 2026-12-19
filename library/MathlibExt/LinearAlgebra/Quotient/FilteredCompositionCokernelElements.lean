/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernel
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Representatives in the composition-comparison cokernel

The chosen cokernel class of a represented element of O(g∘f) is identified
with its residual quotient class. This gives both directions of the chart,
a zero-class test and representatives for every chosen cokernel element.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)

/-- The cokernel isomorphism sends the chosen cokernel class of x to the
class of x in the residual quotient.
-/
theorem compositionResidualCokernelIso_apply_π_mk (x : H.comap (g.comp f)) :
    (f.compositionResidualCokernelIso g F G H hF hG).hom.hom
        ((cokernel.π (ModuleCat.ofHom
          (f.compositionObstructionMap g F G H hG))).hom (Submodule.Quotient.mk x)) =
      (Submodule.Quotient.mk x : f.CompositionResidual g F G H) := by
  have h := congrArg
    (fun k : ModuleCat.of R ((g.comp f).StrictnessObstruction F H) ⟶
        ModuleCat.of R (f.CompositionResidual g F G H) => k.hom (Submodule.Quotient.mk x))
    (f.compositionResidualCokernelIso_π g F G H hF hG)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    compositionResidualProjection_mk] using h

/-- The inverse chart sends a residual representative to its chosen
cokernel class, using the same representative in O(g∘f).
-/
theorem compositionResidualCokernelIso_inv_apply_mk (x : H.comap (g.comp f)) :
    (f.compositionResidualCokernelIso g F G H hF hG).inv.hom
        (Submodule.Quotient.mk x) =
      (cokernel.π (ModuleCat.ofHom
        (f.compositionObstructionMap g F G H hG))).hom (Submodule.Quotient.mk x) := by
  have h := congrArg
    (fun k : ModuleCat.of R ((g.comp f).StrictnessObstruction F H) ⟶
        cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) =>
      k.hom (Submodule.Quotient.mk x))
    (f.compositionResidualCokernelIso_π_inv g F G H hF hG)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    compositionResidualProjection_mk] using h

/-- A represented cokernel class is zero exactly when x belongs to
S + F + ker(g∘f), with S = f⁻¹(G).
-/
theorem compositionCokernel_π_mk_eq_zero (x : H.comap (g.comp f)) :
    (cokernel.π (ModuleCat.ofHom
      (f.compositionObstructionMap g F G H hG))).hom (Submodule.Quotient.mk x) = 0 ↔
      (x : M) ∈ G.comap f ⊔ (F ⊔ (g.comp f).ker) := by
  have hi : Function.Injective
      (f.compositionResidualCokernelIso g F G H hF hG).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro hx
    have h := congrArg (f.compositionResidualCokernelIso g F G H hF hG).hom.hom hx
    rw [compositionResidualCokernelIso_apply_π_mk, map_zero] at h
    exact (f.compositionResidual_mk_eq_zero g F G H x).mp h
  · intro hx
    apply hi
    rw [compositionResidualCokernelIso_apply_π_mk, map_zero]
    exact (f.compositionResidual_mk_eq_zero g F G H x).mpr hx

/-- Every element of the chosen composition-comparison cokernel is the
cokernel projection of a represented element of O(g∘f).
-/
theorem compositionCokernel_exists_representative
    (y : cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) :
    ∃ x : H.comap (g.comp f),
      (cokernel.π (ModuleCat.ofHom
        (f.compositionObstructionMap g F G H hG))).hom (Submodule.Quotient.mk x) = y := by
  have hs : Function.Surjective
      (cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨a, ha⟩ := hs y
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨x, hx ▸ ha⟩

end LinearMap
