/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelFamilies

/-!
# Reindexing composition cokernel diagrams

A monotone change of filtration indices retains the chosen cokernel at each
index. The resulting diagram isomorphism commutes with the native projection
and the canonical residual isomorphism. Identity and successive changes of
indices retain these same component maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uN uP uI uJ uK

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N) (H : I → Submodule R P)
  (mF : Monotone F) (mG : Monotone G) (mH : Monotone H)
  (hcomp : ∀ i, G i ≤ (H i).comap g)
  {J : Type uJ} [Preorder J] (r : J → I) (hr : Monotone r)

/-- Reindexing the composite-obstruction diagram retains its original classes. -/
def compositionCompositeObstructionReindexIso :
    (g.comp f).strictnessObstructionDiagram (F ∘ r) (H ∘ r)
        (mF.comp hr) (mH.comp hr) ≅
      hr.functor ⋙ (g.comp f).strictnessObstructionDiagram F H mF mH :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j hij
    simp only [Category.id_comp, Category.comp_id]
    rfl)

/-- Reindexing the actual cokernel diagram has identity components. -/
def compositionCokernelReindexIso :
    f.compositionCokernelDiagram g (F ∘ r) (G ∘ r) (H ∘ r)
        (mF.comp hr) (mG.comp hr) (mH.comp hr) (fun j => hcomp (r j)) ≅
      hr.functor ⋙ f.compositionCokernelDiagram g F G H mF mG mH hcomp :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j hij
    simp only [Category.id_comp, Category.comp_id]
    rfl)

/-- The forward reindexing map retains each actual cokernel point. -/
@[simp]
theorem compositionCokernelReindexIso_hom_app (j : J) :
    (f.compositionCokernelReindexIso g F G H mF mG mH hcomp r hr).hom.app j = 𝟙 _ := rfl

/-- The inverse reindexing map also retains each actual cokernel point. -/
@[simp]
theorem compositionCokernelReindexIso_inv_app (j : J) :
    (f.compositionCokernelReindexIso g F G H mF mG mH hcomp r hr).inv.app j = 𝟙 _ := rfl

/-- The native cokernel projection commutes with a change of filtration indices. -/
theorem compositionCokernelProjection_reindex :
    (f.compositionCompositeObstructionReindexIso g F H mF mH r hr).hom ≫
        Functor.whiskerLeft hr.functor
          (f.compositionCokernelProjection g F G H mF mG mH hcomp) =
      f.compositionCokernelProjection g (F ∘ r) (G ∘ r) (H ∘ r)
          (mF.comp hr) (mG.comp hr) (mH.comp hr) (fun j => hcomp (r j)) ≫
        (f.compositionCokernelReindexIso g F G H mF mG mH hcomp r hr).hom := by
  apply NatTrans.ext
  intro j
  change (𝟙 _) ≫ cokernel.π (ModuleCat.ofHom
      (f.compositionObstructionMap g (F (r j)) (G (r j)) (H (r j)) (hcomp (r j)))) =
    cokernel.π (ModuleCat.ofHom
      (f.compositionObstructionMap g (F (r j)) (G (r j)) (H (r j)) (hcomp (r j)))) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The residual identification commutes with the same change of indices. -/
theorem compositionCokernelResidualNatIso_reindex
    (hsource : ∀ i, F i ≤ (G i).comap f) :
    (f.compositionCokernelReindexIso g F G H mF mG mH hcomp r hr).hom ≫
        Functor.whiskerLeft hr.functor
          (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource).hom =
      (f.compositionCokernelResidualNatIso g (F ∘ r) (G ∘ r) (H ∘ r)
        (mF.comp hr) (mG.comp hr) (mH.comp hr)
        (fun j => hcomp (r j)) (fun j => hsource (r j))).hom ≫
        (f.compositionResidualReindexIso g F G H mF mG mH r hr).hom := by
  apply NatTrans.ext
  intro j
  change (𝟙 _) ≫
      (f.compositionResidualCokernelIso g (F (r j)) (G (r j)) (H (r j))
        (hsource (r j)) (hcomp (r j))).hom =
    (f.compositionResidualCokernelIso g (F (r j)) (G (r j)) (H (r j))
      (hsource (r j)) (hcomp (r j))).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The identity change of filtration indices is the identity cokernel isomorphism. -/
theorem compositionCokernelReindexIso_identity :
    f.compositionCokernelReindexIso g F G H mF mG mH hcomp (fun i => i) monotone_id =
      Iso.refl (f.compositionCokernelDiagram g F G H mF mG mH hcomp) := by
  apply Iso.ext
  apply NatTrans.ext
  intro i
  rfl

/-- Two successive reindexings retain the same canonical cokernel components. -/
theorem compositionCokernelReindexIso_comp
    {K : Type uK} [Preorder K] (s : K → J) (hs : Monotone s) :
    f.compositionCokernelReindexIso g F G H mF mG mH hcomp (r ∘ s) (hr.comp hs) =
      f.compositionCokernelReindexIso g (F ∘ r) (G ∘ r) (H ∘ r)
          (mF.comp hr) (mG.comp hr) (mH.comp hr) (fun j => hcomp (r j)) s hs ≪≫
        isoWhiskerLeft hs.functor
          (f.compositionCokernelReindexIso g F G H mF mG mH hcomp r hr) := by
  apply Iso.ext
  apply NatTrans.ext
  intro k
  change (𝟙 _) = (𝟙 _) ≫ (𝟙 _)
  rw [Category.id_comp]

end LinearMap
