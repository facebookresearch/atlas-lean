/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelCoefficientNaturality
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelReindex

/-!
# Coefficients on filtration diagrams of composition cokernels

Coefficient operators preserving every filtration level give natural
endomorphisms of the actual cokernel diagram. The residual diagram has the
corresponding action through its canonical isomorphism. Both actions retain
the order of multiplication and commute with a monotone change of indices.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM uN uP uI uJ

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N) (H : I → Submodule R P)
  (mF : Monotone F) (mG : Monotone G) (mH : Monotone H)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (θP : B →+* Module.End R P)
  (hθf : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hθg : ∀ b, g.comp (θN b) = (θP b).comp g)
  (hF : ∀ b i, F i ≤ (F i).comap (θM b))
  (hG : ∀ b i, G i ≤ (G i).comap (θN b))
  (hH : ∀ b i, H i ≤ (H i).comap (θP b))
  (hsource : ∀ i, F i ≤ (G i).comap f)
  (hcomp : ∀ i, G i ≤ (H i).comap g)

/-- Coefficient actions are natural across all original filtration refinements. -/
def compositionCokernelCoefficientNatTrans (b : B) :
    f.compositionCokernelDiagram g F G H mF mG mH hcomp ⟶
      f.compositionCokernelDiagram g F G H mF mG mH hcomp where
  app i := ModuleCat.ofHom
    (f.compositionCokernelCoefficientRepresentation g (F i) (G i) (H i) θM θN θP
      hθf hθg (fun c => hF c i) (fun c => hG c i) (fun c => hH c i)
      (hsource i) (hcomp i) b)
  naturality {i j} hij := by
    let S := f.compositionLevelSquare g F G H mF mG mH (leOfHom hij)
    have hM : ∀ c, S.source.comp (θM c) = (θM c).comp S.source := by
      intro c
      change (LinearMap.id : M →ₗ[R] M).comp (θM c) = (θM c).comp LinearMap.id
      rfl
    have hN : ∀ c, S.middle.comp (θN c) = (θN c).comp S.middle := by
      intro c
      change (LinearMap.id : N →ₗ[R] N).comp (θN c) = (θN c).comp LinearMap.id
      rfl
    have hP : ∀ c, S.target.comp (θP c) = (θP c).comp S.target := by
      intro c
      change (LinearMap.id : P →ₗ[R] P).comp (θP c) = (θP c).comp LinearMap.id
      rfl
    exact (S.cokernelMap_coefficient θM θN θP θM θN θP hθf hθg hθf hθg
      (fun c => hF c i) (fun c => hG c i) (fun c => hH c i)
      (fun c => hF c j) (fun c => hG c j) (fun c => hH c j)
      (hsource i) (hcomp i) (hsource j) (hcomp j) hM hN hP b).symm

/-- The coefficient unit is the identity natural transformation. -/
theorem compositionCokernelCoefficientNatTrans_one :
    f.compositionCokernelCoefficientNatTrans g F G H mF mG mH θM θN θP
      hθf hθg hF hG hH hsource hcomp 1 = 𝟙 _ := by
  apply NatTrans.ext
  intro i
  exact f.compositionCokernelCoefficientRepresentation_one g (F i) (G i) (H i)
    θM θN θP hθf hθg (fun c => hF c i) (fun c => hG c i) (fun c => hH c i)
    (hsource i) (hcomp i)

/-- Multiplication acts on the diagram with the right coefficient applied first. -/
theorem compositionCokernelCoefficientNatTrans_mul (a b : B) :
    f.compositionCokernelCoefficientNatTrans g F G H mF mG mH θM θN θP
        hθf hθg hF hG hH hsource hcomp (a * b) =
      f.compositionCokernelCoefficientNatTrans g F G H mF mG mH θM θN θP
          hθf hθg hF hG hH hsource hcomp b ≫
        f.compositionCokernelCoefficientNatTrans g F G H mF mG mH θM θN θP
          hθf hθg hF hG hH hsource hcomp a := by
  apply NatTrans.ext
  intro i
  exact f.compositionCokernelCoefficientRepresentation_mul g (F i) (G i) (H i)
    θM θN θP hθf hθg (fun c => hF c i) (fun c => hG c i) (fun c => hH c i)
    (hsource i) (hcomp i) a b

/-- The canonical residual diagram inherits the same coefficient action. -/
def compositionResidualCoefficientNatTrans (b : B) :
    f.compositionResidualDiagram g F G H mF mG mH ⟶
      f.compositionResidualDiagram g F G H mF mG mH :=
  (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource).inv ≫
    f.compositionCokernelCoefficientNatTrans g F G H mF mG mH θM θN θP
      hθf hθg hF hG hH hsource hcomp b ≫
    (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource).hom

/-- The residual action is the original residual representation at each level. -/
theorem compositionResidualCoefficientNatTrans_app (b : B) (i : I) :
    (f.compositionResidualCoefficientNatTrans g F G H mF mG mH θM θN θP
      hθf hθg hF hG hH hsource hcomp b).app i =
      ModuleCat.ofHom
        (f.compositionResidualRepresentation g (F i) (G i) (H i) θM θN θP
          hθf hθg (fun c => hF c i) (fun c => hG c i) (fun c => hH c i) b) := by
  change (f.compositionResidualCokernelIso g (F i) (G i) (H i)
      (hsource i) (hcomp i)).inv ≫
      ModuleCat.ofHom
        (f.compositionCokernelCoefficientRepresentation g (F i) (G i) (H i) θM θN θP
          hθf hθg (fun c => hF c i) (fun c => hG c i) (fun c => hH c i)
          (hsource i) (hcomp i) b) ≫
      (f.compositionResidualCokernelIso g (F i) (G i) (H i)
        (hsource i) (hcomp i)).hom = _
  rw [← Category.assoc, compositionResidualCokernelIso_inv_coefficient,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The residual isomorphism intertwines both coefficient actions as diagrams. -/
theorem compositionCokernelResidualNatIso_coefficient (b : B) :
    f.compositionCokernelCoefficientNatTrans g F G H mF mG mH θM θN θP
        hθf hθg hF hG hH hsource hcomp b ≫
        (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource).hom =
      (f.compositionCokernelResidualNatIso g F G H mF mG mH hcomp hsource).hom ≫
        f.compositionResidualCoefficientNatTrans g F G H mF mG mH θM θN θP
          hθf hθg hF hG hH hsource hcomp b := by
  simp only [compositionResidualCoefficientNatTrans, Iso.hom_inv_id_assoc]

/-- Coefficient actions commute with a monotone change of filtration indices. -/
theorem compositionCokernelCoefficientNatTrans_reindex
    {J : Type uJ} [Preorder J] (r : J → I) (hr : Monotone r) (b : B) :
    (f.compositionCokernelReindexIso g F G H mF mG mH hcomp r hr).hom ≫
        Functor.whiskerLeft hr.functor
          (f.compositionCokernelCoefficientNatTrans g F G H mF mG mH θM θN θP
            hθf hθg hF hG hH hsource hcomp b) =
      f.compositionCokernelCoefficientNatTrans g (F ∘ r) (G ∘ r) (H ∘ r)
          (mF.comp hr) (mG.comp hr) (mH.comp hr) θM θN θP hθf hθg
          (fun c j => hF c (r j)) (fun c j => hG c (r j)) (fun c j => hH c (r j))
          (fun j => hsource (r j)) (fun j => hcomp (r j)) b ≫
        (f.compositionCokernelReindexIso g F G H mF mG mH hcomp r hr).hom := by
  apply NatTrans.ext
  intro j
  change (𝟙 _) ≫ ModuleCat.ofHom
      (f.compositionCokernelCoefficientRepresentation g (F (r j)) (G (r j)) (H (r j))
        θM θN θP hθf hθg (fun c => hF c (r j)) (fun c => hG c (r j))
        (fun c => hH c (r j)) (hsource (r j)) (hcomp (r j)) b) =
    ModuleCat.ofHom
      (f.compositionCokernelCoefficientRepresentation g (F (r j)) (G (r j)) (H (r j))
        θM θN θP hθf hθg (fun c => hF c (r j)) (fun c => hG c (r j))
        (fun c => hH c (r j)) (hsource (r j)) (hcomp (r j)) b) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

end LinearMap
