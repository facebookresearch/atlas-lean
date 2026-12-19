/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExactFunctorConnecting
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaFunctor

/-!
# Exact postcomposition of ordinary right-derived connecting maps

For additive F and an exact additive target functor G, the canonical comparison
Rⁿ(F ⋙ G) ≅ G(RⁿF) transports the connecting morphism of every short exact
sequence to G applied to the original connecting morphism. The comparison uses
the same endpoint injective resolutions and mapped horseshoe boundary.

The forward and inverse squares hold in every degree, both on individual short
exact sequences and as identities of natural transformations. An arbitrary
natural transformation between exact target functors commutes with these
squares through the canonical derived coefficient maps.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- For any short exact sequence S, the forward comparison in degree n followed
by G of its original boundary equals the composite boundary followed by the
forward comparison in degree n+1. -/
@[reassoc]
theorem rightDerivedCompIso_hom_connecting_app (n : ℕ)
    (S : ShortComplex.ShortExactSequences C) :
    (F.rightDerivedCompIso G n).hom.app S.obj.X₃ ≫
        G.map ((Functor.rightDerivedConnecting F n).app S) =
      (Functor.rightDerivedConnecting (F ⋙ G) n).app S ≫
        (F.rightDerivedCompIso G (n + 1)).hom.app S.obj.X₁ := by
  let I₁ := injectiveResolution S.obj.X₁
  let I₃ := injectiveResolution S.obj.X₃
  let K₁ := (F.mapHomologicalComplex (.up ℕ)).obj I₁.cocomplex
  let K₃ := (F.mapHomologicalComplex (.up ℕ)).obj I₃.cocomplex
  let a₁ := I₁.isoRightDerivedObj F (n + 1)
  let a₃ := I₃.isoRightDerivedObj F n
  let b₁ := I₁.isoRightDerivedObj (F ⋙ G) (n + 1)
  let b₃ := I₃.isoRightDerivedObj (F ⋙ G) n
  let e₁ := (HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) (n + 1) G).app K₁
  let e₃ := (HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n G).app K₃
  let hF := RightDerivedDelta.RDhorseshoeF_shortExact F S.obj S.property I₁ I₃
  let hFG := RightDerivedDelta.RDhorseshoeF_shortExact (F ⋙ G) S.obj S.property I₁ I₃
  let d := hF.δ n (n + 1) (ComplexShape.up_mk _ _ rfl)
  let dG := hFG.δ n (n + 1) (ComplexShape.up_mk _ _ rfl)
  let δ := (Functor.rightDerivedConnecting F n).app S
  let δG := (Functor.rightDerivedConnecting (F ⋙ G) n).app S
  have hδ : δ = a₃.hom ≫ d ≫ a₁.inv :=
    RightDerivedDelta.RDdelta_eq F n S.obj S.property I₁ I₃ hF
  have hδG : δG = b₃.hom ≫ dG ≫ b₁.inv :=
    RightDerivedDelta.RDdelta_eq (F ⋙ G) n S.obj S.property I₁ I₃ hFG
  have hm : e₃.hom ≫ G.map d = dG ≫ e₁.hom := by
    have h := hF.delta_mapFunctor G n (n + 1) (ComplexShape.up_mk _ _ rfl)
    change e₃.inv ≫ dG ≫ e₁.hom = G.map d at h
    apply (cancel_epi e₃.inv).mp
    dsimp only [K₁, K₃, RightDerivedDelta.RDhorseshoeF,
      Functor.RightDerived.HorseshoeData.mapped,
      Functor.RightDerived.HorseshoeData.diagram] at h ⊢
    simp only [Functor.RightDerived.HorseshoeData.ofEndpoints_res₁,
      Functor.RightDerived.HorseshoeData.ofEndpoints_res₃] at h ⊢
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h.symm
  have hb : b₃.hom ≫ dG = δG ≫ b₁.hom := by
    rw [hδG]
    dsimp only [K₁, K₃, RightDerivedDelta.RDhorseshoeF,
      Functor.RightDerived.HorseshoeData.mapped,
      Functor.RightDerived.HorseshoeData.diagram]
    simp only [Functor.RightDerived.HorseshoeData.ofEndpoints_res₁,
      Functor.RightDerived.HorseshoeData.ofEndpoints_res₃]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ha : G.map a₃.inv ≫ G.map δ = G.map d ≫ G.map a₁.inv := by
    have h : a₃.inv ≫ δ = d ≫ a₁.inv := by
      rw [hδ]
      dsimp only [K₁, K₃, RightDerivedDelta.RDhorseshoeF,
        Functor.RightDerived.HorseshoeData.mapped,
        Functor.RightDerived.HorseshoeData.diagram]
      simp only [Functor.RightDerived.HorseshoeData.ofEndpoints_res₁,
        Functor.RightDerived.HorseshoeData.ofEndpoints_res₃]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (G.map_comp a₃.inv δ).symm.trans
      ((congrArg G.map h).trans (G.map_comp d a₁.inv))
  have sb : CommSq b₃.hom δG dG b₁.hom := ⟨hb⟩
  have sm : CommSq e₃.hom dG (G.map d) e₁.hom := ⟨hm⟩
  have sa : CommSq (G.map a₃.inv) (G.map d) (G.map δ) (G.map a₁.inv) := ⟨ha⟩
  have hc : (b₃.hom ≫ e₃.hom ≫ G.map a₃.inv) ≫ G.map δ =
      δG ≫ (b₁.hom ≫ e₁.hom ≫ G.map a₁.inv) :=
    (sb.horiz_comp (sm.horiz_comp sa)).w
  have he₃ : (F.rightDerivedCompIso G n).hom.app S.obj.X₃ =
      b₃.hom ≫ e₃.hom ≫ G.map a₃.inv :=
    rightDerivedCompIso_hom_app F G n S.obj.X₃
  have he₁ : (F.rightDerivedCompIso G (n + 1)).hom.app S.obj.X₁ =
      b₁.hom ≫ e₁.hom ≫ G.map a₁.inv :=
    rightDerivedCompIso_hom_app F G (n + 1) S.obj.X₁
  exact (congrArg (fun f => f ≫ G.map δ) he₃).trans
    (hc.trans (congrArg (fun f => δG ≫ f) he₁.symm))

/-- The inverse comparison carries G of the original degree-n boundary to the
composite boundary, followed by the inverse comparison in degree n+1. -/
@[reassoc]
theorem rightDerivedCompIso_inv_connecting_app (n : ℕ)
    (S : ShortComplex.ShortExactSequences C) :
    (F.rightDerivedCompIso G n).inv.app S.obj.X₃ ≫
        (Functor.rightDerivedConnecting (F ⋙ G) n).app S =
      G.map ((Functor.rightDerivedConnecting F n).app S) ≫
        (F.rightDerivedCompIso G (n + 1)).inv.app S.obj.X₁ := by
  let e₃ := (F.rightDerivedCompIso G n).app S.obj.X₃
  let e₁ := (F.rightDerivedCompIso G (n + 1)).app S.obj.X₁
  let d := G.map ((Functor.rightDerivedConnecting F n).app S)
  let dG := (Functor.rightDerivedConnecting (F ⋙ G) n).app S
  have h : e₃.hom ≫ d = dG ≫ e₁.hom :=
    rightDerivedCompIso_hom_connecting_app F G n S
  exact (Iso.eq_comp_inv e₁).mpr
    ((Category.assoc e₃.inv dG e₁.hom).trans ((Iso.inv_comp_eq e₃).mpr h.symm))

/-- The forward connecting square is an identity of natural transformations on
the category of short exact sequences; its components are the original boundary
maps and the canonical postcomposition comparisons. -/
theorem rightDerivedCompIso_hom_connecting (n : ℕ) :
    whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃)
        (F.rightDerivedCompIso G n).hom ≫
      whiskerRight (Functor.rightDerivedConnecting F n) G =
    Functor.rightDerivedConnecting (F ⋙ G) n ≫
      whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁)
        (F.rightDerivedCompIso G (n + 1)).hom := by
  ext S
  exact rightDerivedCompIso_hom_connecting_app F G n S

/-- The inverse comparisons give the corresponding natural-transformation
identity on every short exact sequence, in degrees n and n+1. -/
theorem rightDerivedCompIso_inv_connecting (n : ℕ) :
    whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃)
        (F.rightDerivedCompIso G n).inv ≫
      Functor.rightDerivedConnecting (F ⋙ G) n =
    whiskerRight (Functor.rightDerivedConnecting F n) G ≫
      whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁)
        (F.rightDerivedCompIso G (n + 1)).inv := by
  ext S
  exact rightDerivedCompIso_inv_connecting_app F G n S

/-- An arbitrary transformation between exact target functors carries the
composite boundary square through the canonical derived coefficient map.
No invertibility of the target transformation is required. -/
@[reassoc]
theorem rightDerivedCompIso_connecting_naturality_target_app
    (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : G ⟶ H) (n : ℕ) (S : ShortComplex.ShortExactSequences C) :
    (NatTrans.rightDerived (whiskerLeft F τ) n).app S.obj.X₃ ≫
        (Functor.rightDerivedConnecting (F ⋙ H) n).app S ≫
        (F.rightDerivedCompIso H (n + 1)).hom.app S.obj.X₁ =
      (F.rightDerivedCompIso G n).hom.app S.obj.X₃ ≫
        G.map ((Functor.rightDerivedConnecting F n).app S) ≫
        τ.app ((F.rightDerived (n + 1)).obj S.obj.X₁) := by
  let r := (NatTrans.rightDerived (whiskerLeft F τ) n).app S.obj.X₃
  let d := (Functor.rightDerivedConnecting F n).app S
  calc
    _ = r ≫ ((F.rightDerivedCompIso H n).hom.app S.obj.X₃ ≫ H.map d) :=
      congrArg (fun f => r ≫ f) (rightDerivedCompIso_hom_connecting_app F H n S).symm
    _ = ((F.rightDerivedCompIso G n).hom.app S.obj.X₃ ≫
        τ.app ((F.rightDerived n).obj S.obj.X₃)) ≫ H.map d :=
      (Category.assoc r ((F.rightDerivedCompIso H n).hom.app S.obj.X₃) (H.map d)).symm.trans
        (congrArg (fun f => f ≫ H.map d)
          (rightDerivedCompIso_hom_naturality_target_app F G H τ n S.obj.X₃))
    _ = _ :=
      (Category.assoc ((F.rightDerivedCompIso G n).hom.app S.obj.X₃)
        (τ.app ((F.rightDerived n).obj S.obj.X₃)) (H.map d)).trans
          (congrArg (fun f => (F.rightDerivedCompIso G n).hom.app S.obj.X₃ ≫ f)
            (τ.naturality d).symm)

/-- The exact-target coefficient law is natural on the entire short exact
sequence category, through the ordinary derived maps of the same target
transformation and the forward postcomposition comparisons. -/
theorem rightDerivedCompIso_connecting_naturality_target
    (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : G ⟶ H) (n : ℕ) :
    whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃)
        (NatTrans.rightDerived (whiskerLeft F τ) n) ≫
      Functor.rightDerivedConnecting (F ⋙ H) n ≫
      whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁)
        (F.rightDerivedCompIso H (n + 1)).hom =
    whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃)
        (F.rightDerivedCompIso G n).hom ≫
      whiskerRight (Functor.rightDerivedConnecting F n) G ≫
      whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁)
        (whiskerLeft (F.rightDerived (n + 1)) τ) := by
  ext S
  exact rightDerivedCompIso_connecting_naturality_target_app F G H τ n S

/-- The inverse boundary square is natural in an arbitrary transformation
between exact target functors. Its terminal coefficient map is the ordinary
derived map in degree n+1 of the original target transformation. -/
@[reassoc]
theorem rightDerivedCompIso_inv_connecting_naturality_target_app
    (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : G ⟶ H) (n : ℕ) (S : ShortComplex.ShortExactSequences C) :
    τ.app ((F.rightDerived n).obj S.obj.X₃) ≫
        (F.rightDerivedCompIso H n).inv.app S.obj.X₃ ≫
        (Functor.rightDerivedConnecting (F ⋙ H) n).app S =
      (F.rightDerivedCompIso G n).inv.app S.obj.X₃ ≫
        (Functor.rightDerivedConnecting (F ⋙ G) n).app S ≫
        (NatTrans.rightDerived (whiskerLeft F τ) (n + 1)).app S.obj.X₁ := by
  let d := (Functor.rightDerivedConnecting F n).app S
  let r := (NatTrans.rightDerived (whiskerLeft F τ) (n + 1)).app S.obj.X₁
  let t := τ.app ((F.rightDerived (n + 1)).obj S.obj.X₁)
  let a := τ.app ((F.rightDerived n).obj S.obj.X₃)
  let b := (F.rightDerivedCompIso H (n + 1)).inv.app S.obj.X₁
  calc
    _ = a ≫ (H.map d ≫ b) :=
      congrArg (fun f => a ≫ f) (rightDerivedCompIso_inv_connecting_app F H n S)
    _ = (G.map d ≫ t) ≫ b :=
      (Category.assoc a (H.map d) b).symm.trans
        (congrArg (fun f => f ≫ b) (τ.naturality d).symm)
    _ = G.map d ≫ ((F.rightDerivedCompIso G (n + 1)).inv.app S.obj.X₁ ≫ r) :=
      (Category.assoc (G.map d) t b).trans
        (congrArg (fun f => G.map d ≫ f)
          (rightDerivedCompIso_inv_naturality_target_app F G H τ (n + 1) S.obj.X₁))
    _ = ((F.rightDerivedCompIso G n).inv.app S.obj.X₃ ≫
        (Functor.rightDerivedConnecting (F ⋙ G) n).app S) ≫ r :=
      (Category.assoc (G.map d)
        ((F.rightDerivedCompIso G (n + 1)).inv.app S.obj.X₁) r).symm.trans
          (congrArg (fun f => f ≫ r) (rightDerivedCompIso_inv_connecting_app F G n S).symm)
    _ = _ := Category.assoc _ _ _

/-- The inverse target-transformation law is an identity of natural
transformations on short exact sequences, retaining both original derived
coefficient maps and both inverse postcomposition comparisons. -/
theorem rightDerivedCompIso_inv_connecting_naturality_target
    (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : G ⟶ H) (n : ℕ) :
    whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃)
        (whiskerLeft (F.rightDerived n) τ) ≫
      whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃)
        (F.rightDerivedCompIso H n).inv ≫
      Functor.rightDerivedConnecting (F ⋙ H) n =
    whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃)
        (F.rightDerivedCompIso G n).inv ≫
      Functor.rightDerivedConnecting (F ⋙ G) n ≫
      whiskerLeft ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁)
        (NatTrans.rightDerived (whiskerLeft F τ) (n + 1)) := by
  ext S
  exact rightDerivedCompIso_inv_connecting_naturality_target_app F G H τ n S


end CategoryTheory.Functor
