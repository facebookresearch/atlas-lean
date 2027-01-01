/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import MathlibExt.Algebra.Homology.Embedding.TruncGETransition
public meta import Lean.Elab.Tactic.Omega

/-!
# Good lower truncation and mapped cochain complexes

The canonical map from a good cut of the mapped cochain complex to the mapped
good cut factors the mapped truncation projection. It commutes
with changes of cutoff and natural transformations of the mapping functor.
When the functor preserves homology, the canonical map is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace CochainComplex

set_option Elab.async false

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

private theorem mapGoodTruncStrictlyGE (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : CochainComplex C ℤ) (a : ℤ) :
    CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a)) a := by
  let M := F.mapHomologicalComplex (.up ℤ)
  apply (CochainComplex.isStrictlyGE_iff (M.obj (K.truncGE a)) a).mpr
  intro i hi
  change IsZero (F.obj ((K.truncGE a).X i))
  exact F.map_isZero (CochainComplex.isZero_of_isStrictlyGE (K.truncGE a) a i hi)

/-- The canonical map from truncating after applying a functor to mapping the good cut. -/
@[no_expose] def mapTruncGEComparison (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : CochainComplex C ℤ) (a : ℤ) :
    CochainComplex.truncGE ((F.mapHomologicalComplex (.up ℤ)).obj K) a ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE a) := by
  let M := F.mapHomologicalComplex (.up ℤ)
  let L := M.obj (K.truncGE a)
  let : CochainComplex.IsStrictlyGE L a := mapGoodTruncStrictlyGE F K a
  exact CochainComplex.truncGEMap (M.map (K.πTruncGE a)) a ≫ inv (CochainComplex.πTruncGE L a)

/-- The canonical comparison factors the original mapped truncation projection. -/
@[reassoc]
theorem πTruncGE_comp_mapTruncGEComparison (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : CochainComplex C ℤ) (a : ℤ) :
    CochainComplex.πTruncGE ((F.mapHomologicalComplex (.up ℤ)).obj K) a ≫
        mapTruncGEComparison F K a =
      (F.mapHomologicalComplex (.up ℤ)).map (K.πTruncGE a) := by
  let M := F.mapHomologicalComplex (.up ℤ)
  let L := M.obj (K.truncGE a)
  let : CochainComplex.IsStrictlyGE L a := mapGoodTruncStrictlyGE F K a
  let f : M.obj K ⟶ L := M.map (K.πTruncGE a)
  change CochainComplex.πTruncGE (M.obj K) a ≫
      (CochainComplex.truncGEMap f a ≫ inv (CochainComplex.πTruncGE L a)) = f
  rw [← Category.assoc, CochainComplex.πTruncGE_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- The comparison commutes with the native transition to a higher cutoff. -/
theorem mapTruncGEComparison_transition_comm (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : CochainComplex C ℤ) (b a : ℤ) (hba : b ≤ a) :
    let M := F.mapHomologicalComplex (.up ℤ)
    CochainComplex.truncGETransition (M.obj K) b a hba ≫ mapTruncGEComparison F K a =
      mapTruncGEComparison F K b ≫ M.map (CochainComplex.truncGETransition K b a hba) := by
  let M := F.mapHomologicalComplex (.up ℤ)
  let π := CochainComplex.πTruncGE (M.obj K) b
  let : Epi π := by
    change Epi (HomologicalComplex.πTruncGE (M.obj K) (ComplexShape.embeddingUpIntGE b))
    infer_instance
  apply (cancel_epi π).1
  calc
    _ = CochainComplex.πTruncGE (M.obj K) a ≫ mapTruncGEComparison F K a :=
      CochainComplex.πTruncGE_comp_truncGETransition_assoc (M.obj K) b a hba _
    _ = M.map (K.πTruncGE a) := πTruncGE_comp_mapTruncGEComparison F K a
    _ = M.map (K.πTruncGE b ≫ CochainComplex.truncGETransition K b a hba) :=
      M.congr_map (CochainComplex.πTruncGE_comp_truncGETransition K b a hba).symm
    _ = M.map (K.πTruncGE b) ≫ M.map (CochainComplex.truncGETransition K b a hba) :=
      M.map_comp _ _
    _ = _ := (πTruncGE_comp_mapTruncGEComparison_assoc F K b _).symm

private theorem mapTruncGEComparison_isIso_boundary (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (K : CochainComplex C ℤ) (a : ℤ) :
    IsIso ((mapTruncGEComparison F K a).f a) := by
  let M := F.mapHomologicalComplex (.up ℤ)
  let L : CochainComplex D ℤ := M.obj K
  let θ := mapTruncGEComparison F K a
  let pL := (CochainComplex.πTruncGE L a).f a
  let pK := (CochainComplex.πTruncGE K a).f a
  let eL := CochainComplex.truncGEXIsoOpcycles L a
  let eK := CochainComplex.truncGEXIsoOpcycles K a
  let S := K.sc a
  let eO : L.opcycles a ≅ F.obj (K.opcycles a) := S.mapOpcyclesIso F
  let e : (CochainComplex.truncGE L a).X a ≅ F.obj ((K.truncGE a).X a) :=
    eL ≪≫ eO ≪≫ (F.mapIso eK).symm
  have hOp : L.pOpcycles a ≫ eO.hom = F.map (K.pOpcycles a) :=
    (S.rightHomologyData.map F).pOpcycles_comp_opcyclesIso_hom
  have hL : pL = L.pOpcycles a ≫ eL.inv := πTruncGE_f_at_cutoff L a
  have hK : pK = K.pOpcycles a ≫ eK.inv := πTruncGE_f_at_cutoff K a
  have hθ : pL ≫ θ.f a = F.map pK :=
    HomologicalComplex.congr_hom (πTruncGE_comp_mapTruncGEComparison F K a) a
  have he : pL ≫ e.hom = F.map pK := by
    calc
      _ = L.pOpcycles a ≫ eO.hom ≫ F.map eK.inv := by
        change pL ≫ (eL.hom ≫ eO.hom ≫ F.map eK.inv) = _
        rw [hL, Category.assoc, Iso.inv_hom_id_assoc]
      _ = (L.pOpcycles a ≫ eO.hom) ≫ F.map eK.inv :=
        (Category.assoc (L.pOpcycles a) eO.hom (F.map eK.inv)).symm
      _ = F.map (K.pOpcycles a) ≫ F.map eK.inv :=
        congrArg (fun k : L.X a ⟶ F.obj (K.opcycles a) => k ≫ F.map eK.inv) hOp
      _ = F.map (K.pOpcycles a ≫ eK.inv) := (F.map_comp _ _).symm
      _ = F.map pK := F.congr_map hK.symm
  let : Epi pL := by
    change Epi ((HomologicalComplex.πTruncGE L (ComplexShape.embeddingUpIntGE a)).f a)
    infer_instance
  have hComp : θ.f a = e.hom := (cancel_epi pL).1 (hθ.trans he.symm)
  change IsIso (θ.f a)
  rw [hComp]
  infer_instance

/-- A homology-preserving functor has an invertible canonical good-cut comparison. -/
theorem isIso_mapTruncGEComparison_of_preservesHomology (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (K : CochainComplex C ℤ) (a : ℤ) :
    IsIso (mapTruncGEComparison F K a) := by
  let M := F.mapHomologicalComplex (.up ℤ)
  let L : CochainComplex D ℤ := M.obj K
  let θ := mapTruncGEComparison F K a
  change IsIso θ
  let : ∀ i : ℤ, IsIso (θ.f i) := by
    intro i
    obtain hbelow | heq | habove := lt_trichotomy i a
    · have hL : IsZero ((CochainComplex.truncGE L a).X i) :=
        CochainComplex.isZero_of_isStrictlyGE (CochainComplex.truncGE L a) a i hbelow
      have hK : IsZero ((M.obj (K.truncGE a)).X i) :=
        F.map_isZero (CochainComplex.isZero_of_isStrictlyGE (K.truncGE a) a i hbelow)
      exact hL.isIso hK (θ.f i)
    · subst i
      exact mapTruncGEComparison_isIso_boundary F K a
    · let pL := (CochainComplex.πTruncGE L a).f i
      let pK := (CochainComplex.πTruncGE K a).f i
      let : IsIso pL := by
        change IsIso ((CochainComplex.πTruncGE L a).f i)
        rw [πTruncGE_f_inv_of_lt L a i habove]
        infer_instance
      let : IsIso pK := by
        change IsIso ((CochainComplex.πTruncGE K a).f i)
        rw [πTruncGE_f_inv_of_lt K a i habove]
        infer_instance
      let : IsIso (F.map pK) := inferInstance
      have h : pL ≫ θ.f i = F.map pK :=
        HomologicalComplex.congr_hom (πTruncGE_comp_mapTruncGEComparison F K a) i
      exact IsIso.of_isIso_fac_left h
  exact HomologicalComplex.Hom.isIso_of_components θ

/-- Exact functors commute with the native good cut, via its canonical comparison. -/
theorem isIso_mapTruncGEComparison (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex C ℤ) (a : ℤ) :
    IsIso (mapTruncGEComparison F K a) := by
  let : F.PreservesHomology := Functor.preservesHomologyOfExact F
  exact isIso_mapTruncGEComparison_of_preservesHomology F K a

/-- The canonical good-cut comparison is natural in a transformation of functors. -/
theorem mapTruncGEComparison_natTrans_naturality
    {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (η : F ⟶ G) (K : CochainComplex C ℤ) (a : ℤ) :
    CochainComplex.truncGEMap ((η.mapHomologicalComplex (.up ℤ)).app K) a ≫
        mapTruncGEComparison G K a =
      mapTruncGEComparison F K a ≫ (η.mapHomologicalComplex (.up ℤ)).app (K.truncGE a) := by
  let M := F.mapHomologicalComplex (.up ℤ)
  let N := G.mapHomologicalComplex (.up ℤ)
  let k : M ⟶ N := η.mapHomologicalComplex (.up ℤ)
  let p := CochainComplex.πTruncGE (M.obj K) a
  let t := CochainComplex.truncGEMap (k.app K) a
  let θF := mapTruncGEComparison F K a
  let θG := mapTruncGEComparison G K a
  let u := k.app (K.truncGE a)
  have : Epi p := by
    change Epi (HomologicalComplex.πTruncGE (M.obj K) (ComplexShape.embeddingUpIntGE a))
    infer_instance
  apply (cancel_epi p).1
  change p ≫ (t ≫ θG) = p ≫ (θF ≫ u)
  have hl : p ≫ (t ≫ θG) = k.app K ≫ N.map (K.πTruncGE a) :=
    (Category.assoc p t θG).symm.trans
      ((congrArg (fun f => f ≫ θG) (CochainComplex.πTruncGE_naturality (k.app K) a)).trans
        ((Category.assoc (k.app K) (CochainComplex.πTruncGE (N.obj K) a) θG).trans
          (congrArg (fun f => k.app K ≫ f) (πTruncGE_comp_mapTruncGEComparison G K a))))
  have hr : p ≫ (θF ≫ u) = M.map (K.πTruncGE a) ≫ u :=
    (Category.assoc p θF u).symm.trans
      (congrArg (fun f => f ≫ u) (πTruncGE_comp_mapTruncGEComparison F K a))
  exact hl.trans ((k.naturality (K.πTruncGE a)).symm.trans hr.symm)

end CochainComplex
