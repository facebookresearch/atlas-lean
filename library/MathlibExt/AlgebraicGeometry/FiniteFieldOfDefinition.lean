/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicGeometry_exists_intermediateField_finiteDimensional_
comp_pullback_map_eq_of_isAlgebraic.lean`
and
`P2M/Sol/S_AlgebraicGeometry_exists_intermediateField_finiteDimensional_
comp_pullback_map_eq_of_isAlgebraic.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.FieldTheory.IntermediateField.Basic

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped IntermediateField

namespace FinSubfieldAux

section Limit

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

private abbrev FinIF := {L : IntermediateField k K // FiniteDimensional k L}

private noncomputable abbrev gF (L : FinIF k K) :
    Spec (CommRingCat.of L.1) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k L.1))

private noncomputable abbrev gK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

private theorem toK_comp_gF (L : FinIF k K) :
    Spec.map (CommRingCat.ofHom (algebraMap L.1 K)) ≫ gF k K L = gK k K := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

private scoped instance : IsDirectedOrder (FinIF k K) :=
  ⟨fun ⟨L, _⟩ ⟨L', _⟩ => ⟨⟨L ⊔ L', IntermediateField.finiteDimensional_sup L L'⟩,
    le_sup_left (a := L), le_sup_right (a := L)⟩⟩

private scoped instance : Nonempty (FinIF k K) := ⟨⟨⊥, inferInstance⟩⟩

/-- The finite subextensions of `K / k`, as a diagram of commutative rings. -/
private noncomputable def ringDiagram : FinIF k K ⥤ CommRingCat.{u} where
  obj L := CommRingCat.of L.1
  map f := CommRingCat.ofHom (IntermediateField.inclusion (leOfHom f)).toRingHom

/-- The inclusions into `K` of the finite subextensions of `K / k`. -/
private noncomputable def ringCocone : Cocone (ringDiagram k K) where
  pt := CommRingCat.of K
  ι := { app L := CommRingCat.ofHom (algebraMap L.1 K) }

/-- An algebraic extension `K` of `k` is the colimit of its finite subextensions. -/
private noncomputable def isColimitRingCocone [Algebra.IsAlgebraic k K] :
    IsColimit (ringCocone k K) :=
  isColimitOfReflects (forget CommRingCat) <| Types.FilteredColimit.isColimitOf' _ _
    (fun (x : K) => ⟨⟨k⟮x⟯,
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩,
      ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩, rfl⟩)
    fun L _ _ h => ⟨L, 𝟙 L, congrArg _ (Subtype.ext h)⟩

/-- The spectra of the finite subextensions of `K / k`, as a diagram over `Spec k`. -/
private noncomputable def specDiagram : (FinIF k K)ᵒᵖ ⥤ Over (Spec (CommRingCat.of k)) :=
  Over.lift ((ringDiagram k K).op ⋙ Scheme.Spec)
    { app L := gF k K L.unop
      naturality _ _ _ := by
        dsimp [ringDiagram]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Category.comp_id]
        rfl }

/-- `Spec K`, with its projections to the spectra of the finite subextensions of `K / k`. -/
private noncomputable def specCone : Cone (specDiagram k K) where
  pt := Over.mk (gK k K)
  π :=
    { app L := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap L.unop.1 K)))
        (toK_comp_gF k K L.unop)
      naturality _ _ f := by
        ext1
        exact ((Scheme.Spec.mapCone (ringCocone k K).op).π.naturality f) }

/-- For `K / k` algebraic, `Spec K` is the limit over `Spec k` of the spectra of the finite
subextensions. -/
private noncomputable def isLimitSpecCone [Algebra.IsAlgebraic k K] : IsLimit (specCone k K) :=
  have := IsCofiltered.isConnected (FinIF k K)ᵒᵖ
  isLimitOfReflects (Over.forget _)
    (isLimitOfPreserves Scheme.Spec (isColimitRingCocone k K).op)

end Limit

section Descent

variable {S SL SK X X' Y : Scheme.{u}}

/-- The map `X ×_S SK ⟶ X ×_S SL` induced by a morphism `ι : SK ⟶ SL` with `ι ≫ gL = gK`. -/
private noncomputable abbrev mapBase (fX : X ⟶ S) {gL : SL ⟶ S} {gK : SK ⟶ S} (ι : SK ⟶ SL)
    (hι : ι ≫ gL = gK) : pullback fX gK ⟶ pullback fX gL :=
  pullback.map fX gK fX gL (𝟙 X) ι (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hι])

/-- The map `X' ×_S SL ⟶ X ×_S SL` induced by a morphism `q : X' ⟶ X`. -/
private noncomputable abbrev mapSource (q : X' ⟶ X) (fX : X ⟶ S) (gL : SL ⟶ S) :
    pullback (q ≫ fX) gL ⟶ pullback fX gL :=
  pullback.map (q ≫ fX) gL fX gL q (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- If `q` is flat, surjective and locally of finite presentation, then every `mapSource q fX gL`
is an effective epimorphism, being a base change of `q`. -/
private theorem effectiveEpi_mapSource (q : X' ⟶ X) [Flat q] [Surjective q]
    [LocallyOfFinitePresentation q] (fX : X ⟶ S) (gL : SL ⟶ S) :
    EffectiveEpi (mapSource q fX gL) := by
  have h : mapSource q fX gL =
      (pullbackRightPullbackFstIso fX gL q).inv ≫ pullback.snd q (pullback.fst fX gL) := by
    rw [Iso.eq_inv_comp]
    apply pullback.hom_ext <;> simp [pullback.condition]
  have : Flat (mapSource q fX gL) := by rw [h]; infer_instance
  have : Surjective (mapSource q fX gL) := by rw [h]; infer_instance
  have : LocallyOfFinitePresentation (mapSource q fX gL) := by rw [h]; infer_instance
  infer_instance

/-- The descent condition along `mapSource q fX gL`. Let `ι : SK ⟶ SL` satisfy `ι ≫ gL = gK`,
with every base change of `ι` an epimorphism, and let `f` and `g'` satisfy
`mapSource q fX gK ≫ f = mapBase (q ≫ fX) ι hι ≫ g'`. If `g₁` and `g₂` have the same composite with
`mapSource q fX gL`, then they have the same composite with `g'`. -/
private theorem desc_cond {gL : SL ⟶ S} {gK : SK ⟶ S} (ι : SK ⟶ SL) (hι : ι ≫ gL = gK)
    (hepi : ∀ {Z : Scheme.{u}} (z : Z ⟶ SL), Epi (pullback.fst z ι)) (q : X' ⟶ X) (fX : X ⟶ S)
    (f : pullback fX gK ⟶ Y) (g' : pullback (q ≫ fX) gL ⟶ Y)
    (hg' : mapSource q fX gK ≫ f = mapBase (q ≫ fX) ι hι ≫ g')
    {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ pullback (q ≫ fX) gL)
    (h12 : g₁ ≫ mapSource q fX gL = g₂ ≫ mapSource q fX gL) : g₁ ≫ g' = g₂ ≫ g' := by
  have hsnd : g₁ ≫ pullback.snd _ _ = g₂ ≫ pullback.snd _ _ := by
    simpa using congrArg (· ≫ pullback.snd fX gL) h12
  have hfst : g₁ ≫ pullback.fst _ _ ≫ q = g₂ ≫ pullback.fst _ _ ≫ q := by
    simpa using congrArg (· ≫ pullback.fst fX gL) h12
  have := hepi (g₁ ≫ pullback.snd _ _)
  -- Over the base change of `ι` to `Z`, both `g₁` and `g₂` lift along `mapBase (q ≫ fX) ι hι`.
  have key (gi : Z ⟶ pullback (q ≫ fX) gL)
      (hi : gi ≫ pullback.snd _ _ = g₁ ≫ pullback.snd _ _) :
      ∃ σ, σ ≫ mapBase (q ≫ fX) ι hι = pullback.fst (g₁ ≫ pullback.snd _ _) ι ≫ gi ∧
        σ ≫ pullback.fst _ _ = pullback.fst (g₁ ≫ pullback.snd _ _) ι ≫ gi ≫ pullback.fst _ _ ∧
        σ ≫ pullback.snd _ _ = pullback.snd (g₁ ≫ pullback.snd _ _) ι := by
    refine ⟨pullback.lift (pullback.fst _ _ ≫ gi ≫ pullback.fst _ _) (pullback.snd _ _) ?_, ?_,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hi, ← hι,
        ← pullback.condition_assoc, Category.assoc]
    · apply pullback.hom_ext
      · simp
      · simp [hi, ← pullback.condition]
  obtain ⟨σ₁, h₁, h₁f, h₁s⟩ := key g₁ rfl
  obtain ⟨σ₂, h₂, h₂f, h₂s⟩ := key g₂ hsnd.symm
  have hσ : σ₁ ≫ mapSource q fX gK = σ₂ ≫ mapSource q fX gK := by
    apply pullback.hom_ext
    · simp [reassoc_of% h₁f, reassoc_of% h₂f, hfst]
    · simp [h₁s, h₂s]
  rw [← cancel_epi (pullback.fst (g₁ ≫ pullback.snd _ _) ι), ← reassoc_of% h₁, ← reassoc_of% h₂,
    ← hg', reassoc_of% hσ]

end Descent

/-- The descent statement for `K / k` algebraic, `X` quasi-compact and quasi-separated and `fY`
locally of finite presentation: a morphism `f` between the base changes to `K`, commuting with the
projections to `Spec K`, comes from such a morphism over some finite subextension `L`. The proof is
a limit argument over the finite subextensions. -/
private theorem exists_descent_of_quasiSeparated {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] {X Y : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    (fY : Y ⟶ Spec (CommRingCat.of k)) [CompactSpace X] [QuasiSeparatedSpace X]
    [LocallyOfFinitePresentation fY] (f : pullback fX (gK k K) ⟶ pullback fY (gK k K))
    (hf : f ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ (L : FinIF k K) (g : pullback fX (gF k K L) ⟶ pullback fY (gF k K L)),
      g ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      f ≫ mapBase fY _ (toK_comp_gF k K L) = mapBase fX _ (toK_comp_gF k K L) ≫ g := by
  have := IsCofiltered.isConnected (FinIF k K)ᵒᵖ
  let D := specDiagram k K ⋙ Over.pullback fX ⋙ Over.forget X
  let t : D ⟶ (Functor.const _).obj (Spec (CommRingCat.of k)) :=
    { app L := pullback.snd (gF k K L.unop) fX ≫ fX
      naturality _ _ u :=
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fX) (pullback.lift_snd _ _ _))).trans
          (Category.comp_id _).symm }
  have (i : (FinIF k K)ᵒᵖ) : CompactSpace (D.obj i) :=
    inferInstanceAs (CompactSpace ↥(pullback (gF k K i.unop) fX))
  have (i : (FinIF k K)ᵒᵖ) : QuasiSeparatedSpace (D.obj i) :=
    show QuasiSeparatedSpace ↥(pullback (gF k K i.unop) fX) from
      quasiSeparatedSpace_of_quasiSeparated (pullback.snd (gF k K i.unop) fX)
  have {i j : (FinIF k K)ᵒᵖ} (u : i ⟶ j) : IsAffineHom (D.map u) :=
    MorphismProperty.overPullbackMap (P := @IsAffineHom) fX ((specDiagram k K).map u)
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  obtain ⟨L, g₀, hg₀a, hg₀f⟩ : ∃ (L : FinIF k K) (g₀ : pullback (gF k K L) fX ⟶ Y),
      (mapBase fX _ (toK_comp_gF k K L) ≫ (pullbackSymmetry _ _).hom) ≫ g₀ = f ≫ pullback.fst _ _ ∧
      g₀ ≫ fY = pullback.snd _ _ ≫ fX := by
    obtain ⟨⟨L⟩, g₀, hg₀a, hg₀f⟩ :=
      Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t fY
        _ (isLimitOfPreserves (Over.pullback fX ⋙ Over.forget X) (isLimitSpecCone k K))
        ((pullbackSymmetry _ _).hom ≫ f ≫ pullback.fst _ _) (by
          ext i
          refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
          change _ = ((pullbackSymmetry (gK k K) fX).hom ≫ f ≫ pullback.fst _ _) ≫ fY
          simp [pullback.condition, reassoc_of% hf]
          rfl)
    refine ⟨L, g₀, (cancel_epi (pullbackSymmetry (gK k K) fX).hom).1 (Eq.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g₀) (pullback.hom_ext ?_ ?_))) hg₀a), hg₀f⟩
    · exact Eq.trans (by simp; rfl) (pullback.lift_fst _ _ _).symm
    · exact Eq.trans (by simp; rfl) (pullback.lift_snd _ _ _).symm
  refine ⟨L, pullback.lift ((pullbackSymmetry _ _).hom ≫ g₀) (pullback.snd _ _) ?_,
    pullback.lift_snd _ _ _, ?_⟩
  · simp [hg₀f, pullback.condition]
  · apply pullback.hom_ext
    · simp [← hg₀a]
    · simp [reassoc_of% hf]

end FinSubfieldAux

namespace AlgebraicGeometry

open FinSubfieldAux in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism between schemes pulled back along an algebraic field
extension descends to a finite intermediate field of definition.

Only quasi-compactness of `X` is assumed. The cited source states the result
for `X` quasi-compact and quasi-separated; that statement is the special case
with `[QuasiSeparatedSpace X]`, and is the first step of the proof. -/
public theorem exists_intermediateField_finiteDimensional_comp_pullback_map_eq_of_isAlgebraic
    (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (X Y : Scheme.{u}) (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [CompactSpace X] [LocallyOfFiniteType fY]
    (f : pullback fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ pullback fY (Spec.map
        (CommRingCat.ofHom (algebraMap k K))))
    (hf : f ≫ pullback.snd fY (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    ∃ (L : IntermediateField k K) (_ : FiniteDimensional k L)
      (g : pullback fX (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ pullback fY (Spec.map
          (CommRingCat.ofHom (algebraMap k L))))

      (hι : Spec.map (CommRingCat.ofHom (algebraMap L K)) ≫ Spec.map (CommRingCat.ofHom
          (algebraMap k L)) =
        Spec.map (CommRingCat.ofHom (algebraMap k K))),

      g ≫ pullback.snd fY (Spec.map (CommRingCat.ofHom (algebraMap k L))) =
        pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k L))) ∧

      f ≫ pullback.map fY (Spec.map (CommRingCat.ofHom (algebraMap k K))) fY (Spec.map
          (CommRingCat.ofHom (algebraMap k L)))
            (𝟙 Y) (Spec.map (CommRingCat.ofHom (algebraMap L K))) (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hι]) =
        pullback.map fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) fX (Spec.map
            (CommRingCat.ofHom (algebraMap k L)))
            (𝟙 X) (Spec.map (CommRingCat.ofHom (algebraMap L K))) (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hι]) ≫ g := by
  have : LocallyOfFinitePresentation fY :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  -- A finite affine open cover gives an affine (so quasi-separated) source `∐ 𝒰.X` with a flat,
  -- surjective, finitely presented map `q`; the descent for that source glues along the base
  -- change of `q`, which is an effective epimorphism (fpqc descent).
  let 𝒰 := X.affineCover.finiteSubcover
  let q : (∐ 𝒰.X) ⟶ X := Sigma.desc 𝒰.f
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
  have : LocallyOfFinitePresentation q :=
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFinitePresentation) fun _ => inferInstance
  obtain ⟨L, g', hg'snd, hg'⟩ := exists_descent_of_quasiSeparated (q ≫ fX) fY
    (mapSource q fX (gK k K) ≫ f) (by simp [hf])
  have hq {T : Scheme.{u}} (h : T ⟶ Spec (CommRingCat.of k)) := effectiveEpi_mapSource q fX h
  let g := EffectiveEpi.desc (mapSource q fX (gF k K L)) g' fun g₁ g₂ h => desc_cond _
    (toK_comp_gF k K L) (fun _ => inferInstance) q fX _ g' ((Category.assoc _ _ _).symm.trans hg')
    g₁ g₂ h
  have hg : mapSource q fX (gF k K L) ≫ g = g' := EffectiveEpi.fac _ _ _
  refine ⟨L.1, L.2, g, toK_comp_gF k K L, ?_, ?_⟩
  · rw [← cancel_epi (mapSource q fX (gF k K L)), reassoc_of% hg, hg'snd]
    simp
  · rw [← cancel_epi (mapSource q fX (gK k K)), ← Category.assoc, hg', ← hg]
    simp only [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp
end AlgebraicGeometry
