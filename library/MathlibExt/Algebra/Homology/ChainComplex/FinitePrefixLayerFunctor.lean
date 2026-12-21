/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefixFunctor
public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefixLayer

/-!
# Functorial row layers and finite-prefix projections

A row layer is transported from evaluation followed by the native single-complex functor.
The original finite-prefix projection is natural for this action. Its proof passes through
the existing truncation comparison and uses the actual native single-map component.

\(P_{N+1}(f)\pi_R=\pi_Q L_{N+1}(f)\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ChainComplex

universe u v

variable (D : Type u) [Category.{v} D] [Abelian D]

private abbrev nativeLayerFunctor (k : ℕ) : ChainComplex D ℕ ⥤ ChainComplex D ℕ :=
  HomologicalComplex.eval D (ComplexShape.down ℕ) k ⋙
    HomologicalComplex.single D (ComplexShape.down ℕ) k

/-- Row layers act through evaluation and the native single-complex comparison.

\(L_k(f)=s_Q\operatorname{single}_k(f_k)s_R^{-1}\).

Source: derived here. -/
def rowLayerFunctor (k : ℕ) : ChainComplex D ℕ ⥤ ChainComplex D ℕ where
  obj Q := rowLayer Q k
  map {Q R} f := (rowLayerSingleIso Q k).hom ≫
    (nativeLayerFunctor D k).map f ≫ (rowLayerSingleIso R k).inv
  map_id Q := by
    change (rowLayerSingleIso Q k).hom ≫
      (nativeLayerFunctor D k).map (𝟙 Q) ≫ (rowLayerSingleIso Q k).inv = 𝟙 (rowLayer Q k)
    rw [Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp f g := by
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The layer action has the displayed native single-map formula.

\(L_k(f)=s_Q\operatorname{single}_k(f_k)s_R^{-1}\).

Source: derived here. -/
theorem rowLayerFunctor_map (k : ℕ) {Q R : ChainComplex D ℕ} (f : Q ⟶ R) :
    (rowLayerFunctor D k).map f = (rowLayerSingleIso Q k).hom ≫
      (HomologicalComplex.single D (ComplexShape.down ℕ) k).map (f.f k) ≫
        (rowLayerSingleIso R k).inv := rfl

/-- The existing layer comparisons form a natural isomorphism to evaluation followed by
single-complex placement.

\(L_k\cong\operatorname{eval}_k\operatorname{single}_k\).

Source: derived here. -/
def rowLayerFunctorSingleIso (k : ℕ) :
    rowLayerFunctor D k ≅ HomologicalComplex.eval D (ComplexShape.down ℕ) k ⋙
      HomologicalComplex.single D (ComplexShape.down ℕ) k :=
  NatIso.ofComponents (fun Q => rowLayerSingleIso Q k) (fun {Q R} f => by
    change ((rowLayerSingleIso Q k).hom ≫ (nativeLayerFunctor D k).map f ≫
        (rowLayerSingleIso R k).inv) ≫ (rowLayerSingleIso R k).hom =
      (rowLayerSingleIso Q k).hom ≫ (nativeLayerFunctor D k).map f
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

private theorem nativePrefixProjection_naturality
    (N : ℕ) {Q R : ChainComplex D ℕ} (f : Q ⟶ R) :
    HomologicalComplex.stupidTruncMap f
        (ComplexShape.embeddingDownNatInitialSegment (N + 1)) ≫
      rowPrefixStupidTruncProjection R N =
    rowPrefixStupidTruncProjection Q N ≫
      (HomologicalComplex.single D (ComplexShape.down ℕ) (N + 1)).map (f.f (N + 1)) := by
  let k := N + 1
  let e := ComplexShape.embeddingDownNatInitialSegment k
  let q := Q.stupidTruncXIso e
    (i := ⟨k, Nat.lt_succ_self k⟩) (i' := k) rfl
  let r := R.stupidTruncXIso e
    (i := ⟨k, Nat.lt_succ_self k⟩) (i' := k) rfl
  have hQ : (rowPrefixStupidTruncProjection Q N).f k =
      q.hom ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) k (Q.X k)).inv := by
    dsimp only [rowPrefixStupidTruncProjection]
    exact HomologicalComplex.mkHomToSingle_f _ _
  have hR : (rowPrefixStupidTruncProjection R N).f k =
      r.hom ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) k (R.X k)).inv := by
    dsimp only [rowPrefixStupidTruncProjection]
    exact HomologicalComplex.mkHomToSingle_f _ _
  have hm : (HomologicalComplex.stupidTruncMap f e).f k ≫ r.hom =
      q.hom ≫ f.f k :=
    HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom (φ := f) (e := e)
      (i := ⟨k, Nat.lt_succ_self k⟩) (i' := k) rfl
  apply HomologicalComplex.to_single_hom_ext
  change (HomologicalComplex.stupidTruncMap f e).f k ≫
      (rowPrefixStupidTruncProjection R N).f k =
    (rowPrefixStupidTruncProjection Q N).f k ≫
      ((HomologicalComplex.single D (ComplexShape.down ℕ) k).map (f.f k)).f k
  rw [hQ, hR, HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using
    congrArg (fun t => t ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) k (R.X k)).inv) hm

/-- The original finite-prefix projection is natural for the canonical prefix and layer
functors.

\(P_{N+1}(f)\pi_R=\pi_Q L_{N+1}(f)\).

Source: derived here. -/
theorem rowPrefixProjection_naturality (N : ℕ) {Q R : ChainComplex D ℕ} (f : Q ⟶ R) :
    (rowPrefixFunctor D (N + 1)).map f ≫ rowPrefixProjection R N =
      rowPrefixProjection Q N ≫ (rowLayerFunctor D (N + 1)).map f := by
  let k := N + 1
  let e := ComplexShape.embeddingDownNatInitialSegment k
  let T := e.stupidTruncFunctor D
  let S := HomologicalComplex.eval D (ComplexShape.down ℕ) k ⋙
    HomologicalComplex.single D (ComplexShape.down ℕ) k
  have hP : (rowPrefixFunctor D k).map f ≫ (rowPrefixNativeIso R k).hom =
      (rowPrefixNativeIso Q k).hom ≫ T.map f :=
    (rowPrefixFunctorNativeIso D k).hom.naturality f
  have hL : (rowLayerFunctor D k).map f ≫ (rowLayerSingleIso R k).hom =
      (rowLayerSingleIso Q k).hom ≫ S.map f :=
    (rowLayerFunctorSingleIso D k).hom.naturality f
  have hn : T.map f ≫ rowPrefixStupidTruncProjection R N =
      rowPrefixStupidTruncProjection Q N ≫ S.map f :=
    nativePrefixProjection_naturality D N f
  apply (cancel_mono (rowLayerSingleIso R k).hom).mp
  calc
    ((rowPrefixFunctor D k).map f ≫ rowPrefixProjection R N) ≫
        (rowLayerSingleIso R k).hom =
        (rowPrefixFunctor D k).map f ≫
          ((rowPrefixNativeIso R k).hom ≫ rowPrefixStupidTruncProjection R N) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun t => (rowPrefixFunctor D k).map f ≫ t)
          (rowPrefixNativeIso_projection R N).symm)
    _ = ((rowPrefixFunctor D k).map f ≫ (rowPrefixNativeIso R k).hom) ≫
        rowPrefixStupidTruncProjection R N := (Category.assoc _ _ _).symm
    _ = ((rowPrefixNativeIso Q k).hom ≫ T.map f) ≫ rowPrefixStupidTruncProjection R N :=
      congrArg (fun t => t ≫ rowPrefixStupidTruncProjection R N) hP
    _ = (rowPrefixNativeIso Q k).hom ≫ (T.map f ≫ rowPrefixStupidTruncProjection R N) :=
      Category.assoc _ _ _
    _ = (rowPrefixNativeIso Q k).hom ≫ (rowPrefixStupidTruncProjection Q N ≫ S.map f) :=
      congrArg (fun t => (rowPrefixNativeIso Q k).hom ≫ t) hn
    _ = ((rowPrefixNativeIso Q k).hom ≫ rowPrefixStupidTruncProjection Q N) ≫ S.map f :=
      (Category.assoc _ _ _).symm
    _ = (rowPrefixProjection Q N ≫ (rowLayerSingleIso Q k).hom) ≫ S.map f :=
      congrArg (fun t => t ≫ S.map f) (rowPrefixNativeIso_projection Q N)
    _ = rowPrefixProjection Q N ≫ ((rowLayerSingleIso Q k).hom ≫ S.map f) :=
      Category.assoc _ _ _
    _ = rowPrefixProjection Q N ≫ ((rowLayerFunctor D k).map f ≫
        (rowLayerSingleIso R k).hom) :=
      congrArg (fun t => rowPrefixProjection Q N ≫ t) hL.symm
    _ = (rowPrefixProjection Q N ≫ (rowLayerFunctor D k).map f) ≫
        (rowLayerSingleIso R k).hom := (Category.assoc _ _ _).symm

/-- The existing prefix projections form a natural transformation to the corresponding
row-layer functor.

\(\pi:P_{N+1}\Rightarrow L_{N+1}\).

Source: derived here. -/
def rowPrefixFunctorProjection (N : ℕ) :
    rowPrefixFunctor D (N + 1) ⟶ rowLayerFunctor D (N + 1) where
  app Q := rowPrefixProjection Q N
  naturality f := rowPrefixProjection_naturality D N f

end ChainComplex
