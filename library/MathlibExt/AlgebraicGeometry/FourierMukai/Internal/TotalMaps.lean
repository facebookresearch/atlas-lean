/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.BifunctorComparison

/-!
# Morphisms between total complexes from morphisms of bicomplexes

A family of morphisms `F₁ (K₁ᵖ) (L₁^q) ⟶ S (F₂ (K₂ᵖ) (L₂^q))` that commutes with the differentials
induces a morphism from the total complex of `F₁ K₁ L₁` to the image under the additive functor `S`
of the total complex of `F₂ K₂ L₂` (`tmap`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace MathlibExt.AlgebraicGeometry.FourierMukai.Internal

open BifunctorComparison

noncomputable section

variable {A₁ A₂ B₁ B₂ D₁ D₂ : Type*} [Category* A₁] [Category* A₂] [Category* B₁] [Category* B₂]
  [Category* D₁] [Category* D₂] [Preadditive A₁] [Preadditive A₂] [Preadditive B₁] [Preadditive B₂]
  [Preadditive D₁] [Preadditive D₂]
  {F₁ : A₁ ⥤ B₁ ⥤ D₁} [F₁.PreservesZeroMorphisms] [∀ A, (F₁.obj A).PreservesZeroMorphisms]
  {F₂ : A₂ ⥤ B₂ ⥤ D₂} [F₂.PreservesZeroMorphisms] [∀ A, (F₂.obj A).PreservesZeroMorphisms]
  {S : D₂ ⥤ D₁} [S.Additive]
  {K₁ : CochainComplex A₁ ℤ} {L₁ : CochainComplex B₁ ℤ}
  {K₂ : CochainComplex A₂ ℤ} {L₂ : CochainComplex B₂ ℤ}
  [HasMapBifunctor K₁ L₁ F₁ (ComplexShape.up ℤ)] [HasMapBifunctor K₂ L₂ F₂ (ComplexShape.up ℤ)]

/-- Families of morphisms between bicomplexes that commute with both differentials. -/
structure IsBiMap (t : ∀ p q : ℤ, (F₁.obj (K₁.X p)).obj (L₁.X q) ⟶
    S.obj ((F₂.obj (K₂.X p)).obj (L₂.X q))) : Prop where
  /-- compatibility with the first differential -/
  h₁ : ∀ p q, (F₁.map (K₁.d p (p + 1))).app (L₁.X q) ≫ t (p + 1) q =
    t p q ≫ S.map ((F₂.map (K₂.d p (p + 1))).app (L₂.X q))
  /-- compatibility with the second differential -/
  h₂ : ∀ p q, (F₁.obj (K₁.X p)).map (L₁.d q (q + 1)) ≫ t p (q + 1) =
    t p q ≫ S.map ((F₂.obj (K₂.X p)).map (L₂.d q (q + 1)))

variable (t : ∀ p q : ℤ, (F₁.obj (K₁.X p)).obj (L₁.X q) ⟶ S.obj ((F₂.obj (K₂.X p)).obj (L₂.X q)))

/-- The morphism of total complexes in a given degree. -/
private def tmapX (n : ℤ) : (mapBifunctor K₁ L₁ F₁ (ComplexShape.up ℤ)).X n ⟶
    S.obj ((mapBifunctor K₂ L₂ F₂ (ComplexShape.up ℤ)).X n) :=
  mapBifunctorDesc fun p q h => t p q ≫ S.map (ιMapBifunctor K₂ L₂ F₂ (ComplexShape.up ℤ) p q n h)

omit [S.Additive] in
private lemma ι_tmapX (p q n : ℤ) (h : p + q = n) :
    ιMapBifunctor K₁ L₁ F₁ (ComplexShape.up ℤ) p q n h ≫ tmapX t n =
      t p q ≫ S.map (ιMapBifunctor K₂ L₂ F₂ (ComplexShape.up ℤ) p q n h) :=
  ι_mapBifunctorDesc _ _ _ _

variable {t} (ht : IsBiMap t)

/-- **The morphism of total complexes induced by a morphism of bicomplexes.** -/
@[no_expose]
def tmap : mapBifunctor K₁ L₁ F₁ (ComplexShape.up ℤ) ⟶
    (S.mapHomologicalComplex _).obj (mapBifunctor K₂ L₂ F₂ (ComplexShape.up ℤ)) where
  f n := tmapX t n
  comm' n m h := by
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h'
    have hm : n + 1 = m := h
    have hi : i₁ + i₂ = n := h'
    have h₁ : i₁ + 1 + i₂ = m := by omega
    have h₂ : i₁ + (i₂ + 1) = m := by omega
    rw [← Category.assoc, ι_tmapX t _ _ _ hi, ← Category.assoc, ι_d K₁ L₁ _ i₁ i₂ n m hi h₁ h₂,
      Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc, Category.assoc,
      ι_tmapX t _ _ _ h₁, ι_tmapX t _ _ _ h₂]
    refine (congrArg (t i₁ i₂ ≫ ·) ((S.map_comp _ _).symm.trans
      (congrArg S.map (ι_d K₂ L₂ F₂ i₁ i₂ n m hi h₁ h₂)))).trans ?_
    rw [S.map_add, Functor.map_units_smul, S.map_comp, S.map_comp, Preadditive.comp_add,
      Linear.comp_units_smul]
    congr 1
    · rw [← Category.assoc, ← Category.assoc, ht.h₁]
    · congr 1
      rw [← Category.assoc, ← Category.assoc, ht.h₂]

/-- The components of the morphism induced by a morphism of bicomplexes. -/
lemma ι_tmap (p q n : ℤ) (h : p + q = n) :
    ιMapBifunctor K₁ L₁ F₁ (ComplexShape.up ℤ) p q n h ≫ (tmap ht).f n =
      t p q ≫ S.map (ιMapBifunctor K₂ L₂ F₂ (ComplexShape.up ℤ) p q n h) :=
  ι_tmapX t p q n h

/-- The naturality of the induced morphisms of total complexes. -/
lemma tmap_naturality {K₁' : CochainComplex A₁ ℤ} {L₁' : CochainComplex B₁ ℤ}
    {K₂' : CochainComplex A₂ ℤ} {L₂' : CochainComplex B₂ ℤ}
    [HasMapBifunctor K₁' L₁' F₁ (ComplexShape.up ℤ)]
    [HasMapBifunctor K₂' L₂' F₂ (ComplexShape.up ℤ)]
    {t' : ∀ p q : ℤ, (F₁.obj (K₁'.X p)).obj (L₁'.X q) ⟶ S.obj ((F₂.obj (K₂'.X p)).obj (L₂'.X q))}
    (ht' : IsBiMap t') (f₁ : K₁ ⟶ K₁') (g₁ : L₁ ⟶ L₁') (f₂ : K₂ ⟶ K₂') (g₂ : L₂ ⟶ L₂')
    (h : ∀ p q, (F₁.map (f₁.f p)).app (L₁.X q) ≫ (F₁.obj (K₁'.X p)).map (g₁.f q) ≫ t' p q =
      t p q ≫ S.map ((F₂.map (f₂.f p)).app (L₂.X q) ≫ (F₂.obj (K₂'.X p)).map (g₂.f q))) :
    mapBifunctorMap f₁ g₁ F₁ (ComplexShape.up ℤ) ≫ tmap ht' =
      tmap ht ≫ (S.mapHomologicalComplex _).map (mapBifunctorMap f₂ g₂ F₂ (ComplexShape.up ℤ)) := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro p q hpq
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, ← Category.assoc,
    ι_mapBifunctorMap, ι_tmap ht, Category.assoc, Category.assoc, ι_tmap ht']
  have h1 := h p q
  refine Eq.trans (b := ((F₁.map (f₁.f p)).app (L₁.X q) ≫ (F₁.obj (K₁'.X p)).map (g₁.f q) ≫
    t' p q) ≫ S.map (ιMapBifunctor K₂' L₂' F₂ (ComplexShape.up ℤ) p q n hpq)) ?_ ?_
  · simp only [Category.assoc]
  · rw [h1, Category.assoc, Category.assoc]
    refine congrArg (t p q ≫ ·) ?_
    refine (S.map_comp _ _).symm.trans (Eq.trans ?_ (S.map_comp _ _))
    rw [ι_mapBifunctorMap, Category.assoc]

omit [S.Additive] in
private lemma isIso_tmapX [∀ (J : Type), PreservesColimitsOfShape (Discrete J) S]
    (hiso : ∀ p q, IsIso (t p q)) (n : ℤ) : IsIso (tmapX t n) := by
  let J := ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}
  let g : J → D₂ := fun i => (F₂.obj (K₂.X i.1.1)).obj (L₂.X i.1.2)
  let g₁ : J → D₁ := fun i => (F₁.obj (K₁.X i.1.1)).obj (L₁.X i.1.2)
  have h1 : HasCoproduct g := (inferInstance : HasMapBifunctor K₂ L₂ F₂ (ComplexShape.up ℤ)) n
  have h2 : HasCoproduct g₁ := (inferInstance : HasMapBifunctor K₁ L₁ F₁ (ComplexShape.up ℤ)) n
  let e : ∀ i, g₁ i ≅ S.obj (g i) := fun i => @asIso _ _ _ _ (t i.1.1 i.1.2) (hiso _ _)
  have h3 : HasCoproduct (fun i => S.obj (g i)) :=
    hasColimit_of_iso (F := Discrete.functor g₁) (Discrete.natIso fun i => (e i.as).symm)
  have h4 : tmapX t n = Limits.Sigma.map (fun i => (e i).hom) ≫ sigmaComparison S g := by
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h
    refine (ι_tmapX t i₁ i₂ n h).trans ?_
    have h5 : Limits.Sigma.ι g₁ ⟨(i₁, i₂), h⟩ ≫ Limits.Sigma.map (fun i => (e i).hom) ≫
        sigmaComparison S g = t i₁ i₂ ≫ S.map (Limits.Sigma.ι g ⟨(i₁, i₂), h⟩) := by
      rw [Sigma.ι_map_assoc, ι_comp_sigmaComparison]
      rfl
    exact h5.symm
  have h5 : PreservesColimit (Discrete.functor g) S := inferInstance
  have h6 : IsIso (sigmaComparison S g) := by
    rw [← PreservesCoproduct.inv_hom]
    exact ⟨(PreservesCoproduct.iso S g).hom, Iso.inv_hom_id _, Iso.hom_inv_id _⟩
  have h7 : IsIso (Limits.Sigma.map (fun i => (e i).hom) : ∐ g₁ ⟶ ∐ fun i => S.obj (g i)) := by
    refine ⟨(Limits.Sigma.map (fun i => (e i).inv) : (∐ fun i => S.obj (g i)) ⟶ ∐ g₁), ?_, ?_⟩
    · apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_map_assoc, Sigma.ι_map, Iso.hom_inv_id_assoc, Category.comp_id]
    · apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_map_assoc, Sigma.ι_map, Iso.inv_hom_id_assoc, Category.comp_id]
  rw [h4]
  exact IsIso.comp_isIso' h7 h6

/-- If `S` preserves `Type`-indexed coproducts and the `t p q` are isomorphisms, so is `tmap ht`. -/
theorem isIso_tmap [∀ (J : Type), PreservesColimitsOfShape (Discrete J) S]
    (hiso : ∀ p q, IsIso (t p q)) : IsIso (tmap ht) :=
  haveI : ∀ n, IsIso ((tmap ht).f n) := isIso_tmapX hiso
  HomologicalComplex.Hom.isIso_of_components _

section Bifunctors

variable {F F' : A₁ ⥤ B₁ ⥤ D₁} [F.PreservesZeroMorphisms] [∀ A, (F.obj A).PreservesZeroMorphisms]
  [F'.PreservesZeroMorphisms] [∀ A, (F'.obj A).PreservesZeroMorphisms] (e : F ≅ F')
  (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ)

omit [Preadditive D₁] [F.PreservesZeroMorphisms] [∀ A, (F.obj A).PreservesZeroMorphisms]
  [F'.PreservesZeroMorphisms] [∀ A, (F'.obj A).PreservesZeroMorphisms] in
/-- An isomorphism of bifunctors commutes with the differentials of the bicomplexes. -/
private lemma isBiMap_iso : IsBiMap (F₁ := F) (F₂ := F') (S := 𝟭 D₁) (K₁ := K) (L₁ := L) (K₂ := K)
    (L₂ := L) (fun p q => (e.hom.app (K.X p)).app (L.X q)) where
  h₁ p q := congr($(e.hom.naturality (K.d p (p + 1))).app (L.X q))
  h₂ p q := (e.hom.app (K.X p)).naturality (L.d q (q + 1))

variable
  [∀ (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ), HasMapBifunctor K L F (ComplexShape.up ℤ)]
  [∀ (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ),
    HasMapBifunctor K L F' (ComplexShape.up ℤ)]

/-- Isomorphic bifunctors have isomorphic total complexes. -/
@[no_expose]
def tIso : mapBifunctor K L F (ComplexShape.up ℤ) ≅ mapBifunctor K L F' (ComplexShape.up ℤ) :=
  haveI : IsIso (tmap (isBiMap_iso e K L)) := isIso_tmap _ fun _ _ => inferInstance
  asIso (tmap (isBiMap_iso e K L) :
    mapBifunctor K L F (ComplexShape.up ℤ) ⟶ mapBifunctor K L F' (ComplexShape.up ℤ))

variable {K L}

/-- The isomorphism of total complexes induced by an isomorphism of bifunctors is natural. -/
lemma tIso_naturality {K' : CochainComplex A₁ ℤ} {L' : CochainComplex B₁ ℤ} (f : K ⟶ K')
    (g : L ⟶ L') : mapBifunctorMap f g F (ComplexShape.up ℤ) ≫ (tIso e K' L').hom =
      (tIso e K L).hom ≫ mapBifunctorMap f g F' (ComplexShape.up ℤ) := by
  refine tmap_naturality (isBiMap_iso e K L) (isBiMap_iso e K' L') f g f g fun p q => ?_
  change _ = (e.hom.app (K.X p)).app (L.X q) ≫ (F'.map (f.f p)).app (L.X q) ≫
    (F'.obj (K'.X p)).map (g.f q)
  rw [(e.hom.app (K'.X p)).naturality (g.f q), ← Category.assoc, ← Category.assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, e.hom.naturality]

end Bifunctors

end

end MathlibExt.AlgebraicGeometry.FourierMukai.Internal
