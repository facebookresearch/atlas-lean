/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Basic

/-!
# Additive functors and coefficient coherence on mixed complexes

An additive functor acts on both the chain differential and the mixed operator. Natural
transformations act degree by degree and commute with the mixed operator. The construction
uses the existing functor on homological complexes and retains its underlying chain maps.

The coefficient categories and their morphism universes are independent. Exactness is not
needed for this construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- Apply an additive functor to a mixed complex, including its degree-one operator. -/
@[implicit_reducible]
def Functor.mapMixedComplex (F : C ⥤ D) [F.Additive] :
    MixedComplex C ⥤ MixedComplex D where
  obj M :=
    { underlying := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying
      B n := F.map (M.B n)
      B_sq n := by
        change F.map (M.B n) ≫ F.map (M.B (n + 1)) = 0
        rw [← F.map_comp, M.B_sq, F.map_zero]
      B_b_zero := by
        change F.map (M.B 0) ≫ F.map (M.underlying.d 1 0) = 0
        rw [← F.map_comp, M.B_b_zero, F.map_zero]
      anticomm n := by
        change F.map (M.B (n + 1)) ≫ F.map (M.underlying.d (n + 2) (n + 1)) +
          F.map (M.underlying.d (n + 1) n) ≫ F.map (M.B n) = 0
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, M.anticomm, F.map_zero] }
  map {M N} f :=
    { underlying := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying
      comm_B' n := by
        change F.map (f.underlying.f n) ≫ F.map (N.B n) =
          F.map (M.B n) ≫ F.map (f.underlying.f (n + 1))
        rw [← F.map_comp, ← F.map_comp, f.comm_B] }
  map_id M := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_id M.underlying
  map_comp f g := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp
      f.underlying g.underlying

@[simp]
theorem Functor.mapMixedComplex_obj_underlying (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) :
    (F.mapMixedComplex.obj M).underlying =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying :=
  rfl

@[simp]
theorem Functor.mapMixedComplex_obj_B (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) (n : ℕ) :
    (F.mapMixedComplex.obj M).B n = F.map (M.B n) :=
  rfl

@[simp]
theorem Functor.mapMixedComplex_map_underlying (F : C ⥤ D) [F.Additive]
    {M N : MixedComplex C} (f : M ⟶ N) :
    (F.mapMixedComplex.map f).underlying =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying :=
  rfl

instance (F : C ⥤ D) [F.Additive] : F.mapMixedComplex.Additive where
  map_add {M N f g} := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_add
      f.underlying g.underlying

instance (F : C ⥤ D) [F.Additive] [F.Faithful] : F.mapMixedComplex.Faithful where
  map_injective {M N} f g h := by
    apply MixedComplex.hom_ext
    apply (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_injective
    exact congrArg
      (fun a : F.mapMixedComplex.obj M ⟶ F.mapMixedComplex.obj N => a.underlying) h

instance (F : C ⥤ D) [F.Additive] [F.Faithful] [F.Full] :
    F.mapMixedComplex.Full where
  map_surjective {M N} f := by
    obtain ⟨g, hg⟩ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_surjective
      f.underlying
    have hcomponent (n : ℕ) : F.map (g.f n) = f.underlying.f n :=
      congrArg
        (fun a : (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying ⟶
          (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj N.underlying => a.f n) hg
    refine ⟨{ underlying := g, comm_B' := ?_ }, ?_⟩
    · intro n
      apply F.map_injective
      rw [F.map_comp, F.map_comp, hcomponent n, hcomponent (n + 1)]
      exact f.comm_B n
    · apply MixedComplex.hom_ext
      exact hg

/-- Apply a natural transformation degree by degree to mixed complexes. -/
@[implicit_reducible]
def NatTrans.mapMixedComplex {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) : F.mapMixedComplex ⟶ G.mapMixedComplex where
  app M :=
    { underlying := (α.mapHomologicalComplex (ComplexShape.down ℕ)).app M.underlying
      comm_B' n := by
        change α.app (M.underlying.X n) ≫ G.map (M.B n) =
          F.map (M.B n) ≫ α.app (M.underlying.X (n + 1))
        exact (α.naturality (M.B n)).symm }
  naturality M N f := by
    apply MixedComplex.hom_ext
    exact (α.mapHomologicalComplex (ComplexShape.down ℕ)).naturality f.underlying

@[simp]
theorem NatTrans.mapMixedComplex_app_underlying {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (M : MixedComplex C) :
    (α.mapMixedComplex.app M).underlying =
      (α.mapHomologicalComplex (ComplexShape.down ℕ)).app M.underlying :=
  rfl

@[simp]
theorem NatTrans.mapMixedComplex_app_f {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (M : MixedComplex C) (n : ℕ) :
    (α.mapMixedComplex.app M).underlying.f n = α.app (M.underlying.X n) :=
  rfl

@[simp]
theorem NatTrans.mapMixedComplex_id (F : C ⥤ D) [F.Additive] :
    (𝟙 F).mapMixedComplex = 𝟙 F.mapMixedComplex := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

@[simp]
theorem NatTrans.mapMixedComplex_comp {F G H : C ⥤ D}
    [F.Additive] [G.Additive] [H.Additive] (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).mapMixedComplex = α.mapMixedComplex ≫ β.mapMixedComplex := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

@[simp]
theorem NatTrans.mapMixedComplex_zero (F G : C ⥤ D) [F.Additive] [G.Additive] :
    (0 : F ⟶ G).mapMixedComplex = 0 := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

@[simp]
theorem NatTrans.mapMixedComplex_add {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α β : F ⟶ G) :
    (α + β).mapMixedComplex = α.mapMixedComplex + β.mapMixedComplex := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

/-- A natural isomorphism of additive functors preserves the mixed operator as well as
the chain complex. -/
@[implicit_reducible]
def NatIso.mapMixedComplex {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) : F.mapMixedComplex ≅ G.mapMixedComplex where
  hom := e.hom.mapMixedComplex
  inv := e.inv.mapMixedComplex
  hom_inv_id := by
    rw [← NatTrans.mapMixedComplex_comp, e.hom_inv_id, NatTrans.mapMixedComplex_id]
  inv_hom_id := by
    rw [← NatTrans.mapMixedComplex_comp, e.inv_hom_id, NatTrans.mapMixedComplex_id]

/-- The identity coefficient isomorphism induces the identity mixed isomorphism. -/
@[simp]
theorem NatIso.mapMixedComplex_refl (F : C ⥤ D) [F.Additive] :
    (Iso.refl F).mapMixedComplex = Iso.refl F.mapMixedComplex := by
  apply Iso.ext
  exact NatTrans.mapMixedComplex_id F

/-- Reversing coefficient isomorphisms reverses their mixed-complex comparisons. -/
@[simp]
theorem NatIso.mapMixedComplex_symm {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) : e.symm.mapMixedComplex = e.mapMixedComplex.symm := by
  apply Iso.ext
  rfl

/-- Successive coefficient isomorphisms give the same mixed comparison as their composite. -/
theorem NatIso.mapMixedComplex_trans {F G H : C ⥤ D}
    [F.Additive] [G.Additive] [H.Additive] (e : F ≅ G) (e' : G ≅ H) :
    (e ≪≫ e').mapMixedComplex = e.mapMixedComplex ≪≫ e'.mapMixedComplex := by
  apply Iso.ext
  exact NatTrans.mapMixedComplex_comp e.hom e'.hom

/-- Applying a first additive functor commutes with a later coefficient transformation. -/
theorem NatTrans.mapMixedComplex_whiskerLeft (F : C ⥤ D) [F.Additive]
    {G H : D ⥤ E} [G.Additive] [H.Additive] (α : G ⟶ H) :
    (Functor.whiskerLeft F α).mapMixedComplex =
      Functor.whiskerLeft F.mapMixedComplex α.mapMixedComplex := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

/-- Applying a later additive functor commutes with an earlier coefficient transformation. -/
theorem NatTrans.mapMixedComplex_whiskerRight {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (H : D ⥤ E) [H.Additive] :
    (Functor.whiskerRight α H).mapMixedComplex =
      Functor.whiskerRight α.mapMixedComplex H.mapMixedComplex := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

/-- The identity additive functor induces the identity functor on mixed complexes. The
underlying comparison is the existing comparison for homological complexes. -/
@[implicit_reducible]
def Functor.mapMixedComplexIdIso (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    (𝟭 C).mapMixedComplex ≅ 𝟭 (MixedComplex C) :=
  NatIso.ofComponents (fun M =>
    let e := (Functor.mapHomologicalComplexIdIso C (ComplexShape.down ℕ)).app M.underlying
    { hom :=
        { underlying := e.hom
          comm_B' n := by
            change 𝟙 (M.underlying.X n) ≫ M.B n =
              M.B n ≫ 𝟙 (M.underlying.X (n + 1))
            simp }
      inv :=
        { underlying := e.inv
          comm_B' n := by
            change 𝟙 (M.underlying.X n) ≫ M.B n =
              M.B n ≫ 𝟙 (M.underlying.X (n + 1))
            simp }
      hom_inv_id := by
        apply MixedComplex.hom_ext
        exact e.hom_inv_id
      inv_hom_id := by
        apply MixedComplex.hom_ext
        exact e.inv_hom_id }) (by
    intro M N f
    apply MixedComplex.hom_ext
    exact (Functor.mapHomologicalComplexIdIso C (ComplexShape.down ℕ)).hom.naturality
      f.underlying)

/-- Comparison for a composite of additive functors. It is induced by the supplied
natural isomorphism, with no new chain or mixed-operator model. -/
@[implicit_reducible]
def Functor.mapMixedComplexCompIso {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H) :
    F.mapMixedComplex ⋙ G.mapMixedComplex ≅ H.mapMixedComplex :=
  e.mapMixedComplex

/-- An additive equivalence induces an equivalence of mixed-complex categories. -/
@[implicit_reducible]
def Equivalence.mapMixedComplex (e : C ≌ D) [e.functor.Additive] [e.inverse.Additive] :
    MixedComplex C ≌ MixedComplex D where
  functor := e.functor.mapMixedComplex
  inverse := e.inverse.mapMixedComplex
  unitIso := (Functor.mapMixedComplexIdIso C).symm ≪≫ e.unitIso.mapMixedComplex
  counitIso := e.counitIso.mapMixedComplex ≪≫ Functor.mapMixedComplexIdIso D

end CategoryTheory
