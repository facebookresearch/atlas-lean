/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.InducedIso
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Ordinary tests for the homotopy category

Use the two-coskeletality of a nerve to realize functors on the homotopy
category by simplicial maps. The category mapping into the given simplicial
set can have a smaller morphism universe than the test category.
-/

open CategoryTheory CategoryTheory.Functor Opposite SSet
open scoped Simplicial

universe u v

namespace MathlibExt.AlgebraicTopology.NerveLocalization

open QuasicategoricalModels SSet.Truncated.HomotopyCategory

noncomputable section

variable {X Y : SSet.{u}} {T : Type u} [SmallCategory T]

private lemma trunc_bijective :
    Function.Bijective (fun f : X ⟶ nerve T => (truncation 2).map f) := by
  let i := (nerve T).isoCoskOfIsCoskeletal 2
  let e := (coskAdj 2).homEquiv X ((truncation 2).obj (nerve T))
  have he (f : X ⟶ nerve T) : e ((truncation 2).map f) = f ≫ i.hom := by
    rw [← Category.comp_id ((truncation 2).map f)]
    exact ((coskAdj 2).homEquiv_naturality_left f (𝟙 _)).trans
      (congrArg (f ≫ ·) ((coskAdj 2).homEquiv_id _))
  constructor
  · intro f g h
    exact (cancel_mono i.hom).mp ((he f).symm.trans ((congrArg e h).trans (he g)))
  · intro g
    refine ⟨e g ≫ i.inv, e.injective ?_⟩
    erw [he, Category.assoc, i.inv_hom_id, Category.comp_id]

/-- The bijection with ordinary functors into a small category, using
`Truncated.HomotopyCategory.functorEquiv` on the two-truncation. -/
public def readNerve : (X ⟶ nerve T) ≃ (X.HomotopyCategory ⥤ T) :=
  (Equiv.ofBijective _ trunc_bijective).trans functorEquiv.symm

/-- Reading an ordinary test after restriction along a simplicial map
is precomposition on homotopy categories. -/
public lemma readNerve_comp (f : X ⟶ Y) (g : Y ⟶ nerve T) :
    readNerve (f ≫ g) = mapHomotopyCategory f ⋙ readNerve g := by
  change descOfTruncation ((truncation 2).map (f ≫ g)) = _
  rw [Functor.map_comp, descOfTruncation_comp]
  rfl

/-- A path in the functor core gives an isomorphism of the corresponding
functors to the small category `T`. -/
public lemma readNerve_iso {f g : X ⟶ nerve T} (h : functorClass f = functorClass g) :
    Nonempty (readNerve f ≅ readNerve g) := by
  obtain ⟨i⟩ := iso_of_functorClass_eq h
  have eq (k : X ⟶ nerve T) :
      mapHomotopyCategory k ⋙ readNerve (𝟙 (nerve T)) = readNerve k := by
    rw [← readNerve_comp, Category.comp_id]
  rw [← eq f, ← eq g]
  exact ⟨isoWhiskerRight i _⟩

variable {A : Type u} [Category.{v} A]

/-- Send objects and arrows to their vertices and generating arrows
in the homotopy category of a nerve, allowing smaller hom universes. -/
@[expose] public def generators (A : Type u) [Category.{v} A] :
    A ⥤ (nerve A).HomotopyCategory where
  obj x := SSet.HomotopyCategory.mk (X := nerve A) (nerveEquiv.symm x)
  map f := SSet.HomotopyCategory.homMk (nerve.edgeMk f)
  map_id x := by
    rw [nerve.edgeMk_id]
    exact SSet.HomotopyCategory.homMk_id _
  map_comp f g := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).mpr rfl
    exact (SSet.HomotopyCategory.homMk_comp_homMk t).symm

variable {D : Type (max u v)} [SmallCategory D]

/-- Precomposition by the nerve generators detects equality of functors
to a small category, including when arrows of `A` are in a lower universe. -/
public lemma generators_injective :
    Function.Injective (fun F : (nerve A).HomotopyCategory ⥤ D => generators A ⋙ F) := by
  intro F G h
  have ho (x : A) := CategoryTheory.Functor.congr_obj h x
  refine Truncated.HomotopyCategory.functor_ext (fun x => ?_) ?_
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact ho x
  · intro x y e
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective (Edge.ofTruncated e)
    exact CategoryTheory.Functor.congr_hom h f

private def nerveTest (Q : A ⥤ D) : nerve A ⟶ nerve D where
  app _ := ↾fun x => x ⋙ Q
  naturality _ _ _ := rfl

private lemma nerveTest_edge (Q : A ⥤ D) {x y : A} (f : x ⟶ y) :
    (nerveTest Q).app (op ⦋1⦌) (nerve.edgeMk f).edge = (nerve.edgeMk (Q.map f)).edge :=
  ComposableArrows.ext₁ rfl rfl (by
    erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl)

private lemma inverse_edge {D : Type u} [SmallCategory D] {x y : D} (f : x ⟶ y) [IsIso f] :
    IsEquivalenceEdge (nerve D) (nerve.edgeMk f).edge := by
  obtain ⟨a⟩ := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).mpr (IsIso.hom_inv_id f)
  obtain ⟨b⟩ := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).mpr (IsIso.inv_hom_id f)
  rw [nerve.edgeMk_id] at a b
  refine ⟨(nerve.edgeMk (inv f)).edge, a.simplex, b.simplex, a.d₂, a.d₀, ?_, b.d₂, b.d₀, ?_⟩
  · rw [a.d₁, (nerve.edgeMk f).src_eq]
    rfl
  · rw [b.d₁, (nerve.edgeMk f).tgt_eq]
    rfl

/-- For an ordinary functor into a small category `D`, even with a smaller
hom universe in the source, its nerve is read back as the same functor
and sends every arrow inverted by the functor to a native equivalence edge. -/
public theorem exists_nerve_test (Q : A ⥤ D) :
    ∃ q : nerve A ⟶ nerve D, generators A ⋙ readNerve q = Q ∧
      ∀ (x y : A) (f : x ⟶ y), IsIso (Q.map f) →
        IsEquivalenceEdge (nerve D) (q.app _ (nerve.edgeMk f).edge) := by
  refine ⟨nerveTest Q, ?_, fun x y f hf => ?_⟩
  · refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    change (descOfTruncation ((truncation 2).map (nerveTest Q))).map
      (homMk (nerve.edgeMk f).toTruncated) = Q.map f
    erw [descOfTruncation_map_homMk]
    change nerve.homEquiv ((nerve.edgeMk f).map (nerveTest Q)) = Q.map f
    simp only [nerve.homEquiv, Equiv.coe_fn_mk]
    erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  · rw [nerveTest_edge]
    exact inverse_edge _

end

end MathlibExt.AlgebraicTopology.NerveLocalization
