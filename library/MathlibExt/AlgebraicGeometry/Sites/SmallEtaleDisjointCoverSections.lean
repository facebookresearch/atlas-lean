/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Sections on disjoint small étale covers

On a jointly surjective family of monomorphisms with pairwise disjoint
underlying ranges, the restrictions of a sheaf form a product cone.
Compatibility on distinct pieces follows from the empty covering sieve
on their common domains.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {A : Type v} [Category.{w} A]

private theorem sections_hom_eq_of_empty (F : Sheaf X.smallEtaleTopology A)
    {W : X.Etale} (hW : IsEmpty W.left) {E : A}
    (a b : E ⟶ F.obj.obj (op W)) : a = b := by
  let U : Empty → X.Etale := Empty.elim
  let f : (i : Empty) → U i ⟶ W := fun i => i.elim
  have hcover : Sieve.ofArrows U f ∈ X.smallEtaleTopology W := by
    apply (ofArrows_mem_smallEtaleTopology_iff f).2
    ext x
    exact (hW.false x).elim
  exact F.property.hom_ext_ofArrows f hcover (fun i => i.elim)

variable {W : X.Etale} {I : Type t} {U : I → X.Etale}

private theorem disjointCover_compatible (F : Sheaf X.smallEtaleTopology A)
    (f : ∀ i, U i ⟶ W) [∀ i, Mono (f i)]
    (hdisjoint : Pairwise fun i j => Disjoint (Set.range (f i).left) (Set.range (f j).left))
    {E : A} (s : ∀ i, E ⟶ F.obj.obj (op (U i)))
    {V : X.Etale} {i j : I} (a : V ⟶ U i) (b : V ⟶ U j)
    (h : a ≫ f i = b ≫ f j) :
    s i ≫ F.obj.map a.op = s j ≫ F.obj.map b.op := by
  classical
  by_cases hij : i = j
  · subst j
    have hab : a = b := (cancel_mono (f i)).1 h
    rw [hab]
  · let G : X.Etale ⥤ Scheme.{u} := Etale.forget X ⋙ CategoryTheory.Over.forget X
    have hleft : a.left ≫ (f i).left = b.left ≫ (f j).left :=
      (G.map_comp a (f i)).symm.trans ((G.congr_map h).trans (G.map_comp b (f j)))
    have hV : IsEmpty V.left := ⟨fun v => by
      have hp : (f i).left (a.left v) = (f j).left (b.left v) :=
        (Scheme.Hom.comp_apply a.left (f i).left v).symm.trans
          ((congrArg (fun k : V.left ⟶ W.left => k v) hleft).trans
            (Scheme.Hom.comp_apply b.left (f j).left v))
      exact (Set.disjoint_iff_forall_ne.mp (hdisjoint hij)) ⟨a.left v, rfl⟩
        ⟨b.left v, rfl⟩ hp⟩
    exact sections_hom_eq_of_empty F hV _ _

/-- The actual section restrictions along a disjoint covering family give the product cone. -/
def isLimitSectionsOfDisjointEtaleCover (F : Sheaf X.smallEtaleTopology A)
    (f : ∀ i, U i ⟶ W) [∀ i, Mono (f i)]
    (hcover : ⋃ i, Set.range (f i).left = Set.univ)
    (hdisjoint : Pairwise fun i j => Disjoint (Set.range (f i).left) (Set.range (f j).left)) :
    IsLimit (Fan.mk (F.obj.obj (op W)) (fun i => F.obj.map (f i).op)) := by
  have hc : Sieve.ofArrows U f ∈ X.smallEtaleTopology W :=
    (ofArrows_mem_smallEtaleTopology_iff f).2 hcover
  let lift (s : Fan fun i : I => F.obj.obj (op (U i))) : s.pt ⟶ F.obj.obj (op W) :=
    F.property.amalgamateOfArrows f hc s.proj
      (fun ⦃V : X.Etale⦄ ⦃i j : I⦄ (a : V ⟶ U i) (b : V ⟶ U j) h =>
        disjointCover_compatible F f hdisjoint s.proj (V := V) (i := i) (j := j) a b h)
  have hfac (s : Fan fun i : I => F.obj.obj (op (U i))) (i : I) :
      lift s ≫ F.obj.map (f i).op = s.proj i :=
    F.property.amalgamateOfArrows_map f hc s.proj
      (fun ⦃V : X.Etale⦄ ⦃j k : I⦄ (a : V ⟶ U j) (b : V ⟶ U k) h =>
        disjointCover_compatible F f hdisjoint s.proj (V := V) (i := j) (j := k) a b h) i
  refine Fan.IsLimit.mk _ lift hfac ?_
  intro s m hm
  exact F.property.hom_ext_ofArrows f hc (fun i => (hm i).trans (hfac s i).symm)

end AlgebraicGeometry.Scheme
