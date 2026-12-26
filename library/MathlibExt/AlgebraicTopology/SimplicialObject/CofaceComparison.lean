/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Coface comparisons and alternating complex maps

For cosimplicial objects A and B in a category C, a coface comparison consists of maps e_n : Aⁿ
→ Bⁿ satisfying δ_i^A ≫ e_{n+1} = e_n ≫ δ_i^B. It is natural for all injective simplex maps. In
a preadditive category these components form a map of alternating coface complexes, with
differential ∑_i (−1)^i δ_i; degreewise isomorphisms give an isomorphism of these complexes.

Degreewise coface isomorphisms induce isomorphisms of the alternating complexes. Natural
isomorphisms of coefficient functors transport this data, with independent coefficient-category
universes. Front/back pairings and their cohomology specializations use this generic interface
in the corresponding cup and homology modules.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe uC vC uD vD uE vE
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

open scoped BigOperators

namespace AlgebraicTopology.CosimplicialCup

variable {C : Type uC} [Category.{vC} C]

/-- Let C be a category and A,B cosimplicial objects of C. A CofaceComparison consists of maps e_n :
Aⁿ → Bⁿ for n ∈ ℕ such that δ_i^A ≫ e_{n+1} = e_n ≫ δ_i^B for every i ∈ Fin(n+2). Compatibility
with codegeneracies is not part of this data. -/
structure CofaceComparison (A B : CosimplicialObject C) where
  /-- Let C be a category, A,B cosimplicial objects, and e a coface comparison. The component
  e.app(n) is its map A([n]) → B([n]) in cosimplicial degree n. -/
  app (n : ℕ) : A.obj (SimplexCategory.mk n) ⟶ B.obj (SimplexCategory.mk n)
  /-- Let C be a category and e : A → B a coface comparison between cosimplicial objects. For n ∈ ℕ
and i ∈ Fin(n+2), its coface law is δ_i^A ≫ e_{n+1} = e_n ≫ δ_i^B as maps Aⁿ → B^{n+1}. -/
  coface (n : ℕ) (i : Fin (n + 2)) :
    A.δ i ≫ app (n + 1) = app n ≫ B.δ i

set_option backward.isDefEq.respectTransparency.types false in
/-- Let C be a category, A,B cosimplicial objects and e a coface comparison. For an injective
simplex map f : [m] → [n], one has A(f) ≫ e_n = e_m ≫ B(f). The coface-square laws alone imply
this naturality. -/
theorem CofaceComparison.naturality_mono {A B : CosimplicialObject C}
    (e : CofaceComparison A B) {x y : SimplexCategory} (f : x ⟶ y) [Mono f] :
    A.map f ≫ e.app y.len = e.app x.len ≫ B.map f := by
  let P : MorphismProperty SimplexCategory :=
    fun x y f => A.map f ≫ e.app y.len = e.app x.len ≫ B.map f
  apply SimplexCategory.mono_induction (motive := P) ?_ ?_ f
  · intro x
    dsimp only [P]
    simp only [A.map_id, B.map_id, Category.id_comp, Category.comp_id]
  · intro x y f i hf
    dsimp only [P] at hf ⊢
    have hδ : A.map (SimplexCategory.δ i) ≫ e.app (y.len + 1) =
        e.app y.len ≫ B.map (SimplexCategory.δ i) := e.coface y.len i
    simp only [Functor.map_comp]
    rw [Category.assoc, hδ, ← Category.assoc, hf, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in
/-- Let C be preadditive, A,B cosimplicial objects, and e a coface comparison. Its components e_n
form a map Alt(A) → Alt(B) of nonnegative cochain complexes, where Alt(A)^n=Aⁿ and
d_A^n=∑_{i∈Fin(n+2)}(−1)^i δ_i^A. -/
def CofaceComparison.alternatingMap [Preadditive C] {A B : CosimplicialObject C}
    (e : CofaceComparison A B) :
    AlternatingCofaceMapComplex.obj A ⟶ AlternatingCofaceMapComplex.obj B :=
  CochainComplex.ofHom e.app fun n => by
    dsimp only [AlternatingCofaceMapComplex.obj]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    symm
    change e.app n ≫ (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • B.δ i) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • A.δ i) ≫ e.app (n + 1)
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, e.coface n i]

/-- Let C be a category and A,B cosimplicial objects. A CofaceIso consists of isomorphisms e_n : Aⁿ
≅ Bⁿ for all n ∈ ℕ whose forward maps satisfy δ_i^A ≫ e_{n+1}.hom = e_n.hom ≫ δ_i^B for i ∈
Fin(n+2). -/
structure CofaceIso (A B : CosimplicialObject C) where
  /-- Let C be a category, A,B cosimplicial objects and e a coface-compatible isomorphism.
  The component e.app(n) is the isomorphism A([n]) ≅ B([n]) in degree n. -/
  app (n : ℕ) : A.obj (SimplexCategory.mk n) ≅ B.obj (SimplexCategory.mk n)
  /-- Let C be a category and e a coface-compatible degreewise isomorphism between cosimplicial
objects A,B. For n ∈ ℕ and i ∈ Fin(n+2), δ_i^A ≫ e_{n+1}.hom = e_n.hom ≫ δ_i^B. -/
  coface (n : ℕ) (i : Fin (n + 2)) :
    A.δ i ≫ (app (n + 1)).hom = (app n).hom ≫ B.δ i

/-- Let C be a category and e a coface-compatible degreewise isomorphism A ≅ B of cosimplicial
objects. The coface comparison homComparison has degree-n map e_n.hom : Aⁿ → Bⁿ and the given
forward coface-square laws. -/
def CofaceIso.homComparison {A B : CosimplicialObject C} (e : CofaceIso A B) :
    CofaceComparison A B := ⟨fun n => (e.app n).hom, e.coface⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Let C be a category and e a coface-compatible degreewise isomorphism A ≅ B. Its inverses e_n.inv
form a coface comparison B → A, with δ_i^B ≫ e_{n+1}.inv = e_n.inv ≫ δ_i^A. -/
def CofaceIso.invComparison {A B : CosimplicialObject C} (e : CofaceIso A B) :
    CofaceComparison B A where
  app n := (e.app n).inv
  coface n i := by
    rw [← cancel_mono (e.app (n + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [e.coface n i]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Let C be preadditive and e a coface-compatible degreewise isomorphism between cosimplicial
objects A,B. The forward and inverse comparisons form an isomorphism Alt(A) ≅ Alt(B), with
degree-n maps e_n.hom and e_n.inv. The alternating differential is ∑_i(−1)^iδ_i. -/
def CofaceIso.alternatingIso [Preadditive C] {A B : CosimplicialObject C}
    (e : CofaceIso A B) :
    AlternatingCofaceMapComplex.obj A ≅ AlternatingCofaceMapComplex.obj B where
  hom := e.homComparison.alternatingMap
  inv := e.invComparison.alternatingMap
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext n
    change (e.app n).hom ≫ (e.app n).inv = 𝟙 _
    exact (e.app n).hom_inv_id
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext n
    change (e.app n).inv ≫ (e.app n).hom = 𝟙 _
    exact (e.app n).inv_hom_id


set_option backward.isDefEq.respectTransparency.types false in
/-- Let C,D,E be categories, A a cosimplicial C-object, B a cosimplicial D-object, J : C → D, Γ : C
→ E, I : D → E, and g : Γ ≅ IJ a natural isomorphism. A coface-compatible isomorphism a : J(A) ≅
B gives one Γ(A) ≅ I(B), whose degree-n component is g_{Aⁿ} followed by I(a_n). -/
def cofaceIsoWhiskerNatIso {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
    (A : CosimplicialObject C) (B : CosimplicialObject D) (J : C ⥤ D)
    (Γ : C ⥤ E) (I : D ⥤ E) (g : Γ ≅ J ⋙ I)
    (a : CosimplicialCup.CofaceIso (A ⋙ J) B) :
    CosimplicialCup.CofaceIso (A ⋙ Γ) (B ⋙ I) where
  app n := g.app (A.obj (SimplexCategory.mk n)) ≪≫ I.mapIso (a.app n)
  coface n i := by
    have hg : Γ.map (A.δ i) ≫ g.hom.app (A.obj (SimplexCategory.mk (n + 1))) =
        g.hom.app (A.obj (SimplexCategory.mk n)) ≫ I.map (J.map (A.δ i)) :=
      g.hom.naturality (A.δ i)
    have ha : J.map (A.δ i) ≫ (a.app (n + 1)).hom = (a.app n).hom ≫ B.δ i :=
      a.coface n i
    change Γ.map (A.δ i) ≫
        (g.hom.app (A.obj (SimplexCategory.mk (n + 1))) ≫ I.map (a.app (n + 1)).hom) =
      (g.hom.app (A.obj (SimplexCategory.mk n)) ≫ I.map (a.app n).hom) ≫ I.map (B.δ i)
    rw [← Category.assoc, hg, Category.assoc, ← I.map_comp, ha,
      I.map_comp, ← Category.assoc]

end AlgebraicTopology.CosimplicialCup
