/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.BarCounitTest

/-!
# Maps and the first counit of the direct-sum bar construction

In a preadditive category with countable coproducts, let an additive
endofunctor preserve these coproducts. A natural transformation to the
identity gives a bar functor on unbounded cochains. If the transformation
splits naturally after an additive functor, inserting the section on the left
contracts the image of the augmented total. With binary biproducts in the
source and an abelian target, the image of the augmentation is then a
quasi-isomorphism.
-/

@[expose] public noncomputable section

namespace CategoryTheory.BarTotal

open Limits Preadditive

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] (G : C ⥤ C)
  {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y)

/-- Map the coefficient of a single word through all its outer layers. -/
def wordMap : ∀ n i, word G X n i ⟶ word G Y n i
  | 0, i => f.f i
  | n + 1, i => G.map (wordMap n (i + 1))

variable [HasColimitsOfShape (Discrete ℕ) C]

/-- The length-preserving map of direct sums induced by a cochain map. -/
def totalMap (i : ℤ) : total G X i ⟶ total G Y i :=
  Sigma.desc fun n => wordMap G f n i ≫ inc G Y i n

/-- The map on one summand is `wordMap`, by `Sigma.ι_comp_desc`. -/
@[reassoc]
lemma inc_totalMap (n : ℕ) (i : ℤ) : inc G X i n ≫ totalMap G f i =
    wordMap G f n i ≫ inc G Y i n := by
  unfold inc totalMap
  rw [Sigma.ι_comp_desc]
  rfl

/-- Identity maps act identically on the whole direct sum. -/
@[simp]
lemma totalMap_id (X : CochainComplex C ℤ) (i : ℤ) : totalMap G (𝟙 X) i = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  have h (j : ℤ) : wordMap G (𝟙 X) n j = 𝟙 _ := by
    induction n generalizing j with
    | zero => rw [wordMap]; rfl
    | succ n ih => rw [wordMap, ih, G.map_id]
  change inc G X i n ≫ _ = inc G X i n ≫ _
  rw [inc_totalMap, h, Category.id_comp, Category.comp_id]

/-- Mapping the coefficient of a bar total respects composition. -/
lemma totalMap_comp (g : Y ⟶ Z) (i : ℤ) :
    totalMap G (f ≫ g) i = totalMap G f i ≫ totalMap G g i := by
  apply Sigma.hom_ext
  intro n
  have h (j : ℤ) : wordMap G (f ≫ g) n j = wordMap G f n j ≫ wordMap G g n j := by
    induction n generalizing j with
    | zero => rw [wordMap, wordMap, wordMap]; rfl
    | succ n ih => rw [wordMap, ih, G.map_comp, wordMap, wordMap]
  change inc G X i n ≫ _ = inc G X i n ≫ _
  rw [inc_totalMap, h, inc_totalMap_assoc, inc_totalMap, Category.assoc]

variable [PreservesColimitsOfShape (Discrete ℕ) G]

/-- Mapping the coefficient commutes with prepending a layer of `G`. -/
@[reassoc]
lemma cons_totalMap (i : ℤ) : cons G X i ≫ totalMap G f i =
    G.map (totalMap G f (i + 1)) ≫ cons G Y i := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit G
    (fun n => word G X n (i + 1)))
  intro n
  change G.map (inc G X (i + 1) n) ≫ _ = G.map (inc G X (i + 1) n) ≫ _
  rw [inc_cons_assoc, inc_totalMap, wordMap, ← G.map_comp_assoc,
    inc_totalMap, G.map_comp, Category.assoc, inc_cons]

/-- Projection onto the augmentation target commutes with coefficient maps. -/
@[reassoc]
lemma totalMap_first (i : ℤ) :
    totalMap G f i ≫ first G Y i = first G X i ≫ f.f i := by
  rw [← Category.id_comp (totalMap G f i), ← decompose G X i]
  simp only [add_comp, Category.assoc, cons_totalMap, inc_totalMap, wordMap,
    cons_first, inc_first, comp_zero, add_zero]
  erw [Category.comp_id]

/-- Projecting away the empty words gives the shifted map on the bar. -/
@[reassoc]
lemma totalMap_rest (i : ℤ) :
    totalMap G f i ≫ rest G Y i = rest G X i ≫ G.map (totalMap G f (i + 1)) := by
  rw [← Category.id_comp (totalMap G f i), ← decompose G X i]
  simp only [add_comp, Category.assoc, cons_totalMap, inc_totalMap, cons_rest,
    inc_rest, comp_zero, zero_add, Category.comp_id]

variable {G} (ε : G ⟶ 𝟭 C)

/-- A cochain map induces a cochain map of augmented totals. -/
@[reassoc]
lemma totalMap_d (i : ℤ) :
    totalMap G f i ≫ d Y ε i = d X ε i ≫ totalMap G f (i + 1) := by
  apply Sigma.hom_ext
  intro n
  change inc G X i n ≫ _ = inc G X i n ≫ _
  induction n generalizing i with
  | zero =>
    rw [inc_totalMap_assoc, wordMap, inc_d, inc_d_assoc, inc_totalMap, wordMap,
      f.comm_assoc]
  | succ n ih =>
    rw [← inc_cons, Category.assoc, Category.assoc, cons_totalMap_assoc, cons_d,
      cons_d_assoc, sub_comp, Category.assoc, cons_totalMap, comp_sub (G.map (totalMap _ _ _)),
      ε.naturality, Functor.id_map, ← G.map_comp_assoc, ← G.map_comp_assoc]
    simp only [comp_sub, ← G.map_comp_assoc, ih]

variable [G.Additive]

/-- The induced morphism on the unaugmented cochain complexes. -/
def barMap : bar X ε ⟶ bar Y ε :=
  CochainComplex.ofHom (fun i => G.map (totalMap G f i)) (fun i => by
    have hb (V : CochainComplex C ℤ) : (bar V ε).d i (i + 1) = barD V ε i :=
      CochainComplex.of_d _ (barD V ε) _
    rw [hb, hb, barD, barD, comp_sub, sub_comp, ε.naturality_assoc, Functor.id_map,
      totalMap_rest, ← G.map_comp, ← G.map_comp, totalMap_d, Category.assoc])

/-- The bar construction acts functorially on integer cochain complexes. -/
def resolution : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj V := bar V ε
  map g := barMap g ε
  map_id V := by
    ext i
    change G.map (totalMap G (𝟙 V) i) = 𝟙 _
    rw [totalMap_id, G.map_id]
  map_comp g h := by
    ext i
    change G.map (totalMap G (g ≫ h) i) = G.map (totalMap G g i) ≫ G.map (totalMap G h i)
    rw [totalMap_comp, G.map_comp]

/-- Natural augmentation of the unbounded bar. -/
def counit : resolution ε ⟶ 𝟭 _ where
  app V := augmentation V ε
  naturality V W g := by
    ext i
    change G.map (totalMap G g i) ≫ aug W ε i = aug V ε i ≫ g.f i
    rw [aug, aug, ε.naturality_assoc, Functor.id_map, totalMap_first, Category.assoc]

section First

variable (X) {D : Type*} [Category* D] [Preadditive D] (U : C ⥤ D) [U.Additive]
  (η : U ⟶ G ⋙ U)

/-- Insertion at the left end after applying `U`. -/
def prepend (i : ℤ) : U.obj (total G X (i + 1)) ⟶ U.obj (total G X i) :=
  η.app _ ≫ U.map (cons G X i)

omit [G.Additive] in
/-- Let `C` and `D` be preadditive, let `C` have countable coproducts preserved by the
endofunctor `G`, and let `U : C ⥤ D` be additive. If `η : U ⟶ G ⋙ U` naturally splits the
image of `ε : G ⟶ 𝟭 C` under `U`, left insertion after applying `U` satisfies the contraction
equation in each degree of the augmented total. -/
lemma prepend_contract (hη : ∀ V, η.app V ≫ U.map (ε.app V) = 𝟙 _) (i : ℤ) :
    prepend X U η i ≫ U.map (d X ε i) +
      U.map (d X ε (i + 1)) ≫ prepend X U η (i + 1) = 𝟙 _ := by
  rw [prepend, prepend, Category.assoc, ← U.map_comp, cons_d, U.map_sub,
    comp_sub, hη, U.map_comp, η.naturality_assoc, Functor.comp_map, sub_add_cancel]

variable [HasBinaryBiproducts C]

/-- Let `C` be preadditive with binary biproducts and countable coproducts, and let `G` be an
additive endofunctor preserving countable coproducts. If an additive functor `V` to an abelian
category sends `ε : G ⟶ 𝟭 C` to a transformation with a natural section, it sends the bar
augmentation of `X` to a quasi-isomorphism. -/
theorem quasiIso_first {E : Type*} [Category* E] [Abelian E] (V : C ⥤ E) [V.Additive]
    (s : V ⟶ G ⋙ V) (hs : ∀ A, s.app A ≫ V.map (ε.app A) = 𝟙 _) :
    QuasiIso ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map (augmentation X ε)) := by
  rw [quasiIso_iff_augmented]
  intro j
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, i + 1 = j := ⟨j - 1, by simp⟩
  rw [HomologicalComplex.exactAt_iff_exact_up_to_refinements _ i _ (i + 1 + 1)
    (by simp) (by simp)]
  intro A z hz
  have hd (t : ℤ) : (augmented X ε).d t (t + 1) = d X ε t :=
    CochainComplex.of_d _ (d X ε) _
  rw [Functor.mapHomologicalComplex_obj_d, hd] at hz
  refine ⟨A, 𝟙 _, inferInstance, z ≫ prepend X V s i, ?_⟩
  rw [Category.id_comp, Functor.mapHomologicalComplex_obj_d, hd]
  have h := congrArg (fun a => z ≫ a) (prepend_contract X ε V s hs i)
  rw [comp_add, ← Category.assoc, ← Category.assoc z (V.map (d X ε (i + 1))),
    hz, zero_comp, add_zero] at h
  erw [Category.comp_id] at h
  exact h.symm

end First

end CategoryTheory.BarTotal
