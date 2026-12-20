/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarDivisibilityDiagrams

/-!
# Reindexing and refinement of scalar coefficient diagrams

Reindexing uses the original functor and its original maps. Objectwise scalar
refinement gives natural transformations between the actual torsion diagrams
and, in the opposite direction, the quotient diagrams. These operations commute
with one another without choosing an abstract comparison isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v w w' z z'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type w} [Category.{w'} J] {K : Type z} [Category.{z'} K]

/-- Reindexing the varying torsion construction retains every original map. -/
theorem scalarTorsionDiagram_reindex (T : K ⥤ J) (F : J ⥤ C) (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j) :
    scalarTorsionDiagram (T ⋙ F) (fun i => n (T.obj i)) (fun u => h (T.map u)) =
      T ⋙ scalarTorsionDiagram F n h := rfl

/-- Reindexing the varying quotient construction retains every original map. -/
theorem scalarCoinvariantDiagram_reindex (T : K ⥤ J) (F : J ⥤ C) (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i) :
    scalarCoinvariantDiagram (T ⋙ F) (fun i => n (T.obj i)) (fun u => h (T.map u)) =
      T ⋙ scalarCoinvariantDiagram F n h := rfl

/-- Original coefficient transformations retain their torsion components under reindexing. -/
theorem scalarTorsionDiagramMap_reindex (T : K ⥤ J) {F G : J ⥤ C} (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j) (η : F ⟶ G) :
    scalarTorsionDiagramMap (fun i => n (T.obj i)) (fun u => h (T.map u))
        (whiskerLeft T η) = whiskerLeft T (scalarTorsionDiagramMap n h η) := rfl

/-- Original coefficient transformations retain their quotient components under reindexing. -/
theorem scalarCoinvariantDiagramMap_reindex (T : K ⥤ J) {F G : J ⥤ C} (n : J → ℤ)
    (h : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i) (η : F ⟶ G) :
    scalarCoinvariantDiagramMap (fun i => n (T.obj i)) (fun u => h (T.map u))
        (whiskerLeft T η) = whiskerLeft T (scalarCoinvariantDiagramMap n h η) := rfl

/-- Objectwise original divisibility gives the natural inclusion of torsion diagrams. -/
def scalarTorsionDiagramInclusion (F : J ⥤ C) (n m : J → ℤ)
    (hn : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j)
    (hm : ∀ {i j : J}, (i ⟶ j) → m i ∣ m j) (h : ∀ i, n i ∣ m i) :
    scalarTorsionDiagram F n hn ⟶ scalarTorsionDiagram F m hm where
  app i := scalarTorsionInclusion (F.obj i) (h i)
  naturality u := by
    apply (cancel_mono (kernel.ι (_ • 𝟙 (F.obj _)))).1
    simp [Category.assoc]

/-- Objectwise original divisibility gives the natural reduction of quotient diagrams. -/
def scalarCoinvariantDiagramReduction (F : J ⥤ C) (n m : J → ℤ)
    (hn : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i)
    (hm : ∀ {i j : J}, (i ⟶ j) → m j ∣ m i) (h : ∀ i, n i ∣ m i) :
    scalarCoinvariantDiagram F m hm ⟶ scalarCoinvariantDiagram F n hn where
  app i := scalarCoinvariantReduction (F.obj i) (h i)
  naturality u := by
    apply (cancel_epi (cokernel.π (_ • 𝟙 (F.obj _)))).1
    simp [Category.assoc]

/-- Successive objectwise torsion refinements retain the direct original inclusion. -/
@[reassoc] theorem scalarTorsionDiagramInclusion_trans (F : J ⥤ C) (n m k : J → ℤ)
    (hn : ∀ {i j : J}, (i ⟶ j) → n i ∣ n j)
    (hm : ∀ {i j : J}, (i ⟶ j) → m i ∣ m j)
    (hk : ∀ {i j : J}, (i ⟶ j) → k i ∣ k j)
    (h : ∀ i, n i ∣ m i) (j : ∀ i, m i ∣ k i) :
    scalarTorsionDiagramInclusion F n m hn hm h ≫
        scalarTorsionDiagramInclusion F m k hm hk j =
      scalarTorsionDiagramInclusion F n k hn hk (fun i => dvd_trans (h i) (j i)) := by
  apply NatTrans.ext
  funext i
  exact scalarTorsionInclusion_trans (F.obj i) (h i) (j i)

/-- Successive objectwise quotient refinements retain the direct original reduction. -/
@[reassoc] theorem scalarCoinvariantDiagramReduction_trans (F : J ⥤ C) (n m k : J → ℤ)
    (hn : ∀ {i j : J}, (i ⟶ j) → n j ∣ n i)
    (hm : ∀ {i j : J}, (i ⟶ j) → m j ∣ m i)
    (hk : ∀ {i j : J}, (i ⟶ j) → k j ∣ k i)
    (h : ∀ i, n i ∣ m i) (j : ∀ i, m i ∣ k i) :
    scalarCoinvariantDiagramReduction F m k hm hk j ≫
        scalarCoinvariantDiagramReduction F n m hn hm h =
      scalarCoinvariantDiagramReduction F n k hn hk (fun i => dvd_trans (h i) (j i)) := by
  apply NatTrans.ext
  funext i
  exact scalarCoinvariantReduction_trans (F.obj i) (h i) (j i)

end CategoryTheory.ShortComplex
