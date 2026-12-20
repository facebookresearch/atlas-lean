/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarDivisibilityReindex
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarPrimaryPowerRefinement

/-!
# Primary-power coefficient diagrams from original exponents

Monotonicity of the original nonnegative exponents supplies every scalar
divisibility used in the actual torsion diagram. Reversing that monotonicity
supplies the actual quotient diagram. Coefficient transformations and stage
refinement use the previously constructed native maps, and reindexing retains
the original exponents and coefficient maps. No boundedness or convergence
hypothesis is introduced.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v w w' z z'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type w} [Category.{w'} J] {K : Type z} [Category.{z'} K]

/-- Original increasing exponents give the actual primary torsion coefficient diagram. -/
def scalarPrimaryTorsionDiagram (F : J ⥤ C) (p : ℤ) (r : J → ℕ)
    (h : ∀ {i j : J}, (i ⟶ j) → r i ≤ r j) : J ⥤ C :=
  scalarTorsionDiagram F (fun i => p ^ r i) (fun u => scalarPower_dvd_of_le p (h u))

/-- Original decreasing exponents give the actual primary quotient coefficient diagram. -/
def scalarPrimaryCoinvariantDiagram (F : J ⥤ C) (p : ℤ) (r : J → ℕ)
    (h : ∀ {i j : J}, (i ⟶ j) → r j ≤ r i) : J ⥤ C :=
  scalarCoinvariantDiagram F (fun i => p ^ r i) (fun u => scalarPower_dvd_of_le p (h u))

/-- An original coefficient transformation acts on each primary torsion support. -/
def scalarPrimaryTorsionDiagramMap {F G : J ⥤ C} (p : ℤ) (r : J → ℕ)
    (h : ∀ {i j : J}, (i ⟶ j) → r i ≤ r j) (η : F ⟶ G) :
    scalarPrimaryTorsionDiagram F p r h ⟶ scalarPrimaryTorsionDiagram G p r h :=
  scalarTorsionDiagramMap (fun i => p ^ r i) (fun u => scalarPower_dvd_of_le p (h u)) η

/-- An original coefficient transformation acts on each primary quotient support. -/
def scalarPrimaryCoinvariantDiagramMap {F G : J ⥤ C} (p : ℤ) (r : J → ℕ)
    (h : ∀ {i j : J}, (i ⟶ j) → r j ≤ r i) (η : F ⟶ G) :
    scalarPrimaryCoinvariantDiagram F p r h ⟶ scalarPrimaryCoinvariantDiagram G p r h :=
  scalarCoinvariantDiagramMap (fun i => p ^ r i) (fun u => scalarPower_dvd_of_le p (h u)) η

/-- Objectwise original exponent refinement gives the actual natural torsion inclusion. -/
def scalarPrimaryTorsionDiagramRefinement (F : J ⥤ C) (p : ℤ) (r s : J → ℕ)
    (hr : ∀ {i j : J}, (i ⟶ j) → r i ≤ r j)
    (hs : ∀ {i j : J}, (i ⟶ j) → s i ≤ s j) (h : ∀ i, r i ≤ s i) :
    scalarPrimaryTorsionDiagram F p r hr ⟶ scalarPrimaryTorsionDiagram F p s hs :=
  scalarTorsionDiagramInclusion F (fun i => p ^ r i) (fun i => p ^ s i)
    (fun u => scalarPower_dvd_of_le p (hr u)) (fun u => scalarPower_dvd_of_le p (hs u))
    (fun i => scalarPower_dvd_of_le p (h i))

/-- Objectwise original exponent refinement gives the opposite natural quotient reduction. -/
def scalarPrimaryCoinvariantDiagramRefinement (F : J ⥤ C) (p : ℤ) (r s : J → ℕ)
    (hr : ∀ {i j : J}, (i ⟶ j) → r j ≤ r i)
    (hs : ∀ {i j : J}, (i ⟶ j) → s j ≤ s i) (h : ∀ i, r i ≤ s i) :
    scalarPrimaryCoinvariantDiagram F p s hs ⟶ scalarPrimaryCoinvariantDiagram F p r hr :=
  scalarCoinvariantDiagramReduction F (fun i => p ^ r i) (fun i => p ^ s i)
    (fun u => scalarPower_dvd_of_le p (hr u)) (fun u => scalarPower_dvd_of_le p (hs u))
    (fun i => scalarPower_dvd_of_le p (h i))

/-- Reindexing primary torsion retains the original exponents and coefficient maps. -/
theorem scalarPrimaryTorsionDiagram_reindex (T : K ⥤ J) (F : J ⥤ C) (p : ℤ) (r : J → ℕ)
    (h : ∀ {i j : J}, (i ⟶ j) → r i ≤ r j) :
    scalarPrimaryTorsionDiagram (T ⋙ F) p (fun i => r (T.obj i)) (fun u => h (T.map u)) =
      T ⋙ scalarPrimaryTorsionDiagram F p r h := rfl

/-- Reindexing primary quotients retains the original exponents and coefficient maps. -/
theorem scalarPrimaryCoinvariantDiagram_reindex (T : K ⥤ J) (F : J ⥤ C) (p : ℤ) (r : J → ℕ)
    (h : ∀ {i j : J}, (i ⟶ j) → r j ≤ r i) :
    scalarPrimaryCoinvariantDiagram (T ⋙ F) p (fun i => r (T.obj i)) (fun u => h (T.map u)) =
      T ⋙ scalarPrimaryCoinvariantDiagram F p r h := rfl

/-- Original coefficient composition keeps its order on all primary torsion supports. -/
@[simp] theorem scalarPrimaryTorsionDiagramMap_comp {F G H : J ⥤ C}
    (p : ℤ) (r : J → ℕ) (h : ∀ {i j : J}, (i ⟶ j) → r i ≤ r j)
    (η : F ⟶ G) (θ : G ⟶ H) :
    scalarPrimaryTorsionDiagramMap p r h (η ≫ θ) =
      scalarPrimaryTorsionDiagramMap p r h η ≫ scalarPrimaryTorsionDiagramMap p r h θ :=
  scalarTorsionDiagramMap_comp _ _ η θ

/-- Original coefficient composition keeps its order on all primary quotient supports. -/
@[simp] theorem scalarPrimaryCoinvariantDiagramMap_comp {F G H : J ⥤ C}
    (p : ℤ) (r : J → ℕ) (h : ∀ {i j : J}, (i ⟶ j) → r j ≤ r i)
    (η : F ⟶ G) (θ : G ⟶ H) :
    scalarPrimaryCoinvariantDiagramMap p r h (η ≫ θ) =
      scalarPrimaryCoinvariantDiagramMap p r h η ≫ scalarPrimaryCoinvariantDiagramMap p r h θ :=
  scalarCoinvariantDiagramMap_comp _ _ η θ

end CategoryTheory.ShortComplex
