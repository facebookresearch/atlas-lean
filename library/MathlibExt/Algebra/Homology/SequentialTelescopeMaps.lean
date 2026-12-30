/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.AB4TelescopeShift
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Actual countable shift maps and their homology after zero component transitions. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

noncomputable def telescopeDiagram (K : ℕ → ChainComplex C ℤ) :
    Discrete ℕ ⥤ ChainComplex C ℤ := Discrete.functor K

noncomputable def telescopeShiftCocone (K : ℕ → ChainComplex C ℤ)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) [HasColimit (telescopeDiagram K)] :
    Cocone (telescopeDiagram K) :=
  Cofan.mk (colimit (telescopeDiagram K))
    (fun n => s n ≫ colimit.ι (telescopeDiagram K) ⟨n + 1⟩)

noncomputable def telescopeShift (K : ℕ → ChainComplex C ℤ)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) [HasColimit (telescopeDiagram K)] :
    colimit (telescopeDiagram K) ⟶ colimit (telescopeDiagram K) :=
  colimit.desc (telescopeDiagram K) (telescopeShiftCocone K s)

@[reassoc] lemma ι_telescopeShift (K : ℕ → ChainComplex C ℤ)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) [HasColimit (telescopeDiagram K)] (n : ℕ) :
    colimit.ι (telescopeDiagram K) ⟨n⟩ ≫ telescopeShift K s =
      s n ≫ colimit.ι (telescopeDiagram K) ⟨n + 1⟩ := by
  let c := telescopeShiftCocone K s
  change colimit.ι (telescopeDiagram K) ⟨n⟩ ≫
      colimit.desc (telescopeDiagram K) c = c.ι.app ⟨n⟩
  exact colimit.ι_desc c ⟨n⟩

variable [HasCoproducts.{v} C] [AB4 C]

lemma homology_telescopeShift (K : ℕ → ChainComplex C ℤ)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) [HasColimit (telescopeDiagram K)]
    (i : ℤ) (hs : ∀ n : ℕ, homologyMap (s n) i = 0) :
    homologyMap (telescopeShift K s) i = 0 := by
  exact homology_telescopeShift_zero (telescopeDiagram K) s (telescopeShift K s)
    (ι_telescopeShift K s) i hs

/-- The actual telescope endomorphism acts as identity on homology. -/
lemma homology_id_sub_telescopeShift (K : ℕ → ChainComplex C ℤ)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) [HasColimit (telescopeDiagram K)]
    (i : ℤ) (hs : ∀ n : ℕ, homologyMap (s n) i = 0) :
    homologyMap (𝟙 (colimit (telescopeDiagram K)) - telescopeShift K s) i = 𝟙 _ := by
  change (homologyFunctor C (ComplexShape.down ℤ) i).map
    (𝟙 (colimit (telescopeDiagram K)) - telescopeShift K s) = 𝟙 _
  rw [Functor.map_sub, CategoryTheory.Functor.map_id
    (homologyFunctor C (ComplexShape.down ℤ) i) (colimit (telescopeDiagram K))]
  let H := homologyFunctor C (ComplexShape.down ℤ) i
  have hShift : H.map (telescopeShift K s) = 0 := by
    change homologyMap (telescopeShift K s) i = 0
    exact homology_telescopeShift K s i hs
  change 𝟙 (H.obj (colimit (telescopeDiagram K))) - H.map (telescopeShift K s) =
    𝟙 (H.obj (colimit (telescopeDiagram K)))
  rw [hShift, sub_zero]

end HomologicalComplex
