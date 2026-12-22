/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointCycles
public import MathlibExt.Algebra.Homology.MixedComplex.Functoriality

/-!
# Coefficient comparisons for joint cycles

An additive functor sends the two vanishing equations of a joint cycle to
vanishing equations in the coefficient mixed complex. This gives a canonical
comparison of joint kernels without a kernel-preservation assumption. The
comparison respects mixed-complex maps and arbitrary natural transformations
of additive coefficient functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace MixedComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E]

/-- The coefficient comparison for the joint kernel of b and B. -/
def jointCyclesCoefficientComparison (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) (n : ℕ) :
    F.obj (jointCycles M n) ⟶ jointCycles (F.mapMixedComplex.obj M) n :=
  kernel.lift (jointCyclesArrow (F.mapMixedComplex.obj M) n)
    (F.map (kernel.ι (jointCyclesArrow M n))) (by
      apply prod.hom_ext
      · simp only [jointCyclesArrow, Category.assoc, prod.lift_fst, zero_comp]
        change F.map (kernel.ι (jointCyclesArrow M n)) ≫
          F.map (M.underlying.d n ((ComplexShape.down ℕ).next n)) = 0
        rw [← F.map_comp, jointCycles_ι_d, F.map_zero]
      · simp only [jointCyclesArrow, Category.assoc, prod.lift_snd, zero_comp]
        change F.map (kernel.ι (jointCyclesArrow M n)) ≫ F.map (M.B n) = 0
        rw [← F.map_comp, jointCycles_ι_B, F.map_zero])

/-- The coefficient comparison retains the image of the joint-cycle inclusion. -/
@[reassoc (attr := simp)]
lemma jointCyclesCoefficientComparison_ι (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) (n : ℕ) :
    jointCyclesCoefficientComparison F M n ≫
        kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj M) n) =
      F.map (kernel.ι (jointCyclesArrow M n)) := by
  simp only [jointCyclesCoefficientComparison, kernel.lift_ι]

/-- Coefficient comparison commutes with mixed-complex maps. -/
lemma jointCyclesCoefficientComparison_naturality (F : C ⥤ D) [F.Additive]
    {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    F.map (jointCyclesMap f n) ≫ jointCyclesCoefficientComparison F N n =
      jointCyclesCoefficientComparison F M n ≫
        jointCyclesMap (F.mapMixedComplex.map f) n := by
  apply (cancel_mono
    (kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj N) n))).1
  calc
    (F.map (jointCyclesMap f n) ≫ jointCyclesCoefficientComparison F N n) ≫
        kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj N) n) =
      F.map (jointCyclesMap f n) ≫
        F.map (kernel.ι (jointCyclesArrow N n)) := by
      rw [Category.assoc, jointCyclesCoefficientComparison_ι]
    _ = F.map (jointCyclesMap f n ≫ kernel.ι (jointCyclesArrow N n)) := by
      rw [F.map_comp]
    _ = F.map (kernel.ι (jointCyclesArrow M n) ≫ f.underlying.f n) := by
      rw [jointCyclesMap_ι]
    _ = F.map (kernel.ι (jointCyclesArrow M n)) ≫ F.map (f.underlying.f n) :=
      F.map_comp _ _
    _ = (jointCyclesCoefficientComparison F M n ≫
        kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj M) n)) ≫
        F.map (f.underlying.f n) := by
      rw [jointCyclesCoefficientComparison_ι]
    _ = (jointCyclesCoefficientComparison F M n ≫
        jointCyclesMap (F.mapMixedComplex.map f) n) ≫
        kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj N) n) := by
      rw [Category.assoc, jointCyclesMap_ι, ← Category.assoc]

/-- Joint-cycle coefficient comparisons form a natural transformation. -/
def jointCyclesCoefficientNatTrans (F : C ⥤ D) [F.Additive] (n : ℕ) :
    jointCyclesFunctor C n ⋙ F ⟶ F.mapMixedComplex ⋙ jointCyclesFunctor D n where
  app M := jointCyclesCoefficientComparison F M n
  naturality M N f := jointCyclesCoefficientComparison_naturality F f n

/-- A transformation of coefficient functors commutes with joint-cycle comparison. -/
lemma jointCyclesCoefficientComparison_transformation
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (M : MixedComplex C) (n : ℕ) :
    α.app (jointCycles M n) ≫ jointCyclesCoefficientComparison G M n =
      jointCyclesCoefficientComparison F M n ≫
        jointCyclesMap (α.mapMixedComplex.app M) n := by
  apply (cancel_mono
    (kernel.ι (jointCyclesArrow (G.mapMixedComplex.obj M) n))).1
  rw [Category.assoc, jointCyclesCoefficientComparison_ι,
    Category.assoc, jointCyclesMap_ι, ← Category.assoc,
    jointCyclesCoefficientComparison_ι]
  change α.app (jointCycles M n) ≫ G.map (kernel.ι (jointCyclesArrow M n)) =
    F.map (kernel.ι (jointCyclesArrow M n)) ≫ α.app (M.underlying.X n)
  exact (α.naturality (kernel.ι (jointCyclesArrow M n))).symm

/-- The two coefficient routes agree after the canonical functor-composition comparison. -/
lemma jointCyclesCoefficientComparison_comp
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H)
    (M : MixedComplex C) (n : ℕ) :
    (G.map (jointCyclesCoefficientComparison F M n) ≫
        jointCyclesCoefficientComparison G (F.mapMixedComplex.obj M) n) ≫
      jointCyclesMap ((Functor.mapMixedComplexCompIso e).hom.app M) n =
      e.hom.app (jointCycles M n) ≫ jointCyclesCoefficientComparison H M n := by
  apply (cancel_mono
    (kernel.ι (jointCyclesArrow (H.mapMixedComplex.obj M) n))).1
  calc
    ((G.map (jointCyclesCoefficientComparison F M n) ≫
        jointCyclesCoefficientComparison G (F.mapMixedComplex.obj M) n) ≫
        jointCyclesMap ((Functor.mapMixedComplexCompIso e).hom.app M) n) ≫
        kernel.ι (jointCyclesArrow (H.mapMixedComplex.obj M) n) =
      (G.map (jointCyclesCoefficientComparison F M n) ≫
        G.map (kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj M) n))) ≫
        e.hom.app (M.underlying.X n) := by
      rw [Category.assoc, jointCyclesMap_ι, ← Category.assoc,
        Category.assoc, jointCyclesCoefficientComparison_ι,
        ← Category.assoc]
    _ = G.map (F.map (kernel.ι (jointCyclesArrow M n))) ≫
        e.hom.app (M.underlying.X n) := by
      rw [← G.map_comp, jointCyclesCoefficientComparison_ι]
    _ = e.hom.app (jointCycles M n) ≫ H.map (kernel.ι (jointCyclesArrow M n)) :=
      e.hom.naturality (kernel.ι (jointCyclesArrow M n))
    _ = (e.hom.app (jointCycles M n) ≫
        jointCyclesCoefficientComparison H M n) ≫
        kernel.ι (jointCyclesArrow (H.mapMixedComplex.obj M) n) := by
      rw [Category.assoc, jointCyclesCoefficientComparison_ι]

end MixedComplex
