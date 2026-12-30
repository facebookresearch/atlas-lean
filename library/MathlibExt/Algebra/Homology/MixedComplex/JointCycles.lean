/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesConstruction
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Joint cycles of a mixed complex

In an abelian category, the kernel of the pair of operators b and B is the
object of cycles closed under both operators. A mixed-complex map induces a
map of these kernels. The inclusion factors through the cycles of b, where
the induced B operator annihilates it.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Pair the chain differential with the degree-one mixed operator. -/
def jointCyclesArrow (M : MixedComplex C) (n : ℕ) :
    M.underlying.X n ⟶
      M.underlying.X ((ComplexShape.down ℕ).next n) ⨯ M.underlying.X (n + 1) :=
  prod.lift (M.underlying.d n ((ComplexShape.down ℕ).next n)) (M.B n)

/-- The kernel of b and B together. -/
abbrev jointCycles (M : MixedComplex C) (n : ℕ) : C :=
  kernel (jointCyclesArrow M n)

/-- The joint-cycle inclusion is annihilated by the chain differential. -/
@[reassoc (attr := simp)]
lemma jointCycles_ι_d (M : MixedComplex C) (n : ℕ) :
    kernel.ι (jointCyclesArrow M n) ≫
      M.underlying.d n ((ComplexShape.down ℕ).next n) = 0 := by
  let X := M.underlying.X ((ComplexShape.down ℕ).next n)
  let Y := M.underlying.X (n + 1)
  let π : X ⨯ Y ⟶ X := prod.fst
  have h := congrArg (fun f : jointCycles M n ⟶ X ⨯ Y => f ≫ π)
    (kernel.condition (jointCyclesArrow M n))
  have hπ : jointCyclesArrow M n ≫ π = M.underlying.d n ((ComplexShape.down ℕ).next n) := by
    change prod.lift (M.underlying.d n ((ComplexShape.down ℕ).next n)) (M.B n) ≫
      (prod.fst : X ⨯ Y ⟶ X) = M.underlying.d n ((ComplexShape.down ℕ).next n)
    exact Limits.prod.lift_fst (M.underlying.d n ((ComplexShape.down ℕ).next n)) (M.B n)
  calc
    _ = kernel.ι (jointCyclesArrow M n) ≫ (jointCyclesArrow M n ≫ π) :=
      congrArg (fun f : M.underlying.X n ⟶ X => kernel.ι (jointCyclesArrow M n) ≫ f) hπ.symm
    _ = (kernel.ι (jointCyclesArrow M n) ≫ jointCyclesArrow M n) ≫ π :=
      (Category.assoc (kernel.ι (jointCyclesArrow M n)) (jointCyclesArrow M n) π).symm
    _ = (0 : jointCycles M n ⟶ X ⨯ Y) ≫ π := h
    _ = 0 := CategoryTheory.Limits.zero_comp

/-- The joint-cycle inclusion is annihilated by the mixed operator. -/
@[reassoc (attr := simp)]
lemma jointCycles_ι_B (M : MixedComplex C) (n : ℕ) :
    kernel.ι (jointCyclesArrow M n) ≫ M.B n = 0 := by
  let X := M.underlying.X ((ComplexShape.down ℕ).next n)
  let Y := M.underlying.X (n + 1)
  let π : X ⨯ Y ⟶ Y := prod.snd
  have h := congrArg (fun f : jointCycles M n ⟶ X ⨯ Y => f ≫ π)
    (kernel.condition (jointCyclesArrow M n))
  have hπ : jointCyclesArrow M n ≫ π = M.B n := by
    change prod.lift (M.underlying.d n ((ComplexShape.down ℕ).next n)) (M.B n) ≫
      (prod.snd : X ⨯ Y ⟶ Y) = M.B n
    exact Limits.prod.lift_snd (M.underlying.d n ((ComplexShape.down ℕ).next n)) (M.B n)
  calc
    _ = kernel.ι (jointCyclesArrow M n) ≫ (jointCyclesArrow M n ≫ π) :=
      congrArg (fun f : M.underlying.X n ⟶ Y => kernel.ι (jointCyclesArrow M n) ≫ f) hπ.symm
    _ = (kernel.ι (jointCyclesArrow M n) ≫ jointCyclesArrow M n) ≫ π :=
      (Category.assoc (kernel.ι (jointCyclesArrow M n)) (jointCyclesArrow M n) π).symm
    _ = (0 : jointCycles M n ⟶ X ⨯ Y) ≫ π := h
    _ = 0 := CategoryTheory.Limits.zero_comp

/-- A mixed-complex map gives the square between the paired operators. -/
lemma jointCyclesArrow_square {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    jointCyclesArrow M n ≫
        prod.map (f.underlying.f ((ComplexShape.down ℕ).next n))
          (f.underlying.f (n + 1)) =
      f.underlying.f n ≫ jointCyclesArrow N n := by
  symm
  apply prod.hom_ext
  · simpa only [jointCyclesArrow, Category.assoc, prod.lift_fst,
      prod.map_fst, prod.lift_fst_assoc] using
      f.underlying.comm n ((ComplexShape.down ℕ).next n)
  · simpa only [jointCyclesArrow, Category.assoc, prod.lift_snd,
      prod.map_snd, prod.lift_snd_assoc] using f.comm_B n

/-- The map of joint cycles induced by a mixed-complex morphism. -/
def jointCyclesMap {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    jointCycles M n ⟶ jointCycles N n :=
  kernel.map (jointCyclesArrow M n) (jointCyclesArrow N n)
    (f.underlying.f n)
    (prod.map (f.underlying.f ((ComplexShape.down ℕ).next n))
      (f.underlying.f (n + 1))) (jointCyclesArrow_square f n)

/-- The joint-cycle map has the prescribed underlying component. -/
@[reassoc (attr := simp)]
lemma jointCyclesMap_ι {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    jointCyclesMap f n ≫ kernel.ι (jointCyclesArrow N n) =
      kernel.ι (jointCyclesArrow M n) ≫ f.underlying.f n := by
  simp only [jointCyclesMap, kernel.map, kernel.lift_ι]

/-- The identity mixed-complex map induces the identity of joint cycles. -/
@[simp]
lemma jointCyclesMap_id (M : MixedComplex C) (n : ℕ) :
    jointCyclesMap (𝟙 M) n = 𝟙 (jointCycles M n) := by
  apply (cancel_mono (kernel.ι (jointCyclesArrow M n))).1
  simp only [jointCyclesMap_ι, id_underlying, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

/-- Joint-cycle maps preserve composition. -/
@[simp]
lemma jointCyclesMap_comp {M N P : MixedComplex C}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    jointCyclesMap (f ≫ g) n = jointCyclesMap f n ≫ jointCyclesMap g n := by
  apply (cancel_mono (kernel.ι (jointCyclesArrow P n))).1
  simp only [Category.assoc, jointCyclesMap_ι, jointCyclesMap_ι_assoc,
    comp_underlying, HomologicalComplex.comp_f]

/-- Joint cycles of a fixed degree form a functor. -/
def jointCyclesFunctor (C : Type u) [Category.{v} C] [Abelian C] (n : ℕ) :
    MixedComplex C ⥤ C where
  obj M := jointCycles M n
  map f := jointCyclesMap f n
  map_id M := jointCyclesMap_id M n
  map_comp f g := jointCyclesMap_comp f g n

/-- The inclusion of joint cycles into the underlying degree is natural. -/
def jointCyclesInclusion (n : ℕ) :
    jointCyclesFunctor C n ⟶
      underlyingFunctor C ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) n where
  app M := kernel.ι (jointCyclesArrow M n)
  naturality M N f := jointCyclesMap_ι f n

/-- Joint cycles map to the cycles of the chain differential. -/
def jointToCycles (M : MixedComplex C) (n : ℕ) :
    jointCycles M n ⟶ M.underlying.cycles n :=
  M.underlying.liftCycles (kernel.ι (jointCyclesArrow M n))
    ((ComplexShape.down ℕ).next n) rfl (jointCycles_ι_d M n)

/-- The map to chain cycles retains the joint-cycle inclusion. -/
@[reassoc (attr := simp)]
lemma jointToCycles_iCycles (M : MixedComplex C) (n : ℕ) :
    jointToCycles M n ≫ M.underlying.iCycles n =
      kernel.ι (jointCyclesArrow M n) := by
  simp only [jointToCycles, HomologicalComplex.liftCycles_i]

/-- The map from joint cycles to chain cycles is natural. -/
lemma jointToCycles_naturality {M N : MixedComplex C}
    (f : M ⟶ N) (n : ℕ) :
    jointCyclesMap f n ≫ jointToCycles N n =
      jointToCycles M n ≫ HomologicalComplex.cyclesMap f.underlying n := by
  apply (cancel_mono (N.underlying.iCycles n)).1
  calc
    (jointCyclesMap f n ≫ jointToCycles N n) ≫ N.underlying.iCycles n =
        jointCyclesMap f n ≫ kernel.ι (jointCyclesArrow N n) := by
      rw [Category.assoc, jointToCycles_iCycles]
    _ = kernel.ι (jointCyclesArrow M n) ≫ f.underlying.f n :=
      jointCyclesMap_ι f n
    _ = (jointToCycles M n ≫ M.underlying.iCycles n) ≫ f.underlying.f n := by
      rw [jointToCycles_iCycles]
    _ = (jointToCycles M n ≫
        HomologicalComplex.cyclesMap f.underlying n) ≫ N.underlying.iCycles n := by
      simp only [Category.assoc, HomologicalComplex.cyclesMap_i]

/-- Joint cycles are killed by B acting on the chain-cycle object. -/
@[reassoc (attr := simp)]
lemma jointToCycles_cyclesB (M : MixedComplex C) (n : ℕ) :
    jointToCycles M n ≫ M.cyclesB n = 0 := by
  apply (cancel_mono (M.underlying.iCycles (n + 1))).1
  rw [Category.assoc, M.cyclesB_iCycles, ← Category.assoc,
    jointToCycles_iCycles, jointCycles_ι_B, zero_comp]

/-- The cycle factorization is a natural transformation. -/
def jointToCyclesNatTrans (n : ℕ) :
    jointCyclesFunctor C n ⟶
      underlyingFunctor C ⋙
        HomologicalComplex.cyclesFunctor C (ComplexShape.down ℕ) n where
  app M := jointToCycles M n
  naturality M N f := jointToCycles_naturality f n

end MixedComplex
