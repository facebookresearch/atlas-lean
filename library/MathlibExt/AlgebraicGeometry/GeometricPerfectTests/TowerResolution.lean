/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.FilteredCycles
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.PrimitiveCriterion
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.TowerCofibrancy

/-!
# Augmented cellular towers of right DG modules

Suppose a stage cycle maps to the differential of a specified element of the target. If every
such cycle bounds at the next stage by a primitive mapping to that element, the colimit
augmentation is a trivial fibration. A cofibrant first stage and successor maps with the left
lifting property against trivial fibrations then give a projective replacement.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleColimits

universe u
variable {k : Type u} [CommRing k] {C : DGCat k}
    (D : ℕ ⥤ RightModule k C) (s : Cocone D)

/-- Every specified primitive downstairs acquires a compatible primitive at the next stage. -/
@[expose] def FillsAtSuccessor : Prop :=
  ∀ (t : ℕ) (x : Cᵒᵖ) (n : ℤ) (z : ((D.obj t).toEnrichedFunctor.obj x).X (n + 1)),
    ((D.obj t).toEnrichedFunctor.obj x).d (n + 1) (n + 1 + 1) z = 0 →
    ∀ b : (s.pt.toEnrichedFunctor.obj x).X n,
      (moduleComponent (s.ι.app t) x).f (n + 1) z = (s.pt.toEnrichedFunctor.obj x).d n (n + 1) b →
      ∃ a : ((D.obj (t + 1)).toEnrichedFunctor.obj x).X n,
        ((D.obj (t + 1)).toEnrichedFunctor.obj x).d n (n + 1) a =
          (moduleComponent (D.map (homOfLE (Nat.le_succ t))) x).f (n + 1) z ∧
        (moduleComponent (s.ι.app (t + 1)) x).f n a = b

private theorem descend_leg_apply (x : Cᵒᵖ) (n : ℤ) (t : ℕ)
    (a : ((D.obj t).toEnrichedFunctor.obj x).X n) :
    (moduleComponent (descend D s) x).f n (leg D t x n a) =
      (moduleComponent (s.ι.app t) x).f n a := by
  rw [descend_f]
  exact CategoryTheory.congr_fun (leg_desc D s t x n) a

/-- The augmentation from the actual colimit is a surjective quasi-isomorphism on each fiber. -/
theorem tower_trivial (h : FillsAtSuccessor D s) : IsModuleTrivialFibration (descend D s) := by
  let smallForget : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} k)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  intro x
  apply And.symm
  apply CochainComplex.surjective_quasiIso_of_primitive_lift
  intro n z hz b hb
  obtain ⟨t, a, ha, he⟩ := cycle_at_stage D x (n + 1) (n + 1 + 1) z hz
  have hbase := (descend_leg_apply D s x (n + 1) t a).symm.trans
    ((congrArg ((moduleComponent (descend D s) x).f (n + 1)) he).trans hb)
  obtain ⟨v, hv, hvb⟩ := h t x n a ha b hbase
  refine ⟨leg D (t + 1) x n v, ?_, (descend_leg_apply D s x n (t + 1) v).trans hvb⟩
  exact (CategoryTheory.congr_fun (leg_d D (t + 1) x n (n + 1)) v).trans
    ((congrArg (leg D (t + 1) x (n + 1)) hv).trans
      ((CategoryTheory.congr_fun (colimit.w (fiber D x (n + 1))
        (homOfLE (Nat.le_succ t))) a).trans he))

/-- The colimit of an augmented tower of relative projective cells gives a module replacement
if every primitive specified under a cycle is attached at the next stage. -/
def replacementOfTower (init : IsCofibrantModule (D.obj 0))
    (step : ∀ (t : ℕ) {X Y : RightModule k C} (p : X ⟶ Y), IsModuleTrivialFibration p →
      HasLiftingProperty (D.map (homOfLE (Nat.le_succ t))) p) (fill : FillsAtSuccessor D s) :
    ModuleReplacement s.pt where
  module := module D
  augmentation := descend D s
  cofibrant := isCofibrantModule_of_sequential_colimit (isColimit D) init step
  trivialFibration := tower_trivial D s fill

end MathlibExt.CategoryTheory.DGModuleColimits
