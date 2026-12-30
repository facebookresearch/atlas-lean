/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ModuleShift
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! # Shifted trivial fibrations of right DG modules -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleShifts

universe u

variable {k : Type u} [CommRing k] {C : DGCat k} {M N : RightModule k C}

private theorem shiftClosed (s : ℤ) (q : M ⟶ N) (x : Cᵒᵖ) :
    (shiftDG s).dgMap 0 (q.dgApp x) ∈ dgCycles k
      ((shiftModel M s).module.toEnrichedFunctor.obj x)
      ((shiftModel N s).module.toEnrichedFunctor.obj x) :=
  (mem_dgCycles k).2 ((shiftDG s).dgDifferential_dgMap_eq_zero ((mem_dgCycles k).1
    (q.dgApp_mem_dgCycles x)))

private theorem shiftNatural (s : ℤ) (q : M ⟶ N) {x y : Cᵒᵖ} (p : ℤ) (a : DGHom k p x y) :
    dgComp k ((shiftModel M s).module.toEnrichedFunctor.dgMap p a)
        ((shiftDG s).dgMap 0 (q.dgApp y)) (add_zero p) =
      dgComp k ((shiftDG s).dgMap 0 (q.dgApp x))
        ((shiftModel N s).module.toEnrichedFunctor.dgMap p a) (zero_add p) := by
  let T := shiftDG (k := k) s
  have e := congrArg (T.dgMap p (X := M.toEnrichedFunctor.obj x) (Y := N.toEnrichedFunctor.obj y))
    (q.dgComp_dgMap_dgApp a)
  rw [T.dgMap_dgComp, T.dgMap_dgComp, ← EnrichedFunctor.comp_dgMap M.toEnrichedFunctor T a,
    ← EnrichedFunctor.comp_dgMap N.toEnrichedFunctor T a] at e
  exact e

/-- Shift a closed map of modules by applying the DG shift to its closed components. -/
def shiftMap (s : ℤ) (q : M ⟶ N) : (shiftModel M s).module ⟶ (shiftModel N s).module :=
  DGNatTrans.ofDGApp (fun x ↦ (shiftDG s).dgMap 0 (q.dgApp x)) (shiftClosed s q) (shiftNatural s q)

/-- Evaluation of the shifted closed map is the ordinary shift of the evaluated chain map. -/
theorem shiftMap_component (s : ℤ) (q : M ⟶ N) (x : Cᵒᵖ) :
    moduleComponent (shiftMap s q) x = (moduleComponent q x)⟦s⟧' := by
  ext1 i
  have e : (shiftMap s q).dgApp x = (shiftDG s).dgMap 0 (q.dgApp x) := by
    exact DGNatTrans.dgApp_ofDGApp _ (shiftClosed s q) (shiftNatural s q) x
  let get (f : Cochain ((M.toEnrichedFunctor.obj x)⟦s⟧) ((N.toEnrichedFunctor.obj x)⟦s⟧) 0) :=
    f.v i i (add_zero i)
  refine (congrArg get (e.trans (shiftDG_dgMap s 0 (q.dgApp x)))).trans ?_
  dsimp only [get]
  rw [mul_zero, Int.negOnePow_zero, one_smul, Cochain.shift_v']
  rfl

/-- The shifted map still evaluates to a surjective quasi-isomorphism in every degree. -/
theorem shiftMap_trivial (s : ℤ) (q : M ⟶ N) (hq : IsModuleTrivialFibration q) :
    IsModuleTrivialFibration (shiftMap s q) := by
  intro x
  change QuasiIso (moduleComponent (shiftMap s q) x) ∧ _
  rw [shiftMap_component]
  exact ⟨(CochainComplex.quasiIso_shift_iff _ _).2 (hq x).1, fun i ↦ (hq x).2 (i + s)⟩

end MathlibExt.CategoryTheory.DGModuleShifts
