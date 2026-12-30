/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryTraceModels

/-!
# The negative-cyclic trace map of a DG functor

For a map of mixed traces and any two completed negative-cyclic models, the induced cochain
map acts on the coefficient of `u^i` in degree `n` by the trace map in degree `n - 2 i`.

Source: Brav--Dyckerhoff, arXiv:1606.00619v1, §§2--4 and6;
Keller, Deriving DG categories, §§2--3; Hovey, Model Categories, §5.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

/-- The coefficientwise trace map commutes with the product differential `d + u ε`. -/
private theorem termMap_differential {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D}
    {M : TraceMixedModel C} {N : TraceMixedModel D} (F : TraceMapModel f M N) (n : ℤ) :
    termMap (traceMixedMap F) 0 n ≫ differential (mixedTrace N) 0 n =
      differential (mixedTrace M) 0 n ≫ termMap (traceMixedMap F) 0 (n + 1) := by
  ext x
  funext i
  change N.total.complex.d (n - 2 * i) (n + 1 - 2 * i) (F.map.f (n - 2 * i) (x i)) +
      (show N.total.complex.X (n + 1 - 2 * i) from
        incoming (mixedTrace N) 0 n i (termMap (traceMixedMap F) 0 n x)) =
    F.map.f (n + 1 - 2 * i) (M.total.complex.d (n - 2 * i) (n + 1 - 2 * i) (x i) +
      (show M.total.complex.X (n + 1 - 2 * i) from incoming (mixedTrace M) 0 n i x))
  rw [map_add]
  refine congrArg₂ (· + ·) (ConcreteCategory.congr_hom (F.map.comm _ _) (x i)) ?_
  cases i with
  | zero => exact (map_zero _).symm
  | succ j =>
    exact ConcreteCategory.congr_hom
      (F.connes_comm (n - 2 * j) (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (by omega)) (x j)

/-- Complete the corresponding native map on every negative-cyclic coefficient. -/
@[nolint defsWithUnderscore]
def dg_category_negative_trace_map (k : Type u) [Field k] (C D : DGCat k)
    (f : C ⟶ D) (M : TraceMixedModel C) (N : TraceMixedModel D)
    (F : TraceMapModel f M N) (P : NegativeTraceModel M) (Q : NegativeTraceModel N) :
    NegativeTraceMapModel F P Q where
  map :=
    { f := fun n => (P.termIso n).hom ≫ termMap (traceMixedMap F) 0 n ≫ (Q.termIso n).inv
      comm' := by
        intro n m h
        obtain rfl : m = n + 1 := h.symm
        apply (cancel_mono (Q.termIso (n + 1)).hom).1
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [Q.differential_eq, Iso.inv_hom_id_assoc, termMap_differential, ← Category.assoc,
          ← P.differential_eq, Category.assoc] }
  normalized n := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
