/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.Quasicategory.SpecialOuterHorn

/-!
# Tests for the lifting of outer horns whose first edge is an equivalence

In dimension two, `SSet.exists_outerHorn_lift` says that an edge of a quasicategory with the same
source as an equivalence factors through this equivalence.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits Opposite
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open scoped Simplicial

universe u

namespace MathlibExtTest.AlgebraicTopology.Quasicategory.SpecialOuterHornTest

/- An edge with the same source as an equivalence factors through it. -/
example (U : SSet.{u}) [SSet.Quasicategory U] (e f : U _⦋1⦌) (he : IsEquivalenceEdge U e)
    (hef : U.δ 1 e = U.δ 1 f) : ∃ z : U _⦋2⦌, U.δ 2 z = e ∧ U.δ 1 z = f := by
  have : SSet.InnerFibration (terminal.from U) := (SSet.quasicategory_iff_innerFibration U).mp ‹_›
  have : SSet.Quasicategory (⊤_ SSet.{u}) := by
    rw [SSet.quasicategory_iff_innerFibration, Subsingleton.elim (terminal.from _) (𝟙 _),
      SSet.innerFibration_iff]
    exact SSet.innerFibrations.id_mem _
  obtain ⟨z, hz, -⟩ := SSet.exists_outerHorn_lift 0 (terminal.from U)
    (fun j _ => if j = 1 then f else e) ((terminal.from U).app _ (U.σ 0 e)) (by
      intro j k hj hk hjk
      obtain ⟨rfl, rfl⟩ :=
        (by decide : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → j < k → j = 1 ∧ k = 2) j k hj hk hjk
      exact hef.symm)
    (fun _ _ => SSet.yonedaEquiv.symm.injective (Subsingleton.elim _ _)) (by
      rw [SSet.firstEdge_zero, op_id, Functor.map_id_apply]
      exact he)
  exact ⟨z, hz 2 (by decide), hz 1 (by decide)⟩

end MathlibExtTest.AlgebraicTopology.Quasicategory.SpecialOuterHornTest
