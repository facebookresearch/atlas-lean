/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.CompletedMeasure

/-!
# A completed submeasure algebra in every universe

In every universe there is a nontrivial complete Boolean algebra with a continuous submeasure
strictly positive on nonbottom elements. A bounded lattice homomorphism from the clopens into
this algebra pulls its submeasure back to the concrete pathological mass.

## References

* [M. Talagrand, *Maharam's problem* (§7, proof of Theorem 1.2)][talagrand2006maharam]
-/

@[expose] public section

namespace MathlibExt.MeasureTheory.BooleanSubmeasure

/-- Transport a continuous submeasure, including its continuity on decreasing sequences,
through an order isomorphism. -/
def ContinuousSubmeasure.comapIso {B C : Type*} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] (ν : ContinuousSubmeasure C) (e : B ≃o C) :
        ContinuousSubmeasure B where
  val := ⟨fun a ↦ ν.val (e a), ν.val.monotone.comp e.monotone⟩
  map_bot := by simpa using ν.map_bot
  sup_le a b := by change ν.val (e (a ⊔ b)) ≤ _; rw [map_sup]; exact ν.sup_le _ _
  continuous_bot a ha hb := by
    apply ν.continuous_bot (fun i ↦ e (a i)) (fun _ _ h ↦ e.monotone (ha h))
    rw [← e.map_iInf, hb]
    simp

end MathlibExt.MeasureTheory.BooleanSubmeasure

namespace MathlibExt.MeasureTheory.Talagrand

universe u

/-- The example, with the clopen homomorphism and submeasure, lifted so that it witnesses each
universe of the universal sufficiency claim. -/
theorem exists_completed_example : ∃ (B : Type u) (_instB : CompleteBooleanAlgebra B)
    (ν : BooleanSubmeasure.ContinuousSubmeasure B) (e : BoundedLatticeHom Event B),
    Nontrivial B ∧ (∀ b, b ≠ ⊥ → 0 < ν.val b) ∧ ∀ a, ν.val (e a) = mass a := by
  let B := ULift.{u} Completed
  let eqv : B ≃ Completed := Equiv.ulift
  let instB : CompleteBooleanAlgebra B := eqv.completeBooleanAlgebra
  let e : B ≃o Completed := ⟨eqv, Iff.rfl⟩
  let ν := completedSubmeasure.comapIso e
  let j : BoundedLatticeHom Event B := (e.symm : BoundedLatticeHom Completed B).comp intoCompletion
  refine ⟨B, instB, ν, j, inferInstanceAs (Nontrivial (ULift Completed)), ?_, ?_⟩
  · intro b hb
    change 0 < ‖e b‖
    apply norm_pos_iff.mpr
    intro he
    exact hb (e.injective (he.trans (map_bot e).symm))
  · intro a
    change ‖e (e.symm (intoCompletion a))‖ = mass a
    rw [e.apply_symm_apply, norm_intoCompletion]

end MathlibExt.MeasureTheory.Talagrand
