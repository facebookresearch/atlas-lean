/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.TuringMachine.ClassicalFactorization

/-! # Tests for the classical factorization on a two-symbol, two-state machine -/

open Cslib.ReversibleTuringMachine

private abbrev Move := Set.Icc (-1 : ℤ) 1
private abbrev Machine := reversibleMachines (σ := Fin 2) (Q := Fin 2) (Γ := ℤ)

private def direction (s : Fin 2) : Move := if s = 0 then ⟨-1, by decide⟩ else ⟨1, by decide⟩

-- Swap the scanned symbol with the state. The *old symbol* is now the new state.
private def good (x : Fin 2 × Fin 2) : Fin 2 × Fin 2 × Move := (x.2, x.1, direction x.1)

private theorem good_reversible : ∃ e : Machine, ⇑e.val = classicalStep good :=
  (reversible_classicalStep_iff (f := good)).2 ⟨Equiv.prodComm _ _, direction, fun _ ↦ rfl⟩

-- Both the nonzero old head and the two different local inputs matter in this step.
private theorem swap_step : let c : Configuration (Fin 2) (Fin 2) ℤ := ⟨fun _ ↦ 1, 0, 3⟩
    let out := classicalStep good c
    out.head = 4 ∧ out.state = 1 ∧ out.tape 3 = 0 ∧ out.tape 4 = 1 := by decide

private theorem swap_elementary : ∃ e ∈ elementaryMachines (σ := Fin 2) (Q := Fin 2) (Γ := ℤ),
    ⇑e.val = classicalStep good := by
  obtain ⟨e, he⟩ := good_reversible
  refine ⟨e, IsClassical.mem_elementaryMachines ?_, he⟩
  rw [he]
  let z : ({0} : Finset ℤ) := ⟨0, by simp⟩
  let g : LocalRule (Fin 2) (Fin 2) ({0} : Finset ℤ) {0} := fun x ↦
    (fun _ ↦ x.2, x.1 z, (direction (x.1 z) : ℤ))
  refine ⟨g, ?_, fun x ↦ (direction (x.1 z)).property⟩
  funext c
  apply Configuration.ext
  · funext i
    by_cases hi : i = c.head <;>
      simp [classicalStep, good, g, LocalRule.step, Function.update, sub_eq_zero, hi]
  · simp [classicalStep, good, g, z, LocalRule.step, Configuration.read]
  · simp [classicalStep, good, g, z, LocalRule.step, Configuration.read]

-- Keep the symbol and state, but choose the displacement by the written symbol.
-- Thus the projected table is already a permutation; it is the shift condition that fails.
private def bad (x : Fin 2 × Fin 2) : Fin 2 × Fin 2 × Move := (x.1, x.2, direction x.1)

private theorem symbol_move_not_reversible : ¬ ∃ e : Machine, ⇑e.val = classicalStep bad := by
  intro he
  obtain ⟨π, v, hf⟩ := (reversible_classicalStep_iff (f := bad)).1 he
  have forced (a : Fin 2) : direction a = v 0 := by
    have hx := hf (a, 0)
    have hr := congrArg (fun out ↦ out.2.1) hx
    have hd := congrArg (fun out ↦ out.2.2) hx
    change (0 : Fin 2) = (π (a, 0)).2 at hr
    exact hd.trans (congrArg v hr.symm)
  exact (by decide : direction 0 ≠ direction 1) ((forced 0).trans (forced 1).symm)
