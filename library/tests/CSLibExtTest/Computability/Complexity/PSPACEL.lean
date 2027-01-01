/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PSPACEL
import CSLibExt.Computability.Complexity.PSPACEL.Internal.OneTape
import CSLibExt.Computability.Complexity.PSPACEL.Internal.UniversalSim.Machine
import CSLibExt.Computability.Complexity.PSPACEL.Internal.UniversalSim.Correctness
import CSLibExt.Computability.Machines.Turing.MultiTape.Relabel

/-!
# Tests for the L ≠ PSPACE separation

This test module checks:
1. the public signature of `l_ne_pspace`;
2. the class inequality `LogSpace ≠ PSPACE`;
3. non-degeneracy of any witness (neither the constantly false nor constantly true decision
   problem);
4. degenerate inputs to `univTM`: empty input `[]` halts with output `[false]`, and malformed
   headers `[false]` and `[true]` halt with a single-bit Boolean output;
5. `exists_one_tape_of_mem_DSPACE` on the empty language (0-work-tape base case);
6. `#print axioms l_ne_pspace` (standard Lean axioms only).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.PSPACEL.Tests

open Cslib.Complexity.Classes
open Cslib.Turing.MultiTapeTM
open Cslib.Complexity.PSPACEL.Internal.OneTape
open Cslib.Complexity.PSPACEL.Internal.UniversalSim
open MetaMathlibExt.ComplexityTheory

example : ∃ L : DecisionProblem, L ∈ PSPACE ∧ L ∉ LogSpace :=
  l_ne_pspace

-- LogSpace and PSPACE are distinct complexity classes.
example : LogSpace ≠ PSPACE := by
  intro h
  obtain ⟨L, hP, hL⟩ := l_ne_pspace
  exact hL (h.symm ▸ hP)

private theorem const_mem_LogSpace (b : Bool) : (fun _ : List Bool => b) ∈ LogSpace := by
  refine ⟨0, ?_⟩
  rw [mem_DSPACE_iff]
  let tm : Turing.MultiTapeTM 0 Bool Unit :=
    Turing.MultiTapeTM.ofTr () (fun _ _ _ => ⟨0, Fin.elim0, some b, none⟩)
  have h1 : ∀ x, (tm.runFrom (tm.initCfg x) 1).Halted := by
    intro x
    rw [Turing.MultiTapeTM.runFrom_succ]
    change (tm.step (tm.initCfg x)).state = none
    rw [Turing.MultiTapeTM.step_of_state rfl, Turing.MultiTapeTM.tr_ofTr]
    rfl
  refine ⟨0, 0, 0, Unit, inferInstance, tm, ?_, ?_, ⟨fun _ => 1, ?_⟩⟩
  · intro x
    refine ⟨1, h1 x, ?_⟩
    rw [Turing.MultiTapeTM.runFrom_succ]
    change (tm.step (tm.initCfg x)).output = _
    rw [Turing.MultiTapeTM.step_of_state rfl, Turing.MultiTapeTM.tr_ofTr]
    cases b <;> simp [Turing.MultiTapeTM.indicator, langOf, Turing.Action.apply]
  · intro x
    rw [runsInSpace_iff_forall_spaceUsed_le]
    intro t
    simp [Turing.MultiTapeTM.spaceUsed]
  · intro x
    rw [runsInTime_iff_halted]
    exact h1 x

-- Any witness of `l_ne_pspace` is non-constant (neither always false nor always true).
example : ∃ L : DecisionProblem,
    L ∈ PSPACE ∧ L ∉ LogSpace ∧ L ≠ (fun _ => false) ∧ L ≠ (fun _ => true) := by
  obtain ⟨L, hP, hL⟩ := l_ne_pspace
  exact ⟨L, hP, hL,
    fun h => hL (h ▸ const_mem_LogSpace false),
    fun h => hL (h ▸ const_mem_LogSpace true)⟩

-- Degenerate inputs: empty word `[]` halts in 1 step with `[false]`.
example : univTM.Computes [] [false] := by
  have hin : (univTM.initCfg []).inputSymbol = none :=
    Turing.inputSymbol_eq_none_of_boundary (Or.inr (by decide))
  refine ⟨1, ?_, ?_⟩
  · rw [Turing.MultiTapeTM.runFrom_succ]
    change (univTM.step (univTM.initCfg [])).state = none
    rw [Turing.MultiTapeTM.step_of_state rfl, hin, univTM, Turing.MultiTapeTM.tr_ofTr]
    rfl
  · rw [Turing.MultiTapeTM.runFrom_succ]
    change (univTM.step (univTM.initCfg [])).output = [false]
    rw [Turing.MultiTapeTM.step_of_state rfl, hin, univTM, Turing.MultiTapeTM.tr_ofTr]
    rfl

-- Degenerate malformed encodings `[false]` and `[true]` halt with Boolean output.
example : (∃ b, univTM.Computes [false] [b]) ∧ (∃ b, univTM.Computes [true] [b]) :=
  ⟨univTM_outputs_bool [false], univTM_outputs_bool [true]⟩

-- Degenerate 0-work-tape case: the empty language reduces to a 1-work-tape Fin (2^b) decider.
example : ∃ (c₁ c₂ b : ℕ) (_ : 0 < b) (tm : Turing.MultiTapeTM 1 Bool (Fin (2 ^ b))),
    tm.q₀ = ⟨0, Nat.two_pow_pos b⟩ ∧ Decides tm (∅ : Set (List Bool)) ∧
    SpaceBoundedBy tm (fun _ => c₁ * 0 + c₂) := by
  have hzero : (∅ : Set (List Bool)) ∈ DSPACE (fun _ => 0) := by
    rw [mem_DSPACE_iff]
    let tm0 : Turing.MultiTapeTM 0 Bool Unit :=
      Turing.MultiTapeTM.ofTr () (fun _ _ _ => ⟨0, Fin.elim0, some false, none⟩)
    have h1 : ∀ x, (tm0.runFrom (tm0.initCfg x) 1).Halted := by
      intro x
      rw [Turing.MultiTapeTM.runFrom_succ]
      change (tm0.step (tm0.initCfg x)).state = none
      rw [Turing.MultiTapeTM.step_of_state rfl, Turing.MultiTapeTM.tr_ofTr]
      rfl
    refine ⟨0, 0, 0, Unit, inferInstance, tm0, ?_, ?_, ⟨fun _ => 1, ?_⟩⟩
    · intro x
      refine ⟨1, h1 x, ?_⟩
      rw [Turing.MultiTapeTM.runFrom_succ]
      change (tm0.step (tm0.initCfg x)).output = _
      rw [Turing.MultiTapeTM.step_of_state rfl, Turing.MultiTapeTM.tr_ofTr]
      simp [Turing.MultiTapeTM.indicator, Turing.Action.apply]
    · intro x
      rw [runsInSpace_iff_forall_spaceUsed_le]
      intro t; simp [Turing.MultiTapeTM.spaceUsed]
    · intro x; rw [runsInTime_iff_halted]; exact h1 x
  obtain ⟨c₁, c₂, b, hb, tm, hq0, hd, hs, _⟩ := exists_one_tape_of_mem_DSPACE hzero
  exact ⟨c₁, c₂, b, hb, tm, hq0, hd, hs⟩

#print axioms l_ne_pspace

end MetaMathlibExt.Complexity.KeyTheorems.PSPACEL.Tests
