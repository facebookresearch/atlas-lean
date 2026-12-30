/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.UniqueGamePropagation

/-! # Boundary cases for propagation on lists of permutation constraints -/

namespace CSLibExtTest.Complexity.PCP.UniqueGamePropagation

open Cslib.Complexity.PCP.UniqueGamePropagation

-- With no labels, even a single isolated vertex changes the answer.
example : Result [] (some (Fin.elim0 : Fin 0 → Fin 0)) := fun v => Fin.elim0 v

example : Result [] (none : Option (Fin 1 → Fin 0)) := by
  exact ⟨0, fun ⟨a, _⟩ => Fin.elim0 a⟩

-- Propagation can traverse the edge backwards from the smaller endpoint.
example : Reaches [(1, 0, [1, 0])] (0, 0) ((1 : Fin 2), (1 : Fin 2)) :=
  .symm _ _ (.rel _ _ ⟨[1, 0], by decide, by decide⟩)

-- The swap loop rules out every label; the isolated vertex cannot rescue the instance.
example : Result [(1, 1, [1, 0])] (none : Option (Fin 2 → Fin 2)) := by
  obtain ⟨out, h, -⟩ := existsUnique_result [(1, 1, [1, 0])] 2 2
  cases out with
  | none => exact h
  | some f =>
    have hstep (b : Fin 2) :=
      Result.map_edge _ h (u := 1) (v := 1) (π := [1, 0]) (b := b) (by decide)
    have hcases : f 1 = 0 ∨ f 1 = 1 := by omega
    rcases hcases with h₀ | h₁
    · have := hstep 1 (by rw [h₀]; rfl)
      omega
    · have := hstep 0 (by rw [h₁]; rfl)
      omega

-- Two consistent parallel edges, with a third vertex isolated.
example : ¬Result [(1, 0, [1, 0]), (1, 0, [1, 0])] (none : Option (Fin 3 → Fin 2)) := by
  apply not_result_none_of_labelling _ (fun v => if v = 1 then 1 else 0)
  · simp
  · intro u v π he
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, Prod.mk.injEq] at he
    obtain ⟨hu, hv, rfl⟩ := he
    have : u = 1 := Fin.ext hu
    have : v = 0 := Fin.ext hv
    subst u v
    rfl

example : sparseLabels (fun v : Fin 4 => if v = 2 then (1 : Fin 2) else 0) = [(2, 1)] := by
  decide

example : inputWords [(1, 0, [1, 0])] 2 3 = [2, 3, 1, 1, 0, 1, 0, 0, 1, 2, 0, 1] := by
  decide

-- The vertex-free input has three zero words. A single literal reports success.
open Cslib.Computability.Machines.WordRAM in
example : Runs [] [.literal 0 1] 0 1 (some (Fin.elim0 : Fin 0 → Fin 0)) := by
  refine ⟨?_, 1, ⟨1, Function.update (fun _ => 0) 0 1, fun _ => 0⟩,
    ?_, by decide, by decide, fun v => Fin.elim0 v⟩
  · simp [inputWords]
  · rw [runsIn_iff]
    refine ⟨fun m => ⟨Nat.lt_log2_self.le, le_rfl⟩, ?_⟩
    simp [runExact_succ, step_literal, runExact_zero, inputWords]
    apply funext
    decide

end CSLibExtTest.Complexity.PCP.UniqueGamePropagation
