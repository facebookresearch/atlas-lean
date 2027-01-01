/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeHardness

/-! # Tests of the reduction from SAT to HAMILTONIAN CIRCUIT for claw-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedFeasible)
open Cslib.Complexity.Karp (encodeE ColProper)
open BitstringEncoding (delimit)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec hamiltonianCircuitClawFreeDec :=
  satDec_polyManyOneRed_hamiltonianCircuitClawFree

-- The reader frames the number of vertices and both ends of each edge.
example : read (encodeE 2 [(0, 1)]) = delimit [true, true] ++ delimit [] ++ delimit [true] := by
  decide +kernel
example : (List.range 5).map (num (read (encodeE 5 [(3, 1), (2, 4)]))) = [5, 3, 1, 2, 4] := by
  decide +kernel

-- Two edges meet when they share an end, in either order.
example : meet (delimit [true] ++ [false]) (delimit [] ++ [true]) = true := by decide +kernel
example : meet (delimit [true] ++ [false]) (delimit [] ++ [true, true]) = false := by
  decide +kernel

-- The empty graph gives two pendant edges and four parallel ones. All pairs meet except the two
-- pendant edges.
example : (lineInstance (edgesWord (read (encodeE 0 [])))).1 = 6 := by decide +kernel
example : (lineInstance (edgesWord (read (encodeE 0 [])))).2.length = 14 := by decide +kernel

private abbrev Yes (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  WellFormed (lineInstance (edgesWord (read (encodeE n es)))) ∧
    HamiltonianCycleUndirectedFeasible (lineInstance (edgesWord (read (encodeE n es))))

-- The empty graph and a triangle have a proper coloring.
example : Yes 0 [] := (lineInstance_iff (by simp)).2 ⟨fun _ => 0, by simp [ColProper]⟩

example : Yes 3 [(0, 1), (0, 2), (1, 2)] :=
  (lineInstance_iff (by decide)).2 ⟨fun v => Fin.ofNat 3 v, by unfold ColProper; decide⟩

-- The complete graph on four vertices has none.
example : ¬ Yes 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by
  intro h
  obtain ⟨f, hf⟩ := (lineInstance_iff (by decide)).1 h
  simp only [ColProper, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hf
  generalize f 0 = p, f 1 = q, f 2 = r, f 3 = s at hf
  revert p q r s
  decide

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree
