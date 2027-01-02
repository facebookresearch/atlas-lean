/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.ShortestPath.RealWeightedSSSP

/-!
# Tests for real-weighted single-source shortest paths in the real RAM

* The empty program halts at once, also from its initial state in the real RAM, and one real
  addition writes the sum and advances the counter.
* A vertex that is not reachable is at distance `∞`.
* A loop of negative length is a valid answer, and with it no list of distances is.
-/

namespace Cslib.Algorithms.Lean.RealWeightedSSSPTests

open Cslib.Algorithms.Lean.RealWeightedSSSP

-- The empty program halts at once.
example (s : RealRAM.State 8 4) : RealRAM.runExact [] 0 s = some s := by
  simp [RealRAM.runExact]

-- The empty program on no input runs in zero steps in the real RAM, with `S m = w m = m`.
example : ∃ s, RealRAM.RunsIn [] (fun m => m) (fun m => m)
    (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) 0 s :=
  ⟨_, fun _ => ⟨le_rfl, Nat.lt_two_pow_self.le⟩, rfl⟩

-- One real addition writes the sum of two real registers and advances the counter.
example (s : RealRAM.State 8 4) (hpc : s.word.pc = 0) :
    (RealRAM.step (.realAdd 0 1 2) s).map (fun t => (t.word.pc, t.realReg 0)) =
      some (1, s.realReg 1 + s.realReg 2) := by
  simp [RealRAM.step, hpc]

-- With no edges, the vertex `1` is not reachable from `0`, so it is at distance `∞`.
example : distance ([] : List (Edge 2)) 0 1 = ⊤ := by
  refine iInf_eq_top.2 fun path => iInf_eq_top.2 fun h => ?_
  rcases path with _ | ⟨edge, rest⟩
  · exact absurd h.2.2 (by decide)
  · exact absurd (h.1 edge (by simp)) (by simp)

-- The loop at `0` of length `-1`.
private noncomputable def loop : Edge 1 := ⟨0, 0, -1⟩

private theorem isNegativeCycle_loop : IsNegativeCycle [loop] [loop] :=
  ⟨by simp, ⟨0, by simp, by simp, rfl, by simp [loop]⟩, by simp, by
    simp [pathLength, loop]⟩

-- The loop is a cycle of negative length, a valid answer.
example : IsRealWeightedSSSPAnswer [loop] (by simp) 0 (.inl [loop]) :=
  isNegativeCycle_loop

-- With the loop, no list of distances is a valid answer.
example (d : Fin 1 → EReal) : ¬ IsRealWeightedSSSPAnswer [loop] (by simp) 0 (.inr d) :=
  fun h => h.1 _ isNegativeCycle_loop

end Cslib.Algorithms.Lean.RealWeightedSSSPTests
