/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathConstrainedNetworkFlowDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathConstrainedNetworkFlowInstance) :
    pathConstrainedNetworkFlowDec (bitEncode i) = true ↔
      WellFormed i ∧ PathConstrainedNetworkFlowFeasible i := by
  simp [pathConstrainedNetworkFlowDec, bitDecode_bitEncode]

/-- The arc `0 → 1` of capacity `1`, source `0`, sink `1`, the one path `0, 1`, and the required
flow `R`. -/
private abbrev edge (R : ℕ) : PathConstrainedNetworkFlowInstance := (2, [(0, 1, 1)], 0, 1, [[0,
    1]], R)

/-- The arcs of the instance, without capacities. -/
example : arcs (edge 1) = [(0, 1)] := rfl

/-- The capacity of a listed arc is its recorded capacity; any other pair has capacity `0`. -/
example : capacity (edge 1) 0 1 = 1 ∧ capacity (edge 1) 1 0 = 0 := by decide

/-- `pathFlow` adds the amounts of the paths through an arc: two paths `0, 1, 2` and `0, 1` with
amounts `3` and `4` put `7` on the arc `0 → 1` and `3` on `1 → 2`. -/
example :
    pathFlow ((3, [(0, 1, 9), (1, 2, 9)], 0, 2, [[0, 1, 2], [0, 1]],
        1) : PathConstrainedNetworkFlowInstance)
      (fun j => if j = 0 then 3 else 4) 0 1 = 7 ∧
    pathFlow ((3, [(0, 1, 9), (1, 2, 9)], 0, 2, [[0, 1, 2], [0, 1]],
        1) : PathConstrainedNetworkFlowInstance)
      (fun j => if j = 0 then 3 else 4) 1 2 = 3 := by
  constructor <;> simp [pathFlow, Finset.sum_filter, Finset.sum_range_succ]

/-- On the one-arc network, the path amount `g 0` flows on `0 → 1` and nothing elsewhere. -/
private theorem pathFlow_edge {α : Type*} [AddCommMonoid α] (R : ℕ) (g : ℕ → α) (u v : ℕ) :
    pathFlow (edge R) g u v = if u = 0 ∧ v = 1 then g 0 else 0 := by
  simp [pathFlow, Finset.sum_filter]

/-- The net flow into the sink of the one-arc network is the amount on its path. -/
private theorem net_edge (R : ℕ) (g : ℕ → ℕ) :
    (∑ u : Fin 2,
        ((pathFlow (edge R) g u 1 : ℕ) : ℝ)) - ∑ w : Fin 2, ((pathFlow (edge R) g 1 w : ℕ) : ℝ) =
      (g 0 : ℝ) := by
  simp [pathFlow_edge]

/-- Sending one unit along the path is a feasible flow of value `1`. -/
private theorem edge_feasible (R : ℕ) (hR : R ≤ 1) :
    PathConstrainedNetworkFlowFeasible (edge R) := by
  refine ⟨show 0 < 2 by decide, show 1 < 2 by decide, fun _ => 1,
    ⟨fun _ _ => Nat.cast_nonneg _, fun u v => ?_, fun v hs ht => ?_⟩, ?_⟩
  · show ((pathFlow (edge R) (fun _ => 1) u v : ℕ) : ℝ) ≤ (capacity (edge R) u v : ℝ)
    rw [pathFlow_edge]
    fin_cases u <;> fin_cases v <;> simp [capacity]
  · exfalso
    fin_cases v
    · exact hs rfl
    · exact ht rfl
  · rw [net_edge]
    exact_mod_cast hR

/-- One unit along the path meets `R = 1`: accepted. -/
example : pathConstrainedNetworkFlowDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨by decide, by decide, by decide, by decide, by decide,
      by simp only [List.mem_singleton, forall_eq]; exact ⟨by decide, 0, 1, by
        simp [DirectedTwoDisjointConnectingPaths.IsDirectedPath, arcs]⟩, by decide⟩
  simp [pathConstrainedNetworkFlowDec, bitDecode_bitEncode, hw, edge_feasible 1 le_rfl]

/-- The arc has capacity `1`, so the path carries at most one unit: the well-formed requirement
`R = 2` is rejected. -/
example : WellFormed (edge 2) ∧ pathConstrainedNetworkFlowDec (bitEncode (edge 2)) = false := by
  have h : ¬ PathConstrainedNetworkFlowFeasible (edge 2) := by
    rintro ⟨-, -, g, ⟨-, hcap, -⟩, hval⟩
    have h01 := hcap 0 1
    simp only [pathFlow_edge] at h01
    rw [net_edge] at hval
    simp [capacity] at h01
    have : (2 : ℝ) ≤ 1 := hval.trans (by exact_mod_cast h01)
    norm_num at this
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide,
      by simp only [List.mem_singleton, forall_eq]; exact ⟨by decide, 0, 1, by
        simp [DirectedTwoDisjointConnectingPaths.IsDirectedPath, arcs]⟩, by decide⟩,
    by simp [pathConstrainedNetworkFlowDec, bitDecode_bitEncode, h]⟩

/-- Flow travels only along the listed paths: with no path, nothing reaches the sink, although
the arc alone could carry one unit. -/
example :
    ¬ PathConstrainedNetworkFlowFeasible ((2, [(0, 1, 1)], 0, 1, [],
        1) : PathConstrainedNetworkFlowInstance) := by
  rintro ⟨-, -, g, -, hval⟩
  simp [pathFlow] at hval
  exact absurd hval (by norm_num)

/-- Paths must follow the arcs: the path `1, 0` runs against the arc `0 → 1`, so it is
malformed. -/
example :
    ¬ WellFormed ((2, [(0, 1, 1)], 0, 1, [[1, 0]], 1) : PathConstrainedNetworkFlowInstance) := by
  rintro ⟨-, -, -, -, -, hp, -⟩
  obtain ⟨-, a, b, -, -, -, hc⟩ := hp [1, 0] (by simp)
  simp [arcs] at hc

/-- The required flow must be positive: `R = 0` is met by the zero flow, but it is malformed. -/
example : PathConstrainedNetworkFlowFeasible (edge 0) ∧ ¬ WellFormed (edge 0) :=
  ⟨edge_feasible 0 (by decide), fun h => absurd h.2.2.2.2.2.2 (by decide)⟩

/-- Capacities must be positive. -/
example :
    ¬ WellFormed ((2, [(0, 1, 0)], 0, 1, [[0, 1]], 1) : PathConstrainedNetworkFlowInstance) := by
  rintro ⟨-, hc, -⟩
  exact absurd (hc _ (List.mem_singleton_self _)) (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathConstrainedNetworkFlowDec [true] = false := by
  have h : bitDecode (α := PathConstrainedNetworkFlowInstance) [true] = none := rfl
  simp [pathConstrainedNetworkFlowDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow
