/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MaxFlowMinCut
import CSLibExt.Algorithms.Lean.Graph.PushRelabel
import Mathlib.Data.Fin.VecNotation

namespace Cslib.Algorithms.Lean.PushRelabel

open scoped BigOperators

-- The vertices 0, 1, 2 are the source, an intermediate vertex, and the sink.
private def chainCap (a : ℕ) : Fin 3 → Fin 3 → ℕ :=
  ![![0, a, 0], ![0, 0, 3], ![0, 0, 0]]

private def chainFlow (a b : ℤ) : Fin 3 → Fin 3 → ℤ :=
  ![![0, a, 0], ![0, 0, b], ![0, 0, 0]]

private def low : Fin 3 → ℕ := ![3, 0, 0]
private def high : Fin 3 → ℕ := ![3, 1, 0]

-- The middle vertex has excess 5; the source's excess of -5 is allowed.
example : IsPreflow (chainCap 5) 0 (chainFlow 5 0) := by
  rw [isPreflow_iff]
  decide

example : ¬ IsPreflow (chainCap 4) 0 (chainFlow 5 0) := by
  rw [isPreflow_iff]
  decide

example : ¬ IsPreflow (chainCap 5) 0 (chainFlow (-1) 0) := by
  rw [isPreflow_iff]
  decide

-- All bounds hold, but the sink's excess is -1. A positive excess at the source
-- is not enough to make it active (activity can be checked on any arc matrix).
private def sinkToSourceCap : Fin 3 → Fin 3 → ℕ := ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]]
private def sinkToSourceFlow : Fin 3 → Fin 3 → ℤ := ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]]

example : ¬ IsPreflow sinkToSourceCap 0 sinkToSourceFlow ∧
    ¬ IsActive 0 2 sinkToSourceFlow 0 := by
  rw [isPreflow_iff, isActive_iff]
  decide

example : IsValidLabeling (chainCap 5) 0 2 (chainFlow 5 0) low ∧
    IsActive 0 2 (chainFlow 5 0) 1 := by
  rw [isValidLabeling_iff, isActive_iff]
  decide

-- A wrong source label, a wrong sink label, or a drop of two along 1 → 2 is invalid.
example : ¬ IsValidLabeling (chainCap 5) 0 2 (chainFlow 5 0) ![2, 1, 0] ∧
    ¬ IsValidLabeling (chainCap 5) 0 2 (chainFlow 5 0) ![3, 1, 1] ∧
    ¬ IsValidLabeling (chainCap 5) 0 2 (chainFlow 5 0) ![3, 2, 0] := by
  simp only [isValidLabeling_iff]
  decide

-- Equal terminals cannot carry both required height labels.
example : ¬ IsValidLabeling (chainCap 5) 0 0 (chainFlow 5 0) low := by
  rw [isValidLabeling_iff]
  decide

-- On any three-vertex network, the existing zero flow is both an integral preflow
-- and, via the existing arc-flow projection, a feasible real flow.
open Cslib.Algorithms.Lean.Graph.MaxFlowMinCut (realCap realFlow isFeasibleFlow_realFlow) in
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow) in
example (c : Fin 3 → Fin 3 → ℕ) :
    IsPreflow c 0 (EdmondsKarp.zeroFlow 3) ∧
      IsFeasibleFlow (realCap c) 0 2 (realFlow (EdmondsKarp.zeroFlow 3)) := by
  have hz (u v : Fin 3) : EdmondsKarp.zeroFlow 3 u v = 0 := by
    have h := (EdmondsKarp.zeroFlow_feasible (fun _ _ => 0) (0 : Fin 3) 2).capacity_bounds u v
    omega
  refine ⟨isPreflow_iff.mpr ?_, isFeasibleFlow_realFlow (EdmondsKarp.zeroFlow_feasible c 0 2)⟩
  simp [hz]

-- Equal incoming and outgoing flow (three units each) at 1 gives a feasible real flow.
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow) in
example : IsFeasibleFlow (fun u v => (chainCap 3 u v : ℝ)) 0 2
    (fun u v => (chainFlow 3 3 u v : ℝ)) := by
  have hp : IsPreflow (chainCap 3) 0 (chainFlow 3 3) := by
    rw [isPreflow_iff]
    decide
  exact ((isPreflow_and_conserved_iff_isFeasibleFlow (by decide : (0 : Fin 3) ≠ 2)).mp
    ⟨hp, by decide⟩).1

-- Sending five units into 1 and none out is a preflow, not a feasible real flow.
-- Its sink excess is already nonnegative, so the converse tests conservation at 1.
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow) in
example : ¬ IsFeasibleFlow (fun u v => (chainCap 5 u v : ℝ)) 0 2
    (fun u v => (chainFlow 5 0 u v : ℝ)) := by
  intro hf
  have he : (∑ u : Fin 3, chainFlow 5 0 2 u) ≤ ∑ u : Fin 3, chainFlow 5 0 u 2 := by decide
  have hc := ((isPreflow_and_conserved_iff_isFeasibleFlow (by decide : (0 : Fin 3) ≠ 2)).mpr
    ⟨hf, he⟩).2
  exact (by decide : ¬ ((∑ u : Fin 3, chainFlow 5 0 u 1) = ∑ u : Fin 3, chainFlow 5 0 1 u))
    (hc 1 (by decide) (by decide))

-- The only residual neighbors of 1 are the source at height 3 and the sink at height 0.
-- The new height is therefore 1, not 4, and it is illegal to relabel 1 again while 1 → 2 is admissible.
example : IsLegalMove (chainCap 5) 0 2 (chainFlow 5 0) low (.relabel 1 high) := by
  rw [isLegalMove_relabel_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

example : ¬ IsLegalMove (chainCap 5) 0 2 (chainFlow 5 0) low (.relabel 1 ![3, 4, 0]) := by
  rw [isLegalMove_relabel_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

example : ¬ IsLegalMove (chainCap 5) 0 2 (chainFlow 5 0) high (.relabel 1 high) := by
  rw [isLegalMove_relabel_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- An empty residual neighborhood supplies no witness for a finite relabel height.
example (k : Fin 3 → ℕ) : ¬ IsLegalMove (fun _ _ => 0) 0 2 (chainFlow 0 0) low (.relabel 1 k) := by
  intro step
  have noEdge : ∀ v : Fin 3, ¬ (0 < (0 : ℤ) - chainFlow 0 0 1 v + chainFlow 0 0 v 1) := by decide
  simpa only [Int.natCast_zero, noEdge, false_and, exists_false, and_false]
    using isLegalMove_relabel_iff.mp step

-- With excess 5 and residual capacity 3, exactly 3 units move and the push saturates.
example : IsLegalMove (chainCap 5) 0 2 (chainFlow 5 0) high (.push 1 2 3 true (chainFlow 5 3)) := by
  rw [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

example : ¬ IsLegalMove (chainCap 5) 0 2 (chainFlow 5 0) high (.push 1 2 3 false (chainFlow 5 3)) := by
  rw [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- With excess 2 and residual capacity 3, exactly 2 units move without saturation.
example : IsLegalMove (chainCap 2) 0 2 (chainFlow 2 0) high (.push 1 2 2 false (chainFlow 2 2)) := by
  rw [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- There is still positive excess at 1 after saturating 1 → 2. The sink took 3
-- units but is not active, and the now-full forward arc cannot be used again.
example : IsActive 0 2 (chainFlow 5 3) 1 ∧ ¬ IsActive 0 2 (chainFlow 5 3) 2 ∧
    ¬ IsLegalMove (chainCap 5) 0 2 (chainFlow 5 3) high (.push 1 2 0 true (chainFlow 5 3)) := by
  simp only [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- With no forward arc to the sink, the middle vertex must first relabel to 4 and
-- can then return all 5 units to the source. Equality of excess and residual
-- capacity counts as saturation, and this push only cancels reverse flow.
private def returnCap : Fin 3 → Fin 3 → ℕ := ![![0, 5, 0], ![0, 0, 0], ![0, 0, 0]]
private def raised : Fin 3 → ℕ := ![3, 4, 0]

example : IsLegalMove returnCap 0 2 (chainFlow 5 0) low (.relabel 1 raised) := by
  rw [isLegalMove_relabel_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

example : IsLegalMove returnCap 0 2 (chainFlow 5 0) raised (.push 1 0 5 true (chainFlow 0 0)) := by
  rw [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- A positive-capacity loop at 1 contributes its own old height 0 to the minimum,
-- so the same relabel sets height 1 instead of 4. The loop itself is not admissible.
private def loopCap : Fin 3 → Fin 3 → ℕ := ![![0, 5, 0], ![0, 2, 0], ![0, 0, 0]]
private def loopFlow : Fin 3 → Fin 3 → ℤ := ![![0, 5, 0], ![0, 2, 0], ![0, 0, 0]]

example : IsLegalMove loopCap 0 2 loopFlow low (.relabel 1 high) ∧
    ¬ IsLegalMove loopCap 0 2 loopFlow low (.relabel 1 raised) := by
  simp only [isLegalMove_relabel_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- The origin reaches the right height, but a relabel may not also change the sink.
example : ¬ IsLegalMove loopCap 0 2 loopFlow low (.relabel 1 ![3, 1, 1]) := by
  rw [isLegalMove_relabel_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

example : ¬ IsLegalMove loopCap 0 2 loopFlow low (.push 1 1 2 true (chainFlow 5 0)) := by
  rw [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- Both opposed arcs carry flow. From 1 to 2 there are 3 units of forward slack
-- and 2 cancellable units, so the push sends 5 in total out of the excess of 6.
private def oppositeCap : Fin 3 → Fin 3 → ℕ := ![![0, 5, 4], ![0, 0, 4], ![0, 2, 0]]
private def oppositeFlow : Fin 3 → Fin 3 → ℤ := ![![0, 5, 4], ![0, 0, 1], ![0, 2, 0]]
private def oppositeAfter : Fin 3 → Fin 3 → ℤ := ![![0, 5, 4], ![0, 0, 4], ![0, 0, 0]]

example : IsLegalMove oppositeCap 0 2 oppositeFlow high (.push 1 2 5 true oppositeAfter) := by
  rw [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- The amount, saturation and both opposing entries are right, but the unrelated arc 0 → 1 changed.
private def oppositeAfterWithUnrelatedChange : Fin 3 → Fin 3 → ℤ :=
  ![![0, 4, 4], ![0, 0, 4], ![0, 0, 0]]

example : ¬ IsLegalMove oppositeCap 0 2 oppositeFlow high
    (.push 1 2 5 true oppositeAfterWithUnrelatedChange) := by
  rw [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- At 1, the excess is 2 - 1 = 1 and the residual capacity to 2 is 4 - 1 + 2 = 5.
-- A nonsaturating push of 1 cancels only part of the reverse flow, leaving (1, 1).
-- The pair (0, 0) has the same net flow but is not the prescribed arc-by-arc update.
private def partialCancelCap : Fin 3 → Fin 3 → ℕ := ![![0, 0, 4], ![0, 0, 4], ![0, 2, 0]]
private def partialCancelFlow (forward reverse : ℤ) : Fin 3 → Fin 3 → ℤ :=
  ![![0, 0, 4], ![0, 0, forward], ![0, reverse, 0]]

example :
    IsLegalMove partialCancelCap 0 2 (partialCancelFlow 1 2) high
      (.push 1 2 1 false (partialCancelFlow 1 1)) ∧
    ¬ IsLegalMove partialCancelCap 0 2 (partialCancelFlow 1 2) high
      (.push 1 2 1 false (partialCancelFlow 0 0)) := by
  simp only [isLegalMove_push_iff, isPreflow_iff, isValidLabeling_iff, isActive_iff]
  decide

-- Client: use the named starting-state fields and read just the amount and saturation.
example {d : ℤ} {b : Bool} {g : Fin 3 → Fin 3 → ℤ}
    (step : IsLegalMove oppositeCap 0 2 oppositeFlow high (.push 1 2 d b g)) :
    IsPreflow oppositeCap 0 oppositeFlow ∧ IsValidLabeling oppositeCap 0 2 oppositeFlow high ∧
      IsActive 0 2 oppositeFlow 1 ∧ d = 5 ∧ b = true := by
  obtain ⟨hd, hb⟩ := push_amount_and_saturation step
  have hd5 : d = 5 := hd.trans (by decide)
  exact ⟨step.preflow, step.valid, step.active, hd5, hb.mpr (hd5.trans (by decide))⟩

end Cslib.Algorithms.Lean.PushRelabel
