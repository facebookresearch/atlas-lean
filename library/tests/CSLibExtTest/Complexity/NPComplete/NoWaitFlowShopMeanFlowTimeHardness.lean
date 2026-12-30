/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of the reduction from SAT to NO-WAIT FLOW-SHOP MEAN FLOW TIME -/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime

open Cslib.Complexity.Path (encodeP)

/-! ### The instance of a digraph -/

-- The arc `(0, 1)` on two vertices: both jobs have total length `6 * 2 + 3`.
example : inst (fun u v => decide (u = 0 ∧ v = 1)) 2 =
    (5, [[2, 5, 2, 3, 3], [3, 4, 1, 5, 2]], 34) := by decide

-- Its jobs can start at `0` and `4`, which meets the bound `15 + (4 + 15)`.
example : NoWaitFlowShopMeanFlowTimeFeasible (inst (fun u v => decide (u = 0 ∧ v = 1)) 2) :=
  feasible_of_chain _ (l := [0, 1]) (.refl _) (by simp)

-- Without the arc, one of the jobs starts at `5` or later.
example : ¬ NoWaitFlowShopMeanFlowTimeFeasible (inst (fun _ _ => false) 2) := fun h => by
  obtain ⟨l, hl, hr⟩ := chain_of_feasible _ h
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (by simpa using hl.length_eq)
  simp at hr

-- A single job needs no allowed pair.
example : NoWaitFlowShopMeanFlowTimeFeasible (inst (fun _ _ => false) 1) :=
  feasible_of_chain _ (l := [0]) (.refl _) (by simp)

/-! ### Reading the digraph -/

-- An arc into the start, an arc out of the end and a missing pair are not allowed.
example : numVertices (encodeP 0 2 3 [(0, 1), (1, 0), (2, 1), (1, 2)]) = 3 ∧
    (List.range 3).map (fun u => (List.range 3).map
      (allowed (encodeP 0 2 3 [(0, 1), (1, 0), (2, 1), (1, 2)]) u)) =
      [[false, true, false], [false, false, true], [false, false, false]] := by
  decide +kernel

/-! ### Hamiltonian paths and the scheduling problem -/

private theorem dec_iff {s t n : ℕ} (es : List (ℕ × ℕ)) (hs : s < n) (ht : t < n) :
    noWaitFlowShopMeanFlowTimeDec
        (BitstringEncoding.bitEncode (inst (allowed (encodeP s t n es)) n)) ↔
      ∃ l, Cslib.Complexity.Karp.IsHamPath n es s t l :=
  (dec_inst _ (Nat.zero_lt_of_lt hs)).trans
    (exists_isHamPath_iff (allowed_encodeP s t n es) hs ht).symm

-- The path `0, 2, 1` visits every vertex.
example : noWaitFlowShopMeanFlowTimeDec
    (BitstringEncoding.bitEncode (inst (allowed (encodeP 0 1 3 [(0, 2), (2, 1)])) 3)) :=
  (dec_iff _ (by decide) (by decide)).mpr
    ⟨[0, 2, 1], by simp [Cslib.Complexity.Karp.IsHamPath, Cslib.Complexity.Path.arc]⟩

-- Both arcs are there, but a path that starts and ends at `0` cannot visit `1`.
example : noWaitFlowShopMeanFlowTimeDec
    (BitstringEncoding.bitEncode (inst (allowed (encodeP 0 0 2 [(0, 1), (1, 0)])) 2)) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_iff _ (by decide) (by decide)]
  rintro ⟨l, hd, hl, -, hh, ht, -⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  simp_all

/-! ### The whole reduction -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary in
-- A satisfiable formula, an unsatisfiable formula and an undecodable bit string.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    noWaitFlowShopMeanFlowTimeDec (f (encodeCNF [[(0, false), (1, true)], [(0, true)]])) = true ∧
    noWaitFlowShopMeanFlowTimeDec (f (encodeCNF [[(0, false)], [(0, true)]])) = false ∧
    noWaitFlowShopMeanFlowTimeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_noWaitFlowShopMeanFlowTime
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime
