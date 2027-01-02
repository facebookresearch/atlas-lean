/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueLocallyConnectedDefs

/-!
# Tests for the definitions of CLIQUE on locally connected graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueLocallyConnected

open BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open CliqueClawFree (CliqueClawFreeInstance Graph CliqueClawFreeFeasible)

private theorem accepts_iff (i : CliqueClawFreeInstance) :
    cliqueLocallyConnectedDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueClawFreeFeasible i := by
  simp [cliqueLocallyConnectedDec, bitDecode_bitEncode]

-- The triangle is locally connected, and all three of its vertices form a clique.
example : cliqueLocallyConnectedDec (bitEncode (3, [(0, 1), (1, 2), (2, 0)], 3)) = true := by
  have adj (a b : Fin 3) (h : a ≠ b) : (Graph (3, [(0, 1), (1, 2), (2, 0)], 3)).Adj a b :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, by revert a b; decide⟩
  refine (accepts_iff _).mpr ⟨⟨by decide, fun v => ?_, by decide, by decide⟩, Finset.univ,
    by decide, fun a _ b _ => adj a b⟩
  have hv : v ≠ v + 1 := by revert v; decide
  exact .of_isUniversal (v := ⟨v + 1, adj v (v + 1) hv⟩) fun w hw =>
    adj _ _ fun e => hw (Subtype.ext e)

private abbrev path : CliqueClawFreeInstance := (3, [(0, 1), (1, 2)], 2)

private theorem path_adj (a b : Fin 3) :
    (Graph path).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  refine (SimpleGraph.fromRel_adj _ _ _).trans ?_
  revert a b
  decide

-- In the path `0 - 1 - 2` the two neighbours of `1` are not adjacent. So the instance is malformed,
-- although `0` and `1` form a clique.
example : CliqueClawFreeFeasible path ∧ cliqueLocallyConnectedDec (bitEncode path) = false := by
  constructor
  · refine ⟨{0, 1}, by decide, ?_⟩
    rw [Finset.coe_pair]
    exact SimpleGraph.isClique_pair.mpr fun _ => (path_adj 0 1).mpr (by decide)
  · rw [← Bool.not_eq_true, accepts_iff]
    rintro ⟨⟨-, h, -⟩, -⟩
    let a : (Graph path).neighborSet (1 : Fin 3) := ⟨(0 : Fin 3), (path_adj 1 0).mpr (by decide)⟩
    let b : (Graph path).neighborSet (1 : Fin 3) := ⟨(2 : Fin 3), (path_adj 1 2).mpr (by decide)⟩
    have hab : a ≠ b := fun e => absurd (congrArg Subtype.val e : (0 : Fin 3) = 2) (by decide)
    obtain ⟨⟨w, h₁⟩, h₀⟩ := ((h (1 : Fin 3)).preconnected a b).nonempty_neighborSet_left hab
    have h₁ : 1 + 1 = w.val ∨ w.val + 1 = 1 := (path_adj 1 w).mp h₁
    have h₀ : 0 + 1 = w.val ∨ w.val + 1 = 0 := (path_adj 0 w).mp h₀
    omega

-- The neighbourhood of an isolated vertex is empty, which does not count as connected.
example : ¬ WellFormed (1, [], 1) := by
  rintro ⟨-, h, -⟩
  obtain ⟨⟨w, hw⟩⟩ := (h 0).nonempty
  exact (show (Graph (1, [], 1)).Adj 0 w from hw).ne (Subsingleton.elim (α := Fin 1) _ _)

-- The bound may not exceed the number of vertices.
example (es : List (ℕ × ℕ)) : ¬ WellFormed (3, es, 4) := fun h => absurd h.2.2.2 (by simp)

-- A lone continuation bit is a truncated instance encoding.
example : cliqueLocallyConnectedDec [true] = false := by
  have h : bitDecode (α := CliqueClawFreeInstance) [true] = none := rfl
  simp [cliqueLocallyConnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueLocallyConnected
