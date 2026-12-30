/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.SemanticCuttingPlanes
import Mathlib.Tactic.NormNum

/-!
# Concrete depth lower bounds

Contradictory units need exactly one resolution inference. The second example uses two
oppositely charged rows on the same four variables: it expands on singleton row sets,
but not on their union. Both examples have no satisfying assignment.
-/

namespace Cslib.Logic.SemanticCuttingPlanes.Tests

open Cslib.Logic.LegacyPL
open MathlibExt.Logic.SupercriticalTradeoffsWanted (treeDepth decisionTreeRefutation)

local notation "units" => ([[(0, true)], [(0, false)]] : CNF)

private theorem units_unsat : ¬ CNFSat units := by
  rintro ⟨x, hx⟩
  have hp := hx [(0, true)] (by simp)
  have hn := hx [(0, false)] (by simp)
  have htrue : x 0 = true := by simpa using hp
  have hfalse : x 0 = false := by simpa using hn
  exact Bool.noConfusion (htrue.symm.trans hfalse)

private theorem units_depth : resolutionDepth units units_unsat = 1 := by
  classical
  let u := decisionTreeRefutation units units_unsat
  have hc : (CNF.vars units).card = 1 := by decide
  have hupper := u.property.1.trans hc.le
  have hm : resolutionDepth units units_unsat ≤ treeDepth u.val := Nat.find_min' _ ⟨u.val, rfl⟩
  apply le_antisymm (hm.trans hupper)
  obtain ⟨t, ht⟩ :
      ∃ t : CNF.ResolutionTree units [], treeDepth t = resolutionDepth units units_unsat := by
    unfold resolutionDepth
    exact Nat.find_spec (p := fun k => ∃ t : CNF.ResolutionTree units [], treeDepth t = k) _
  have hpos {C : CNFClause} (t : CNF.ResolutionTree units C) (hC : C ∉ units) :
      1 ≤ treeDepth t := by
    cases t with
    | ax h => exact False.elim (hC h)
    | resolve => exact Nat.succ_pos _
    | weaken => exact Nat.succ_pos _
  rw [← ht]
  exact hpos t (by decide)

/-- **Lifted contradictory units have positive depth.** Every depth $d$ refutation of the
four-bit parity lift of $\{z,\neg z\}$ has $1\le d$. -/
public theorem contradictory_units_lift {d : ℕ} (t : Derivation (xorLift units) (0, 0) d) :
    1 ≤ d := by
  have h := xor_depth_lifting units units_unsat t
  rw [units_depth] at h
  omega

open MathlibExt.Logic.SupercriticalTradeoffsWanted (Refutation refutationDepth)

local notation "emptyInput" => ([[]] : CNF)

/-- **An empty input clause yields a depth-zero DAG.** A one-leaf semantic refutation of the
parity lift of $F=\{\bot\}$ gives a certified general resolution refutation of depth zero
whose final clause is empty. -/
public theorem empty_clause_dag : ∃ π : Refutation emptyInput, refutationDepth π = 0 ∧
    (π.val.map Prod.fst).getLast? = some [] := by
  have hu : ¬ CNFSat emptyInput := by
    rintro ⟨x, hx⟩
    simpa using hx [] (by simp)
  have hcube : Set.univ ∈ xorLift emptyInput := by
    refine ⟨[], by simp, fun _ => false, by simp, ?_⟩
    ext x
    simp
  have ht : Derivation (xorLift emptyInput) (0, 0) 0 :=
    .leaf hcube (fun _ _ => Set.mem_univ _)
  obtain ⟨π, hd⟩ := xor_depth_lifting_dag emptyInput hu ht
  exact ⟨π, Nat.eq_zero_of_le_zero hd, π.property.1.2⟩

local notation "rows" => (fun _ : Bool => (Finset.univ : Finset (Fin 4)))

private theorem four_boundary : BoundaryExpands rows 1 4 := by
  intro W hW
  rcases W.eq_empty_or_nonempty with rfl | hpos
  · delta boundary
    simp
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hW hpos.card_pos)
    delta boundary
    simp

-- These really are conflicting equations, not merely two copies of a satisfiable row.
example : ¬ ∃ x : Fin 4 → Bool, ∀ j : Bool, parity (rows j) x = j := by
  rintro ⟨x, hx⟩
  exact Bool.noConfusion ((hx false).symm.trans (hx true))

/-- **A one-row expansion test with opposite parity charges.** Each singleton row has four
boundary variables, so the unlifted depth satisfies $1\le d$. -/
public theorem opposite_rows_depth {d : ℕ} (t : Derivation (paritySystem rows id) (0, 0) d) :
    1 ≤ d := by
  have h := boundary_expander_depth rows id (r := 1) (s := 1)
    (by simpa only [show (1 : ℝ) + 3 = 4 by norm_num] using four_boundary) t
  have h' : 1 ≤ 2 * d := by exact_mod_cast (by simpa using h : (1 : ℝ) ≤ 2 * d)
  omega

end Cslib.Logic.SemanticCuttingPlanes.Tests
