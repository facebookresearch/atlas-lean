/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CookLevin.ToffoliTableau

/-!
# Tests: the tableau of a run as a Toffoli program

The tableau program of any encoded machine on the empty input with no steps, run on wires `0` and
`1` holding `1`: its row holds the code of the initial (label, state) pair and empty cells.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.ToffoliTableauTests

set_option autoImplicit false

open Cslib.Complexity.Classes.QuantumGates
open Cslib.Complexity.CookLevin.Situation

#print axioms Enc.tableau_targets
#print axioms Enc.tableau_sources
#print axioms Enc.tableau_correct
#print axioms Enc.polyRaw_tableau

variable {M : _root_.Turing.FinTM2} (E : Enc M)

/-- The number of definitions is the width of the first row plus one step width per step. -/
example (H B o len : ℕ) (w : ℕ → ℕ) (u₀ k₀ b₁ b₀ T : ℕ) :
    (E.tableau H B o len w u₀ k₀ b₁ b₀ T).length = E.rowWidth H + T * E.stepWidth H := by
  rw [← List.length_map (f := Prod.fst), Enc.tableau_targets, List.length_range']

/-- On the empty input and after no step, the row holds the code of the initial (label, state)
pair, and each cell holds the code `0` of the empty cell. -/
theorem runDefs_tableau_empty (sym : Bool → M.Γ M.k₀) (hsym : sym true ≠ sym false) :
    let F := runDefs (E.tableau (depth M) 2 0 0 id (E.lc (some M.main, M.initialState))
      (E.kc M.k₀) (E.enc M.k₀ (sym true)) (E.enc M.k₀ (sym false)) 0)
      fun q => if q < 2 then 1 else 0
    (∀ u < E.A0, F (E.codeWire (depth M) 2 0 u) =
      if E.lc (some M.main, M.initialState) = u then 1 else 0) ∧
    ∀ k < E.KK, ∀ j < depth M, ∀ x < E.g, F (E.cellWire (depth M) 2 0 k j x) =
      if x = 0 then 1 else 0 := by
  intro F
  have hsrc := E.tableau_sources (o := 0) (w := id) (u₀ := E.lc (some M.main, M.initialState))
    (k₀ := E.kc M.k₀) (b₁ := E.enc M.k₀ (sym true)) (b₀ := E.enc M.k₀ (sym false)) (T := 0)
    (le_refl (depth M)) Nat.one_lt_two (len := 0) (by omega)
  have htgt := E.tableau_targets (depth M) 2 0 0 id (E.lc (some M.main, M.initialState))
    (E.kc M.k₀) (E.enc M.k₀ (sym true)) (E.enc M.k₀ (sym false)) 0
  have hge : ∀ d ∈ E.tableau (depth M) 2 0 0 id (E.lc (some M.main, M.initialState))
      (E.kc M.k₀) (E.enc M.k₀ (sym true)) (E.enc M.k₀ (sym false)) 0, 2 ≤ d.1 := fun d hd => by
    have h := List.mem_map_of_mem (f := Prod.fst) hd
    rw [htgt, List.mem_range'_1] at h
    exact h.1
  have hlow : ∀ q < 2, F q = 1 := fun q hq => by
    refine (runDefs_of_forall_ne (fun d hd => ?_) _).trans (ite_eq_left hq)
    have := hge d hd
    omega
  have h := E.tableau_correct (T := 0) (B := 2) (o := 0) (w := id) (F := F) sym hsym []
    (fun d hd => by
      refine (runDefs_of_mem (fun d hd p hp => (hsrc d hd p hp).2)
        (by rw [htgt]; exact List.pairwise_lt_range') _ hd).trans ?_
      rw [ite_eq_right (by have := hge d hd; omega), zero_add])
    (hlow 0 (by omega)) (hlow 1 (by omega)) (by simp) (H := depth M) (by simp) 0 le_rfl
  refine ⟨h.1, fun k hk j hj x hx => (h.2 k hk j hj x hx).trans ?_⟩
  have hstk : ∀ i, (_root_.Turing.initList M []).stk i = [] := fun i => by
    by_cases hi : i = M.k₀
    · subst hi
      simp [_root_.Turing.initList]
    · simp [_root_.Turing.initList, hi]
  have hc : E.cell (runI M (_root_.Turing.initList M []) 0) k j = 0 := by
    simp [Enc.cell, runI, hstk]
  simp only [List.map_nil, hc, eq_comm]

#print axioms runDefs_tableau_empty

end Cslib.Complexity.CookLevin.ToffoliTableauTests
