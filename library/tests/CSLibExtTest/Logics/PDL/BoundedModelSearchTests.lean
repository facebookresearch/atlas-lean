/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.BoundedModelSearch

/-!
# Tests for bounded model search in PDL

This file checks the following behaviors of `Cslib.PDL.satSearch`, `Cslib.PDL.validSearch`, and
their helper definitions in `Cslib.PDL.BoundedModelSearch`:

1. Symbol collection on falsity, on nested tests and iterations (with deduplication), and on
   overlapping natural-number names across the distinct proposition and program sorts.
2. Computation of the search bound `2 ^ |FL(φ)|` on falsity and on `[0*]0`.
3. Degenerate world counts: `satSearchAt` returns `false` on `0` worlds even for `⊥ → ⊥`, and on
   `1` world `boolMatStar` of the empty matrix is the `1`-by-`1` identity matrix.
4. Evaluation clauses on concrete finite assignments: falsity and pointwise implication, dead-end
   worlds making `[0]⊥` true, non-commutative sequence execution order (`0; 1` vs `1; 0`),
   entrywise disjunction for choice, diagonal guard matrices for tests, and iteration as the union
   of the identity and powers `1` through `n - 1` on a 4-world directed path and a 3-world cycle.
5. Uncollected proposition and atomic program symbols interpreted as empty when omitted from the
   symbol lists passed to `satSearchAt`.
6. End-to-end `satSearch` and `validSearch` results on `⊥`, `atom 0`, `⊥ → ⊥`, `[⊥?]⊥`,
   `[⊥?*]⊥`, the 2-world-minimum formula `¬(p_0 → [a_0]p_0)` (unsatisfiable on `1` world,
   satisfiable on `2` worlds), and the sort-separation formula `¬(¬p_0 → [a_0]⊥)`.
-/

set_option autoImplicit false

open Cslib.PDL
open Cslib.PDL.BoundedModelSearch

namespace CSLibExtTest.Logics.PDL.BoundedModelSearch

/-! ### 1. Symbol collection and sort separation -/

-- Falsity has no proposition or atomic program names.
example : formulaAtoms .bot = [] ∧ formulaLabels .bot = [] := by decide

-- Names inside tests and iterations are collected and deduplicated.
example :
    let φ : Formula ℕ ℕ :=
      .box (.star (.seq (.test (.box (.atomic 3) (.atom 5))) (.atomic 3))) (.atom 2)
    formulaAtoms φ = [5, 2] ∧ formulaLabels φ = [3] := by decide

-- Proposition `0` and atomic program `0` are collected into distinct sorts.
example :
    formulaAtoms (.box (.atomic 0) (.atom 0)) = [0] ∧
    formulaLabels (.box (.atomic 0) (.atom 0)) = [0] ∧
    formulaAtoms (.box (.atomic 0) .bot) = [] ∧
    formulaLabels (.atom 0) = [] := by decide

/-! ### 2. Search bound -/

-- `|FL(⊥)| = 1` gives bound `2`, and `|FL([0*]0)| = 3` gives bound `8`.
example :
    searchBound .bot = 2 ∧
    searchBound (.box (.star (.atomic 0)) (.atom 0)) = 8 := by decide

/-! ### 3. Degenerate world counts -/

-- On `0` worlds, `satSearchAt` returns `false` even for the tautology `⊥ → ⊥`.
example : satSearchAt [] [] (.imp .bot .bot) 0 = false := by decide

-- On `1` world, `boolMatStar` of the empty matrix is still the identity matrix.
example : boolMatStar (n := 1) (fun _ _ => false) 0 0 = true := by decide

/-! ### 4. Formula and program evaluator clauses -/

-- Falsity is all-false and implication is pointwise Boolean implication across all 4 combinations.
example :
    let val : ℕ → Fin 4 → Bool := fun p w =>
      if p = 0 then (w == 2 || w == 3)
      else if p = 1 then (w == 1 || w == 3)
      else false
    let rel : ℕ → Fin 4 → Fin 4 → Bool := fun _ _ _ => false
    evalFormula val rel .bot 0 = false ∧
    evalFormula val rel (.imp (.atom 0) (.atom 1)) 0 = true ∧
    evalFormula val rel (.imp (.atom 0) (.atom 1)) 1 = true ∧
    evalFormula val rel (.imp (.atom 0) (.atom 1)) 2 = false ∧
    evalFormula val rel (.imp (.atom 0) (.atom 1)) 3 = true := by decide

-- A box holds vacuously at a dead-end world and fails at a world with a falsifying successor.
example :
    let val : ℕ → Fin 2 → Bool := fun _ _ => false
    let rel : ℕ → Fin 2 → Fin 2 → Bool := fun a w u => a == 0 && w == 1 && u == 0
    evalFormula val rel (.box (.atomic 0) .bot) 0 = true ∧
    evalFormula val rel (.box (.atomic 0) .bot) 1 = false := by decide

-- Sequence composes matrices in execution order (`0; 1` goes `0 → 1 → 2`, while `1; 0` does not).
example :
    let val : ℕ → Fin 3 → Bool := fun _ _ => false
    let rel : ℕ → Fin 3 → Fin 3 → Bool := fun a w u =>
      (a == 0 && w == 0 && u == 1) || (a == 1 && w == 1 && u == 2)
    evalProgram val rel (.seq (.atomic 0) (.atomic 1)) 0 2 = true ∧
    evalProgram val rel (.seq (.atomic 1) (.atomic 0)) 0 2 = false := by decide

-- Choice is entrywise disjunction.
example :
    let val : ℕ → Fin 2 → Bool := fun _ _ => false
    let rel : ℕ → Fin 2 → Fin 2 → Bool := fun a w u =>
      (a == 0 && w == 0 && u == 1) || (a == 1 && w == 1 && u == 0)
    evalProgram val rel (.choice (.atomic 0) (.atomic 1)) 0 1 = true ∧
    evalProgram val rel (.choice (.atomic 0) (.atomic 1)) 1 0 = true ∧
    evalProgram val rel (.choice (.atomic 0) (.atomic 1)) 0 0 = false := by decide

-- A test evaluates to the diagonal matrix of its guard vector.
example :
    let val : ℕ → Fin 2 → Bool := fun p w => p == 0 && w == 1
    let rel : ℕ → Fin 2 → Fin 2 → Bool := fun _ _ _ => false
    evalProgram val rel (.test (.atom 0)) 0 0 = false ∧
    evalProgram val rel (.test (.atom 0)) 1 1 = true ∧
    evalProgram val rel (.test (.atom 0)) 1 0 = false ∧
    evalProgram val rel (.test (.atom 0)) 0 1 = false := by decide

-- On a 4-world path `0 → 1 → 2 → 3`, iteration reaches `(0, 3)` at power `n - 1 = 3` (not `2`),
-- includes the diagonal, and adds no backward edge.
example :
    let path : Fin 4 → Fin 4 → Bool := fun w u => w.val + 1 == u.val
    boolMatStarAux path 2 0 3 = false ∧
    boolMatStar path 0 3 = true ∧
    boolMatStar path 2 2 = true ∧
    boolMatStar path 3 0 = false := by decide

-- On a 3-world directed cycle `0 → 1 → 2 → 0`, iteration relates every pair of worlds.
example :
    let cyc : Fin 3 → Fin 3 → Bool := fun w u => (w.val + 1) % 3 == u.val
    (List.finRange 3).all (fun w => (List.finRange 3).all (fun u => boolMatStar cyc w u)) = true :=
  by decide

/-! ### 5. Uncollected symbols interpreted as empty -/

-- Omitting proposition `0` or atomic program `0` from the collected lists forces each to be empty.
example :
    satSearchAt [] [] (.atom 0) 2 = false ∧
    satSearchAt [] [] (.imp (.box (.atomic 0) .bot) .bot) 2 = false := by decide

/-! ### 6. End-to-end `satSearch` and `validSearch` -/

-- Falsity is neither satisfiable nor valid.
example : satSearch .bot = false ∧ validSearch .bot = false := by decide

-- An atomic proposition is satisfiable but not valid.
example : satSearch (.atom 0) = true ∧ validSearch (.atom 0) = false := by decide

-- `⊥ → ⊥` and `[⊥?]⊥` are valid.
example :
    validSearch (.imp .bot .bot) = true ∧
    validSearch (.box (.test .bot) .bot) = true := by decide

-- `[⊥?*]⊥` is unsatisfiable because iteration always includes the identity matrix.
example :
    satSearch (.box (.star (.test .bot)) .bot) = false ∧
    validSearch (.box (.star (.test .bot)) .bot) = false := by decide

-- `¬(p_0 → [a_0]p_0)` requires at least `2` worlds: `satSearchAt` returns `false` at `n = 1`
-- and `true` at `n = 2`, so `satSearch` returns `true` and `p_0 → [a_0]p_0` is not valid.
example :
    let ψ : Formula ℕ ℕ := .imp (.atom 0) (.box (.atomic 0) (.atom 0))
    let φ : Formula ℕ ℕ := .imp ψ .bot
    satSearchAt (formulaAtoms φ) (formulaLabels φ) φ 1 = false ∧
    satSearchAt (formulaAtoms φ) (formulaLabels φ) φ 2 = true ∧
    satSearch φ = true ∧
    validSearch ψ = false := by decide

-- Sort separation in search: `¬(¬p_0 → [a_0]⊥)` is satisfied on `1` world where proposition `0`
-- is false and atomic program `0` has a self-loop.
example :
    let ψ : Formula ℕ ℕ := .imp (.imp (.atom 0) .bot) (.box (.atomic 0) .bot)
    let φ : Formula ℕ ℕ := .imp ψ .bot
    satSearch φ = true ∧ validSearch ψ = false := by decide

end CSLibExtTest.Logics.PDL.BoundedModelSearch
