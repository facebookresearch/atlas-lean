/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.QBF
public meta import CSLibExt.Algorithms.Lean.GameTree.QBF

/-!
# Quantified Boolean formula game-tree tests

The routine here evaluates a formula the direct way, by recursion on the prefix with the matrix
tested at the end, and compares that against the minimax value of the tree and against fail-soft
search of it. The two computations share no code beyond `cnfValue`, so a parity mistake in the
forced moves — handing a quantifier to the wrong player — shows up as a disagreement rather than as
two copies of the same error. It also checks the leaf count and the absence of empty inner nodes,
which is where a forced move gone wrong in the other direction would appear.

Fixtures pin the cases a restricted alternating prefix wouldn't cover: a universal quantifier
first, two quantifiers of the same kind in a row, a variable quantified twice, one the matrix
doesn't mention, and a free variable whose value the caller supplies. Pseudo-random prefixes draw
variables from a set of four whatever their length, so repeats and shadowings occur often.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta.QBF

open Cslib.Algorithms.Lean Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

/-- Truth of a formula by recursion on the prefix, with no tree built. -/
private meta def evalBool : List (Bool × ℕ) → CNF → (ℕ → Bool) → Bool
  | [], φ, a => cnfValue φ a
  | (e, v) :: rest, φ, a =>
      if e then
        evalBool rest φ (Function.update a v true) ||
          evalBool rest φ (Function.update a v false)
      else
        evalBool rest φ (Function.update a v true) &&
          evalBool rest φ (Function.update a v false)

/-- Check one formula against the direct evaluation, for both root players. -/
private meta def check (label : String) (pref : List (Bool × ℕ)) (φ : CNF)
    (a : ℕ → Bool := fun _ => false) : IO Bool := do
  let expected := evalBool pref φ a
  for p in [true, false] do
    let t := treeFrom p pref φ a
    unless minimax p t == expected && (alphaBetaSoft p ⊥ ⊤ t).ret == expected &&
        leaves t == 2 ^ pref.length && decide t.NoEmptyNodes &&
        (alphaBetaSoft p ⊥ ⊤ t).time ≤ leaves t do
      throw (IO.userError s!"{label}: player {p}, tree {minimax p t}, direct {expected}, \
        {leaves t} leaves for {pref.length} quantifiers")
  return expected

/-- The matrix saying variables `0` and `1` agree. -/
private meta def agree : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

-- Quantifier order is the whole question here, and the tree has to respect it in both directions.
#eval do
  let forallFirst ← check "∀x ∃y, x = y" [(false, 0), (true, 1)] agree
  let existsFirst ← check "∃y ∀x, x = y" [(true, 1), (false, 0)] agree
  unless forallFirst && !existsFirst do
    throw (IO.userError s!"quantifier order: {forallFirst} and {existsFirst}")
  IO.println "order: ∀x ∃y (x = y) holds and ∃y ∀x (x = y) doesn't"

#eval do
  -- Same-kind quantifiers in a row, in both kinds, and a longer alternation that starts and ends
  -- wherever it likes.
  let ee ← check "∃∃" [(true, 0), (true, 1)] [[(0, true)], [(1, true)]]
  let aa ← check "∀∀" [(false, 0), (false, 1)] [[(0, true), (1, true)], [(0, false), (1, false)]]
  let mixed ← check "∃∃∀∃" [(true, 0), (true, 1), (false, 2), (true, 3)]
    [[(0, true), (2, true)], [(1, false), (3, true)], [(2, false), (3, false)]]
  unless ee && !aa do
    throw (IO.userError s!"same-kind prefixes: ∃∃ {ee}, ∀∀ {aa}, mixed {mixed}")
  IO.println "parity: repeated quantifiers of a kind keep their own player"

#eval do
  -- Shadowing, an unused quantifier, and a free variable read off the assignment.
  let shadowed₁ ← check "∃x ∀x, x" [(true, 0), (false, 0)] [[(0, true)]]
  let shadowed₂ ← check "∀x ∃x, x" [(false, 0), (true, 0)] [[(0, true)]]
  let unused ← check "∀z, x" [(false, 7)] [[(0, true)]] (fun v => v == 0)
  let freeTrue ← check "free, true" [(true, 1)] [[(0, true), (1, false)]] (fun v => v == 0)
  let freeFalse ← check "free, false" [(false, 1)] [[(0, true), (1, true)]] (fun _ => false)
  unless !shadowed₁ && shadowed₂ && unused && freeTrue && !freeFalse do
    throw (IO.userError s!"shadowing and free variables: {shadowed₁} {shadowed₂} {unused} \
      {freeTrue} {freeFalse}")
  IO.println "variables: shadowing follows the inner quantifier, free variables keep their value"

#eval do
  let emptyMatrix ← check "empty matrix" [(false, 0), (true, 1)] []
  let emptyClause ← check "empty clause" [(true, 0)] [[]]
  let noQuantifiers ← check "no quantifiers" [] agree (fun _ => true)
  unless emptyMatrix && !emptyClause && noQuantifiers &&
      leaves (tree [] agree (fun _ => true)) == 1 do
    throw (IO.userError "empty matrix, empty clause, or empty prefix")
  IO.println "boundaries: an empty matrix holds, an empty clause doesn't, no prefix is one leaf"

/-- A pseudo-random formula. Prefix variables come from a set of four and matrix variables from
a set of five, so a variable is often quantified twice and the matrix often mentions one the
prefix never binds. -/
private meta def randFormula (seed : ℕ) : List (Bool × ℕ) × CNF :=
  let step := fun s => (s * 1103515245 + 12345) % 2147483648
  let pref := (List.range (seed % 7 + 1)).map fun i =>
    let s := step (seed + i * 2654435761)
    (s % 2 == 0, s / 7 % 4)
  let φ := (List.range (seed / 3 % 5 + 1)).map fun i =>
    let s := step (seed * 31 + i * 40503)
    (List.range (s % 3 + 1)).map fun j =>
      let t := step (s + j * 7919)
      (t % 5, t / 11 % 2 == 0)
  (pref, φ)

#eval do
  let mut holds := 0
  let mut pruned := 0
  for i in [0:400] do
    let (pref, φ) := randFormula (i * 104729 + 17)
    let a : ℕ → Bool := fun v => (i + v) % 3 == 0
    if ← check s!"random {i}" pref φ a then
      holds := holds + 1
    if (alphaBetaSoft true ⊥ ⊤ (tree pref φ a)).time < leaves (tree pref φ a) then
      pruned := pruned + 1
  unless 0 < holds && holds < 400 && 0 < pruned do
    throw (IO.userError s!"the random formulas aren't exercising anything: {holds} hold, \
      pruning helped on {pruned}")
  IO.println s!"400 pseudo-random formulas: tree and search agree with direct evaluation for both \
    root players, {holds} of them hold, and pruning evaluated fewer leaves than the tree has on \
    {pruned}"

/-! Closed checks -/

example (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    (minimax true (tree pref φ a) = true ↔ EvalQBF pref φ a) ∧
      ((alphaBetaSoft true ⊥ ⊤ (tree pref φ a)).ret = true ↔ EvalQBF pref φ a) ∧
      leaves (tree pref φ a) = 2 ^ pref.length :=
  ⟨minimax_tree_eq_true_iff pref φ a, alphaBetaSoft_tree_eq_true_iff pref φ a,
    leaves_treeFrom true pref φ a⟩

/-- Determinacy for the quantifier game: one player or the other can force the matrix. -/
example (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    ((∃ σ, MaxForces true (tree pref φ a) (fun x => x = true) σ) ↔ EvalQBF pref φ a) ∧
      ((∃ τ, MinForces true (tree pref φ a) (fun x => x = false) τ) ↔ ¬EvalQBF pref φ a) :=
  ⟨exists_maxForces_tree_iff pref φ a, exists_minForces_tree_iff pref φ a⟩

/-- The formula from the tests, as a statement about `EvalQBF` rather than about a computed value.
-/
example : EvalQBF [(false, 0), (true, 1)] [[(0, true), (1, false)], [(0, false), (1, true)]]
    (fun _ => false) := by
  rw [← minimax_tree_eq_true_iff]
  decide +kernel

#print axioms minimax_treeFrom_eq_true_iff
#print axioms alphaBetaSoft_tree_eq_true_iff
#print axioms exists_maxForces_tree_iff
#print axioms exists_minForces_tree_iff

end Cslib.Algorithms.Lean.AlphaBeta.QBF
