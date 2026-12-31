/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.ShallowPruning
public meta import CSLibExt.Algorithms.Lean.GameTree.ShallowPruning
public import Mathlib.Order.Fin.Basic
public meta import Mathlib.Order.Fin.Basic

/-!
# Shallow pruning tests

Executed fixtures, with values in `Fin 101` (`⊥ = 0`, `⊤ = 100`), following `FailSoftTests`. For
every bound in a grid each fixture checks Fishburn's relation for both players, and for every
nonempty deep window it checks that deep fail-hard and fail-soft search evaluate no more leaves
than shallow search. The fixtures also count how often deep search is strictly cheaper, since an
inequality that was always an equality wouldn't show that the forgotten bound matters.

The gap family gets concrete sizes, including `k = 0`, where the two searches agree. Closed checks
instantiate the theorems and take the worst-case family at several branching factors and depths,
since its construction is private to the module.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

private abbrev V := Fin 101

private meta def lf (x : ℕ) : GameTree V := .leaf (Fin.ofNat 101 x)

private meta def val (x : ℕ) : V := Fin.ofNat 101 x

/-- Check correctness and the cost comparison on one tree, returning how many windows made deep
search strictly cheaper. -/
private meta def check (label : String) (t : GameTree V) (quiet : Bool := false) : IO ℕ := do
  unless (alphaBetaShallow true ⊤ t).ret == minimax true t &&
      (alphaBetaShallow false ⊥ t).ret == minimax false t do
    throw (IO.userError s!"{label}: top level isn't exact")
  for c in [0, 10, 25, 40, 50, 60, 75, 90, 100] do
    let s := alphaBetaShallow true (val c) t
    let s' := alphaBetaShallow false (val c) t
    unless s.time ≤ leaves t && s'.time ≤ leaves t do
      throw (IO.userError s!"{label}: bound {c} evaluates more leaves than the tree has")
    if 0 < c then
      unless decide (Fishburn ⊥ (val c) (minimax true t) s.ret) do
        throw (IO.userError
          s!"{label}: maximizer bound {c}: shallow {s.ret}, minimax {minimax true t}")
    if c < 100 then
      unless decide (Fishburn (val c) ⊤ (minimax false t) s'.ret) do
        throw (IO.userError
          s!"{label}: minimizer bound {c}: shallow {s'.ret}, minimax {minimax false t}")
  let mut cheaper := 0
  for a in [0, 10, 25, 40, 50, 60, 75, 90, 100] do
    for b in [0, 10, 25, 40, 50, 60, 75, 90, 100] do
      if a < b then
        let deep := alphaBeta true (val a) (val b) t
        let soft := alphaBetaSoft true (val a) (val b) t
        let shallow := alphaBetaShallow true (val b) t
        let deep' := alphaBeta false (val a) (val b) t
        let soft' := alphaBetaSoft false (val a) (val b) t
        let shallow' := alphaBetaShallow false (val a) t
        unless deep.time ≤ shallow.time && soft.time ≤ shallow.time &&
            deep'.time ≤ shallow'.time && soft'.time ≤ shallow'.time do
          throw (IO.userError
            s!"{label}: window [{a}, {b}]: deep {deep.time}/{deep'.time}, \
              shallow {shallow.time}/{shallow'.time}")
        if deep.time < shallow.time || deep'.time < shallow'.time then
          cheaper := cheaper + 1
  unless quiet do
    IO.println s!"{label}: minimax {minimax true t}, deep \
      {(alphaBeta true ⊥ ⊤ t).time} leaves, shallow {(alphaBetaShallow true ⊤ t).time} of \
      {leaves t}, deep strictly cheaper on {cheaper} windows"
  return cheaper

-- The gap family at concrete sizes. Deep search stays at two leaves, shallow search takes every
-- leaf, and both return 50.
#eval do
  for k in [0, 1, 2, 10, 100] do
    let t := shallowGapTree (val 20) (val 50) k
    unless (alphaBeta true ⊥ ⊤ t).time == 2 && (alphaBetaShallow true ⊤ t).time == k + 2 &&
        leaves t == k + 2 && minimax true t == val 50 &&
        (alphaBetaShallow true ⊤ t).ret == val 50 do
      throw (IO.userError
        s!"gap tree k={k}: deep {(alphaBeta true ⊥ ⊤ t).time}, \
          shallow {(alphaBetaShallow true ⊤ t).time}, leaves {leaves t}")
  IO.println "gap tree: deep 2 leaves at every size, shallow every leaf, value 50"

-- The book's example, where a parent's own bound happens to be enough and the two searches agree
-- at the top level. Narrower deep windows still separate them, which the window grid counts.
#eval do
  let t : GameTree V :=
    .node [.node [.node [lf 2, lf 3], .node [lf 5, lf 9]],
      .node [.node [lf 0, lf 1], .node [lf 7, lf 5]]]
  let _ ← check "book example" t

-- A small worst-ordered tree by hand: separated blocks with the best block last at every node.
-- Deep and shallow search both take all eight leaves, which is the depth-three instance of the
-- worst-case theorem in miniature.
#eval do
  let u : GameTree V :=
    .node [.node [.node [lf 12, lf 13], .node [lf 10, lf 11]],
      .node [.node [lf 16, lf 17], .node [lf 14, lf 15]]]
  unless leaves u == 8 && (alphaBeta true ⊥ ⊤ u).time == 8 &&
      (alphaBetaShallow true ⊤ u).time == 8 do
    throw (IO.userError
      s!"worst ordering: deep {(alphaBeta true ⊥ ⊤ u).time}, \
        shallow {(alphaBetaShallow true ⊤ u).time} of {leaves u}, minimax {minimax true u}")
  IO.println s!"worst ordering by hand: 8 of 8 leaves both ways, minimax {minimax true u}"

-- Bounds at the ends, where correctness isn't claimed but the cost bound still holds, and empty
-- nodes, where the accumulator is the answer.
#eval do
  unless (alphaBetaShallow true ⊥ (.node [lf 5, lf 6, lf 7])).time == 1 &&
      (alphaBetaShallow true (val 50) (.node [])).ret == ⊥ &&
      (alphaBetaShallow false (val 50) (.node [])).ret == ⊤ &&
      (alphaBetaShallowList true (val 50) (val 12) []).ret == val 12 do
    throw (IO.userError "end bounds and empty nodes")
  IO.println "end bounds: a bound of ⊥ cuts at once, an empty node returns the accumulator"

#eval do
  let fixtures : List (String × GameTree V) :=
    [("R&N Figure 5.5",
        .node [.node [lf 3, lf 12, lf 8], .node [lf 2, lf 4, lf 6], .node [lf 14, lf 5, lf 2]]),
      ("no moves", .node []),
      ("empty children", .node [.node [], lf 42, .node [.node []]]),
      ("chain of single moves", .node [.node [.node [.node [lf 42]]]]),
      ("gap tree, k = 20", shallowGapTree (val 20) (val 50) 20),
      ("ties everywhere", .node [.node [lf 50, lf 50], .node [lf 50, lf 50]]),
      ("ends of the order", .node [.node [lf 0, lf 100], .node [lf 100, lf 0]])]
  for (label, t) in fixtures do
    let _ ← check label t

/-- A pseudo-random tree from seed `s`, branching 0 to 3 and depth at most `d`. -/
private meta def rand (s : ℕ) : ℕ → ℕ × GameTree V
  | 0 => ((s * 1103515245 + 12345) % 2147483648, lf (s % 101))
  | d + 1 =>
    let s := (s * 1103515245 + 12345) % 2147483648
    if s % 6 == 0 then (s, lf (s / 7 % 101)) else
    let k := s / 11 % 4
    let (s, ts) := (List.range k).foldl (fun (acc : ℕ × List (GameTree V)) _ =>
      let (s', t) := rand acc.1 d
      (s', acc.2 ++ [t])) (s, [])
    (s, .node ts)

#eval do
  let mut cheaper := 0
  for i in [0:300] do
    let (_, t) := rand (i * 7919 + 1) 5
    cheaper := cheaper + (← check s!"random {i}" t (quiet := true))
  unless 0 < cheaper do
    throw (IO.userError "deep search was never cheaper, so the fixtures aren't exercising it")
  IO.println s!"300 pseudo-random trees: Fishburn on every bound, deep never dearer and \
    strictly cheaper on {cheaper} tree-window pairs"

/-! Closed checks -/

example {b : V} (t : GameTree V) (h : ⊥ < b) :
    Fishburn ⊥ b (minimax true t) (alphaBetaShallow true b t).ret :=
  alphaBetaShallow_true_fishburn t h

example {a : V} (t : GameTree V) (h : a < ⊤) :
    Fishburn a ⊤ (minimax false t) (alphaBetaShallow false a t).ret :=
  alphaBetaShallow_false_fishburn t h

example (t : GameTree V) :
    (alphaBetaShallow true ⊤ t).ret = minimax true t ∧
      (alphaBetaShallow false ⊥ t).ret = minimax false t :=
  ⟨alphaBetaShallow_true_top t, alphaBetaShallow_false_bot t⟩

example {a b : V} (t : GameTree V) (h : a < b) :
    (alphaBeta true a b t).time ≤ (alphaBetaShallow true b t).time ∧
      (alphaBetaSoft true a b t).time ≤ (alphaBetaShallow true b t).time ∧
      (alphaBeta false a b t).time ≤ (alphaBetaShallow false a t).time ∧
      (alphaBetaSoft false a b t).time ≤ (alphaBetaShallow false a t).time ∧
      (alphaBetaShallow true b t).time ≤ leaves t :=
  ⟨alphaBeta_true_time_le_alphaBetaShallow t h le_rfl,
    alphaBetaSoft_true_time_le_alphaBetaShallow t h le_rfl,
    alphaBeta_false_time_le_alphaBetaShallow t h le_rfl,
    alphaBetaSoft_false_time_le_alphaBetaShallow t h le_rfl,
    alphaBetaShallow_time_le true b t⟩

example (k : ℕ) : ∃ t : GameTree V, minimax true t = 50 ∧ (alphaBeta true ⊥ ⊤ t).time = 2 ∧
    (alphaBetaShallow true ⊤ t).time - (alphaBeta true ⊥ ⊤ t).time = k :=
  shallowGapTree_gap (x := 20) (y := 50) (by decide) (by decide) (by decide) k

example {k d : ℕ} {t : GameTree V} (h : Uniform k d t) : leaves t = k ^ d := h.leaves_eq

/-- The worst case at a few sizes, including depth zero and branching factor one, where every
search trivially takes the one leaf there is. -/
example :
    (∃ t : GameTree EInt, Uniform 3 4 t ∧ ⊥ < minimax true t ∧ minimax true t < ⊤ ∧
        (alphaBeta true ⊥ ⊤ t).time = 81 ∧ (alphaBetaSoft true ⊥ ⊤ t).time = 81 ∧
        (alphaBetaShallow true ⊤ t).time = 81) ∧
      (∃ t : GameTree EInt, Uniform 2 5 t ∧ ⊥ < minimax false t ∧ minimax false t < ⊤ ∧
        (alphaBeta false ⊥ ⊤ t).time = 32 ∧ (alphaBetaSoft false ⊥ ⊤ t).time = 32 ∧
        (alphaBetaShallow false ⊥ t).time = 32) ∧
      (∃ t : GameTree EInt, Uniform 1 7 t ∧ ⊥ < minimax true t ∧ minimax true t < ⊤ ∧
        (alphaBeta true ⊥ ⊤ t).time = 1 ∧ (alphaBetaSoft true ⊥ ⊤ t).time = 1 ∧
        (alphaBetaShallow true ⊤ t).time = 1) ∧
      (∃ t : GameTree EInt, Uniform 4 0 t ∧ ⊥ < minimax true t ∧ minimax true t < ⊤ ∧
        (alphaBeta true ⊥ ⊤ t).time = 1 ∧ (alphaBetaSoft true ⊥ ⊤ t).time = 1 ∧
        (alphaBetaShallow true ⊤ t).time = 1) :=
  ⟨exists_uniform_alphaBeta_true_time_eq_pow (by decide) 4,
    exists_uniform_alphaBeta_false_time_eq_pow (by decide) 5,
    exists_uniform_alphaBeta_true_time_eq_pow (by decide) 7,
    exists_uniform_alphaBeta_true_time_eq_pow (by decide) 0⟩

/-- Best and worst cases side by side: a perfectly ordered uniform tree costs the Knuth–Moore
count, and some uniform tree of the same shape costs every leaf. -/
example {k d : ℕ} (hk : 1 ≤ k) {t : GameTree V} (hu : Uniform k d t)
    (hpo : PerfectlyOrdered true t) (h1 : ⊥ < minimax true t) (h2 : minimax true t < ⊤) :
    (alphaBeta true ⊥ ⊤ t).time = k ^ ((d + 1) / 2) + k ^ (d / 2) - 1 ∧
      ∃ u : GameTree EInt, Uniform k d u ∧ (alphaBeta true ⊥ ⊤ u).time = k ^ d := by
  refine ⟨alphaBeta_leafCount_perfect hu hpo h1 h2, ?_⟩
  obtain ⟨u, hu, -, -, htime, -, -⟩ := exists_uniform_alphaBeta_true_time_eq_pow hk d
  exact ⟨u, hu, htime⟩

#print axioms alphaBetaShallow_true_fishburn
#print axioms alphaBeta_true_time_le_alphaBetaShallow
#print axioms shallowGapTree_gap
#print axioms Uniform.leaves_eq
#print axioms exists_uniform_alphaBeta_true_time_eq_pow
#print axioms exists_uniform_alphaBeta_false_time_eq_pow

end Cslib.Algorithms.Lean.AlphaBeta
