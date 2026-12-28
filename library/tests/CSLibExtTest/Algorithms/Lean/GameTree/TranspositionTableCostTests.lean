/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.TranspositionTableCost
public meta import CSLibExt.Algorithms.Lean.GameTree.TranspositionTableCost

/-!
# Transposition-table cost tests

Executed fixtures compare the AVL table against the association list it simulates, then check the
account against the run it measures. Values are in `Fin 101`, following the other game-tree tests.
For every nonempty window in a grid, a run checks equal values and visits, agreeing finished
entries, stores equal to expansions, probes no greater than uncached visits, and both logarithmic
step bounds. Bounded generations, aspiration windows, iterative deepening, and a policy that drops
the whole table after each store run on the same graphs, because their correctness is supposed to
come from one interface theorem rather than from representation-specific luck.

Two fixtures pin what a grid can't name. A root whose many successors all hit has one expansion and
one probe per successor plus its own, which is why expansions alone can't carry the total cost. A
direct AVL test inserts keys out of order, replaces some of them, and checks size, sorted inorder
keys, counted-operation results, and the logarithmic caps. Closed checks instantiate the main
simulation, correctness, cost, and bounded-table theorems.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

private abbrev V := Fin 101

private meta def val (x : ℕ) : V := Fin.ofNat 101 x

/-- Check one graph across a window grid. The list search is the reference for value, visits, and
finished entries; the uncached search is the reference for probes and the total step bound. -/
private meta def check (label : String) (g : GameGraph ℕ V) (n : ℕ) (p : Bool) (x : ℕ)
    (quiet : Bool := false) : IO ℕ := do
  let v := graphValue g n p x
  let mut hits := 0
  for a in [0, 10, 25, 40, 50, 60, 75, 90] do
    for b in [10, 25, 40, 50, 60, 75, 90, 100] do
      if a < b then
        let a' := val a
        let b' := val b
        let list := alphaBetaSoftCached g n p a' b' [] x
        let avl := alphaBetaSoftAvl g n p a' b' AvlTranspositionTable.empty x
        let costed := alphaBetaSoftAvlCosted g n p a' b' AvlTranspositionTable.empty x
        let unc := alphaBetaSoftUncached g n p a' b' x
        unless avl.value == list.value && avl.work == list.work &&
            avl.state.size == list.state.length &&
            costed.value == avl.value && costed.work == avl.work &&
            costed.state.1.size == avl.state.size do
          throw (IO.userError
            s!"{label}: window [{a}, {b}]: AVL {avl.value} in {avl.work} visits and \
              {avl.state.size} entries, list {list.value} in {list.work} and \
              {list.state.length}, accounted {costed.value} in {costed.work}")
        for (k, e) in list.state do
          unless decide (avl.state.lookup k = e) do
            throw (IO.userError s!"{label}: finished AVL and list entries disagree")
          let kv := graphValue g k.depth k.player k.position
          unless e.lo ≤ kv && kv ≤ e.hi do
            throw (IO.userError s!"{label}: a finished entry doesn't bracket its value")
        let acc := costed.state.2
        unless acc.stores == costed.work && costed.work ≤ acc.probes &&
            acc.probes ≤ unc.work && costed.work ≤ unc.work &&
            acc.steps ≤ (acc.probes + costed.work) *
              (16 * (Nat.log2 (costed.work + 1) + 1)) &&
            acc.steps ≤ 2 * unc.work * (16 * (Nat.log2 (unc.work + 1) + 1)) do
          throw (IO.userError
            s!"{label}: window [{a}, {b}]: {acc.probes} probes, {acc.stores} stores, \
              {acc.steps} steps, {costed.work} expansions, {unc.work} uncached")
        hits := hits + (acc.probes - costed.work)
        -- A repeat visits nothing, but the accounted repeat still pays for its root probe.
        let again := alphaBetaSoftAvlCosted g n p a' b' avl.state x
        unless again.work == 0 && again.state.2.probes == 1 && again.state.2.stores == 0 do
          throw (IO.userError s!"{label}: repeat did {again.work} work with \
            {again.state.2.probes} probes")
  -- The interface wrappers and bounded generations all return the same exact value.
  for c in [0, 1, 2, 5, 100] do
    let bounded := alphaBetaSoftBoundedAvl c g n p ⊥ ⊤ (BoundedAvlTranspositionTable.empty c) x
    unless bounded.value == v && bounded.state.table.size ≤ c &&
        bounded.work ≤ (alphaBetaSoftUncached g n p ⊥ ⊤ x).work do
      throw (IO.userError
        s!"{label}: capacity {c}: {bounded.value}, {bounded.state.table.size} entries, \
          {bounded.work} visits, value {v}")
    if 0 < c then
      let again := alphaBetaSoftBoundedAvl c g n p ⊥ ⊤ bounded.state x
      unless again.work == 0 do
        throw (IO.userError s!"{label}: capacity {c} repeat did {again.work} work")
  for (a, b) in [(45, 55), (0, 10), (90, 100), (40, 60), (0, 100)] do
    let out := aspirationSearch avlTranspositionOps g n p (val a) (val b)
      AvlTranspositionTable.empty x
    unless out.value == v do
      throw (IO.userError s!"{label}: aspiration [{a}, {b}] gave {out.value}, value {v}")
  let deep := iterativeDeepening avlTranspositionOps g p x n AvlTranspositionTable.empty
  unless deep.value == v && deep.work ≤ iterativeUncachedWork g p x n do
    throw (IO.userError
      s!"{label}: iterative deepening {deep.value} in {deep.work}, uncached stages \
        {iterativeUncachedWork g p x n}")
  -- Dropping the whole table after every store is sound, if not useful.
  let dropped := alphaBetaSoftCachedWith
    (avlTranspositionOps.evicting fun _ => AvlTranspositionTable.empty) g n p ⊥ ⊤
      AvlTranspositionTable.empty x
  unless dropped.value == v && dropped.work ≤ (alphaBetaSoftUncached g n p ⊥ ⊤ x).work do
    throw (IO.userError s!"{label}: drop-everything policy gave {dropped.value}")
  unless quiet do
    let costed := alphaBetaSoftAvlCosted g n p ⊥ ⊤ AvlTranspositionTable.empty x
    IO.println s!"{label}: value {v}, {costed.work} expansions, {costed.state.2.probes} probes, \
      {costed.state.2.steps} AVL steps, {hits} hits across the window grid"
  return hits

/-- A diamond: both replies to the root reach `3`, whose successors score `30` and `50`. -/
private meta def diamond : GameGraph ℕ V where
  successors
    | 0 => [1, 2]
    | 1 => [3]
    | 2 => [3]
    | 3 => [4, 5]
    | _ => []
  score
    | 4 => 30
    | 5 => 50
    | _ => 0

/-- A cycle: `1` can go back to `0` or concede the terminal `2`, which scores `70`. -/
private meta def cycle : GameGraph ℕ V where
  successors
    | 0 => [1]
    | 1 => [0, 2]
    | _ => []
  score
    | 2 => 70
    | _ => 10

#eval do
  let fixtures : List (String × GameGraph ℕ V × ℕ × Bool × ℕ) :=
    [("diamond (maximizer)", diamond, 3, true, 0),
      ("diamond (minimizer)", diamond, 3, false, 0),
      ("diamond, depth to spare", diamond, 6, true, 0),
      ("cycle", cycle, 6, true, 0),
      ("cycle (minimizer)", cycle, 7, false, 1),
      ("repeated successors",
        { successors := fun | 0 => [1, 1, 1] | 1 => [2, 3] | _ => [],
          score := fun | 2 => 35 | 3 => 55 | _ => 0 },
        2, true, 0),
      ("terminal root", { successors := fun _ => [], score := fun _ => 42 }, 4, true, 0),
      ("horizon", diamond, 0, true, 0),
      ("wide sharing",
        { successors := fun
            | 0 => [1, 2, 3] | 1 => [4, 5] | 2 => [5, 6] | 3 => [4, 6]
            | 4 => [7, 8] | 5 => [8, 9] | 6 => [7, 9] | _ => [],
          score := fun x => val (x * 13 % 101) },
        3, true, 0)]
  for (label, g, n, p, x) in fixtures do
    let _ ← check label g n p x

-- One expansion can accompany arbitrarily many probes. The warm table knows every successor of the
-- root exactly and doesn't know the root, so the root expands and every successor hits.
#eval do
  for n in [1, 2, 5, 17, 40] do
    let g : GameGraph ℕ V :=
      { successors := fun | 0 => (List.range n).map (· + 1) | _ => [],
        score := fun _ => 50 }
    let mut t : AvlTranspositionTable ℕ V := AvlTranspositionTable.empty
    for x in (List.range n).map (· + 1) do
      t := t.store ⟨0, false, x⟩ ⟨50, 50⟩
    let out := alphaBetaSoftAvlCosted g 1 true ⊥ ⊤ t 0
    unless out.value == 50 && out.work == 1 && out.state.2.probes == n + 1 &&
        out.state.2.stores == 1 && n + 1 ≤ out.state.2.steps do
      throw (IO.userError
        s!"hit-heavy {n}: {out.value}, {out.work} expansions, {out.state.2.probes} probes, \
          {out.state.2.stores} stores, {out.state.2.steps} steps")
  IO.println "hit-heavy: one expansion and n + 1 probes for n answered successors, \
    so expansions alone can't carry the table cost"

-- Direct AVL map checks: out-of-order insertion, replacement in place, sorted inorder keys, and
-- counted-operation caps. That the counted operations return the plain ones is a simp theorem
-- in the library, not something this fixture can improve on.
#eval do
  let keys := (List.range 200).map fun i =>
    (⟨(i * 37) % 11, i % 2 == 0, (i * 73) % 200⟩ : TranspositionKey ℕ)
  let mut t : AvlTranspositionTable ℕ V := AvlTranspositionTable.empty
  for k in keys do
    t := t.store k ⟨10, 90⟩
  let size := t.size
  unless 100 < size && size ≤ 200 do
    throw (IO.userError s!"AVL map: {size} entries after 200 stores")
  for k in keys.take 50 do
    t := t.store k ⟨40, 60⟩
  unless t.size == size do
    throw (IO.userError s!"AVL replacement changed the size from {size} to {t.size}")
  for k in keys.take 50 do
    unless decide (t.lookup k = (⟨40, 60⟩ : TranspositionBounds V)) &&
        avlTranspositionLookupSteps t k ≤ 6 * (Nat.log2 (t.size + 1) + 1) &&
        avlTranspositionStoreSteps t k ⟨1, 2⟩ ≤ avlTranspositionStepBound t.size do
      throw (IO.userError "AVL replacement, lookup, or counted-operation cap")
  let inorderKeys := (AvlTree.inorder t.tree).map Prod.fst
  unless inorderKeys.length == size &&
      decide (inorderKeys.Pairwise (· < ·)) &&
      AvlTree.height t.tree ≤ 2 * Nat.log2 (size + 1) + 1 do
    throw (IO.userError
      s!"AVL shape: {inorderKeys.length} inorder keys, height {AvlTree.height t.tree}")
  -- Depth compares before player, and player before position.
  unless decide ((⟨1, true, 200⟩ : TranspositionKey ℕ) < (⟨2, false, 0⟩ : TranspositionKey ℕ)) &&
      decide ((⟨1, false, 200⟩ : TranspositionKey ℕ) < (⟨1, true, 0⟩ : TranspositionKey ℕ)) &&
      decide ((⟨1, true, 2⟩ : TranspositionKey ℕ) < (⟨1, true, 3⟩ : TranspositionKey ℕ)) do
    throw (IO.userError "lexicographic key order")
  IO.println s!"AVL map: {size} entries at height {AvlTree.height t.tree}, replacement keeps the \
    size, inorder keys stay sorted"

-- Bounded generations count stores, so replacements can clear a generation even though they didn't
-- add entries. Capacity zero holds nothing, and a full generation keeps only its last store.
#eval do
  let k : TranspositionKey ℕ := ⟨1, true, 0⟩
  let q : TranspositionKey ℕ := ⟨1, true, 1⟩
  let t := ((BoundedAvlTranspositionTable.empty 2).store k ⟨10, 90⟩).store k ⟨20, 80⟩
  unless t.table.size == 1 && t.used == 2 do
    throw (IO.userError s!"bounded counter: size {t.table.size}, used {t.used}")
  let t := t.store q ⟨30, 70⟩
  unless t.table.size == 1 && t.used == 1 &&
      decide (t.lookup q = (⟨30, 70⟩ : TranspositionBounds V)) &&
      decide (t.lookup k = (⟨⊥, ⊤⟩ : TranspositionBounds V)) do
    throw (IO.userError "bounded generation didn't clear to its last store")
  let z := (BoundedAvlTranspositionTable.empty 0).store k ⟨10, 90⟩
  unless z.table.size == 0 && decide (z.lookup k = (⟨⊥, ⊤⟩ : TranspositionBounds V)) do
    throw (IO.userError "capacity zero held an entry")
  IO.println "bounded generations: replacements count, clearing keeps the last store, \
    capacity zero stays empty"

/-- A pseudo-random graph on twelve positions, with sharing, cycles, self loops, and repeated
successors arising from the draw rather than from a fixture design. -/
private meta def randGraph (seed : ℕ) : GameGraph ℕ V where
  successors x :=
    if x < 12 then
      let s := (seed * 1103515245 + x * 12345 + 6789) % 2147483648
      if s % 7 == 0 then []
      else (List.range (s / 11 % 3 + 1)).map fun i => (s / (i + 3) + i * 5 + x) % 12
    else []
  score x := val ((seed * 31 + x * 37) % 101)

#eval do
  let mut hits := 0
  for i in [0:80] do
    let g := randGraph (i * 7919 + 1)
    hits := hits + (← check s!"random {i}" g (3 + i % 3) (i % 2 == 0) (i % 12) (quiet := true))
  unless 0 < hits do
    throw (IO.userError "no hits, so the random graphs aren't exercising probes")
  IO.println s!"80 pseudo-random graphs: AVL/list simulation, accounting, bounded generations, \
    aspiration, and iterative deepening, with {hits} hits across the window grids"

/-! Closed checks -/

example {κ α σ : Type} [LinearOrder α] [BoundedOrder α] {ops : TranspositionTableOps κ α σ}
    (hsound : ops.StoreSound) {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (hab : a < b) (hvalid : ops.Valid g s) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftCachedWith ops g n p a b s x).value ∧
      (alphaBetaSoftCachedWith ops g n p a b s x).work ≤
        (alphaBetaSoftUncached g n p a b x).work ∧
      (aspirationSearch ops g n p a b s x).value = graphValue g n p x :=
  ⟨(alphaBetaSoftCachedWith_correct hsound hab hvalid).1,
    alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached hsound hab hvalid,
    (aspirationSearch_correct hsound hab hvalid).1⟩

example (g : GameGraph ℕ V) (n : ℕ) (p : Bool) (a b : V) (x : ℕ) :
    (alphaBetaSoftAvl g n p a b AvlTranspositionTable.empty x).value =
        (alphaBetaSoftCached g n p a b [] x).value ∧
      (alphaBetaSoftAvl g n p a b AvlTranspositionTable.empty x).work =
        (alphaBetaSoftCached g n p a b [] x).work :=
  ⟨(alphaBetaSoftAvl_empty_eq_alphaBetaSoftCached g n p a b x).1,
    (alphaBetaSoftAvl_empty_eq_alphaBetaSoftCached g n p a b x).2.1⟩

example {g : GameGraph ℕ V} {n : ℕ} {p : Bool} {a b : V} {t : AvlTranspositionTable ℕ V} {x : ℕ}
    (hab : a < b) (hvalid : avlTranspositionOps.Valid g t) :
    (alphaBetaSoftAvlCosted g n p a b t x).state.2.steps ≤
      2 * (alphaBetaSoftUncached g n p a b x).work *
        (16 * (Nat.log2 (t.size + (alphaBetaSoftUncached g n p a b x).work + 1) + 1)) :=
  alphaBetaSoftAvlCosted_total hab hvalid

example {C : ℕ} {g : GameGraph ℕ V} {n : ℕ} {p : Bool} {a b : V}
    {t : BoundedAvlTranspositionTable ℕ V C} {x : ℕ} (hab : a < b)
    (hvalid : (boundedAvlTranspositionOps C).Valid g t) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftBoundedAvl C g n p a b t x).value ∧
      (alphaBetaSoftBoundedAvl C g n p a b t x).state.table.size ≤ C :=
  ⟨(alphaBetaSoftBoundedAvl_correct hab hvalid).1,
    (alphaBetaSoftBoundedAvl_correct hab hvalid).2.2.1⟩

example (t : AvlTranspositionTable ℕ V) (k : TranspositionKey ℕ) (b : TranspositionBounds V) :
    avlTranspositionLookupSteps t k ≤ 6 * (Nat.log2 (t.size + 1) + 1) ∧
      avlTranspositionStoreSteps t k b ≤ 16 * (Nat.log2 (t.size + 1) + 1) ∧
      (t.store k b).lookup k = b :=
  ⟨avlTranspositionLookupSteps_le t k, avlTranspositionStoreSteps_le t k b,
    avlTranspositionOps_lookupStore.1 t k b⟩

#print axioms alphaBetaSoftCachedWith_correct
#print axioms alphaBetaSoftCachedWith_sim
#print axioms alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached
#print axioms aspirationSearch_correct
#print axioms iterativeDeepening_correct
#print axioms alphaBetaSoftCosted_steps_le
#print axioms alphaBetaSoftCosted_probes_le_alphaBetaSoftUncached
#print axioms alphaBetaSoftAvl_eq_alphaBetaSoftCached
#print axioms alphaBetaSoftAvlCosted_total
#print axioms alphaBetaSoftBoundedAvl_correct

end Cslib.Algorithms.Lean.AlphaBeta
