/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.FailSoft
public import Mathlib.Order.Fin.Basic

/-!
# Transposition tables for depth-limited game-graph search

Different lines of play often reach one position, and a position can also occur again around a
cycle. `GameGraph` keeps that sharing as data: it gives every position an ordered list of
successors and a score, with no assumption that the successors form a tree. A search still needs a
finite meaning, so `graphTree g n x` unfolds the graph for `n` moves into the `GameTree` of
`CSLibExt.Algorithms.Lean.GameTree.AlphaBeta`, and `graphValue g n p x` is the minimax value of
that unfolding for player `p`. The score serves at the horizon and at a position without
successors. This differs from an empty `GameTree` node, whose minimax value is `⊥` or `⊤`, and the
unfolding therefore turns terminal positions into leaves.

`alphaBetaSoftCached` searches the graph with the fail-soft algorithm of
`CSLibExt.Algorithms.Lean.GameTree.FailSoft`, first consulting a transposition table at every
visit. A key contains the exact remaining depth, the player to move, and the position. An entry
contains a lower and an upper bound rather than one flagged number, so refinement from one side
doesn't discard what a search learned from the other. An exact entry returns at once. A bound that
already settles the caller's window also returns at once; otherwise the bounds narrow the window,
the search runs, and its fail-soft result refines the entry before the next sibling sees the table.

The main results are:

* `alphaBetaSoftCached_fishburn`: from any valid table and any nonempty window, the cached result
  satisfies Fishburn's relation for the depth-limited value. Validity is preserved
  (`TranspositionTable.Valid.alphaBetaSoftCached`), and the full window returns the depth-limited
  value exactly (`alphaBetaSoftCached_bot_top`), the degenerate bounded order included.
* `alphaBetaSoftUncached_value`: without a table, graph search has exactly the fail-soft value of
  the unfolded tree, for every window. The table is the only deviation from the tree search.
* `alphaBetaSoftCached_repeat`: repeating a call with the table it returned does no work, even
  when the first search failed low or high. A narrower repeat is also free.
* `alphaBetaSoftCached_work_le_alphaBetaSoftUncached`: a search from any valid table visits no
  more positions than the uncached search at a nonempty window. The nested-window form comes
  first, since that's what the probe needs when it narrows a window before searching.
* `exists_alphaBetaSoftCached_work_gt_empty`: the tempting warm-against-cold comparison is false.
  One valid entry can turn what a cold search would store exactly into a bound, and the warm
  search then does strictly more work than the cold one, although still no more than no table.

Chapter 27, §27.2.5 explains why a transposition table helps on a graph and how a previous
fail-soft result can narrow a later window. It doesn't define the cached search. The graph model,
the table, the algorithm, and the results in this file are derived here, using
`Fishburn.of_narrowed` and the other window facts from `FailSoft`, for the step the book
argues one side at a time.

## Exact depth, history, and the cost model

Exact-depth keys are forced by the correctness target, not merely convenient. Horizon scores are
part of `graphValue`, so a deeper search computes a different number in general; its entry can't
soundly answer a shallower request in general, however useful that practice is when depth is
only a search budget. The player belongs in the key because nothing says the player to move
is a function of a position. History and symmetries have to live in the position type itself:
if repetition rules depend on the path, or rotations shouldn't count as different positions,
the caller must make the positions that share an entry equal in that type and check that
successors and scores respect the identification.

Work counts position visits that the table doesn't answer, with a terminal position or one at the
horizon counting as one such visit. It therefore isn't the `TimeM` cost of `alphaBetaSoft`, which
charges only leaf evaluations and says nothing about internal traversal. List lookup and update
aren't counted either, so this isn't a running-time model. The table here is deliberately an
association list, without eviction, a size limit, hashing, or stored moves for ordering; a general
table interface and eviction belong in a later file. Validity is semantic and unchecked, so a table
built by hand with false bounds will be believed. The search part is written against an arbitrary
threaded state and invariant where it can be, which is what a later table will reuse.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, §27.2.5)][nipkow2025functional]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u v w w'

/-- Linear-order case analysis, as in `FailSoft`: the probe and scan proofs leave order reasoning
once the induction hypotheses are in context, and `grind` needs these three facts to reach it. -/
local macro "order_grind" : tactic =>
  `(tactic| grind [lt_of_le_of_ne, le_antisymm, lt_trichotomy])

section Graph

variable {κ : Type u} {α : Type v}

/-- **Game graph.** A game graph with positions in a type $\kappa$ and values in a type $\alpha$
gives each position a finite ordered list of successors, the positions reachable in one move, and
a score. Successors may repeat a position reached elsewhere or lead back to an earlier one, so
neither sharing nor cycles need special casing. The score is used both for a position without
successors and for the horizon of a depth-limited search. Derived here.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5)][nipkow2025functional]. -/
structure GameGraph (κ : Type u) (α : Type v) where
  /-- The positions reachable in one move, in the order search visits them. -/
  successors : κ → List κ
  /-- The value of a terminal position, and of any position at the search horizon. -/
  score : κ → α

/-- **Depth-limited unfolding of a game graph.** Unfolding a game graph $g$ for $n$ moves from a
position $x$ gives a game tree: at depth $0$ it's a leaf carrying the score of $x$, and with depth
to spare it's also that leaf when $x$ has no successors, while otherwise it's an inner node whose
children are the unfoldings of the successors of $x$ for one move fewer. A cycle therefore becomes
a finite tree ending in horizon scores. Derived here. -/
def graphTree (g : GameGraph κ α) : ℕ → κ → GameTree α
  | 0, x => .leaf (g.score x)
  | n + 1, x =>
      if g.successors x = [] then .leaf (g.score x)
      else .node ((g.successors x).map (graphTree g n))

/-- **Unfolding at depth zero.** For every game graph $g$ and position $x$, the unfolding of $g$
for $0$ moves from $x$ is a leaf carrying the score of $x$. -/
@[simp] theorem graphTree_zero (g : GameGraph κ α) (x : κ) :
    graphTree g 0 x = .leaf (g.score x) := rfl

/-- **Unfolding a position with successors.** If $x$ has a successor in a game graph $g$, then the
unfolding of $g$ for $n + 1$ moves from $x$ is an inner node whose children are the unfoldings of
the successors of $x$ for $n$ moves. -/
theorem graphTree_succ_of_ne_nil (g : GameGraph κ α) (n : ℕ) {x : κ}
    (h : g.successors x ≠ []) :
    graphTree g (n + 1) x = .node ((g.successors x).map (graphTree g n)) := by
  simp [graphTree, h]

variable [LinearOrder α] [BoundedOrder α]

/-- **Depth-limited value of a game-graph position.** Let values lie in a bounded linear order. The
value of a position $x$ in a game graph $g$, with $n$ moves of depth and player $p$ to move
(`true` for the maximizer), is the minimax value for $p$ of the unfolding of $g$ for $n$ moves
from $x$. This is the correctness target for search throughout. It says nothing about infinite
play or repetition draws, since cycles end in horizon scores. Derived here. -/
def graphValue (g : GameGraph κ α) (n : ℕ) (p : Bool) (x : κ) : α :=
  minimax p (graphTree g n x)

/-- **Value at the horizon.** Let values lie in a bounded linear order. For either player, the
depth-$0$ value of a position in a game graph is its score. -/
theorem graphValue_zero (g : GameGraph κ α) (p : Bool) (x : κ) :
    graphValue g 0 p x = g.score x := by
  simp [graphValue, minimax]

/-- **Value of a terminal position.** Let values lie in a bounded linear order. If a position has
no successors, its value with $n + 1$ moves of depth is its score for either player, rather than
$\bot$ or $\top$ as an empty game-tree node would give. -/
theorem graphValue_succ_of_successors_eq_nil (g : GameGraph κ α) (n : ℕ) (p : Bool) {x : κ}
    (h : g.successors x = []) : graphValue g (n + 1) p x = g.score x := by
  simp [graphValue, graphTree, h, minimax]

/-- **One step of depth-limited evaluation.** Let values lie in a bounded linear order, and let
$x$ have a successor in a game graph $g$. The value of $x$ with $n + 1$ moves of depth and player
$p$ to move is `minimaxList p` of the unfoldings of its successors for $n$ moves: the best of
their values with the other player to move. -/
theorem graphValue_succ_of_ne_nil (g : GameGraph κ α) (n : ℕ) (p : Bool) {x : κ}
    (h : g.successors x ≠ []) :
    graphValue g (n + 1) p x = minimaxList p ((g.successors x).map (graphTree g n)) := by
  simp [graphValue, graphTree_succ_of_ne_nil g n h, minimax]

end Graph

section Table

variable {κ : Type u} {α : Type v} [DecidableEq κ] [LinearOrder α] [BoundedOrder α]

/-- **Exact-depth transposition key.** A key for a transposition table over positions in $\kappa$
records the exact remaining depth, the player to move, and the position. All three matter for a
table reused across calls: the horizon evaluation is part of the depth-limited value, so another
depth is another subproblem in general, and the player to move isn't assumed to be a function of
the position. Derived here. -/
structure TranspositionKey (κ : Type u) where
  /-- The exact remaining depth of the subproblem. -/
  depth : ℕ
  /-- The player to move, `true` for the maximizer. -/
  player : Bool
  /-- The position whose bounds are stored. -/
  position : κ
deriving DecidableEq, Repr

/-- **Stored bounds for one transposition key.** What a table knows about a key is that its
depth-limited value lies between `lo` and `hi`, inclusively. A flagged entry is a special case:
the entry is exact when the bounds agree, it carries only a lower bound when `hi` hasn't moved
down from $\top$, and only an upper bound when `lo` hasn't moved up from $\bot$. Keeping both
sides means a search that refines one doesn't throw the other away. Derived here. -/
structure TranspositionBounds (α : Type v) where
  /-- A lower bound for the depth-limited value. -/
  lo : α
  /-- An upper bound for the depth-limited value. -/
  hi : α
deriving DecidableEq, Repr

/-- **Transposition table.** The table for positions in $\kappa$ and values in $\alpha$ is an
association list of exact-depth keys and stored bounds. Lookup takes the first entry for a key
and update replaces that entry, so a table built from the empty one has at most one entry per key,
although the list type doesn't enforce that for a table built by hand. There's no eviction, size
limit, or hashing, and lookup cost isn't part of the work count. Derived here.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5)][nipkow2025functional]. -/
abbrev TranspositionTable (κ : Type u) (α : Type v) :=
  List (TranspositionKey κ × TranspositionBounds α)

/-- **Looking up a transposition key.** Let values lie in a bounded linear order and positions
have decidable equality. Lookup returns the first bounds stored for the key, and a miss reads as
the vacuous bounds $\langle\bot, \top\rangle$. Hits and misses can therefore share probe logic, and
validity can speak about every key rather than about list membership. -/
def TranspositionTable.lookup : TranspositionTable κ α → TranspositionKey κ →
    TranspositionBounds α
  | [], _ => ⟨⊥, ⊤⟩
  | (k', e) :: c, k => if k' = k then e else TranspositionTable.lookup c k

/-- **Storing transposition bounds.** Updating a table at a key replaces the entry lookup would
have found, and appends the entry at the end when the key wasn't present. Positions need decidable
equality; no equality on game trees is involved. -/
def TranspositionTable.update : TranspositionTable κ α → TranspositionKey κ →
    TranspositionBounds α → TranspositionTable κ α
  | [], k, e => [(k, e)]
  | (k', e') :: c, k, e =>
      if k' = k then (k, e) :: c else (k', e') :: TranspositionTable.update c k e

/-- **Validity of a transposition table.** Let values lie in a bounded linear order. A table is
valid for a game graph when, for every exact-depth key, the bounds lookup returns — the vacuous
bounds of a miss included — bracket that key's depth-limited value. This is a semantic condition
the algorithm doesn't check. The empty table satisfies it, and cached search preserves it. -/
def TranspositionTable.Valid (g : GameGraph κ α) (c : TranspositionTable κ α) : Prop :=
  ∀ k, (c.lookup k).lo ≤ graphValue g k.depth k.player k.position ∧
    graphValue g k.depth k.player k.position ≤ (c.lookup k).hi

/-- **Refining stored bounds with a search result.** Let values lie in a linear order, and let $r$
be a result for the window $[a, b]$. Refinement raises the lower bound to $\max(lo, r)$ when
$a < r$ and lowers the upper bound to $\min(hi, r)$ when $r < b$, leaving the other side alone.
For a result satisfying Fishburn's relation those two tests are exactly right, by
`Fishburn.le_value` and `Fishburn.value_le`: a result strictly inside the window collapses valid
bounds to the value; at a nonempty window, a result outside records a bound on one side.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5)][nipkow2025functional]. -/
def TranspositionBounds.refine (e : TranspositionBounds α) (a b r : α) :
    TranspositionBounds α where
  lo := if a < r then max e.lo r else e.lo
  hi := if r < b then min e.hi r else e.hi

/-- **When stored bounds settle a call.** Bounds in a linear order answer the window $[a, b]$
when they're exact, or when their upper bound is at or below $a$, or when their lower bound is at
or above $b$. In the last two cases the caller asked for less than the table already knows, since
a valid bound past an end of a nonempty window settles Fishburn's relation for that window. -/
def TranspositionBounds.answers (e : TranspositionBounds α) (a b : α) : Prop :=
  e.lo = e.hi ∨ e.hi ≤ a ∨ b ≤ e.lo

/-- Whether bounds answer a window is decidable, since a linear order decides all three
clauses. -/
instance instDecidableTranspositionBoundsAnswers (e : TranspositionBounds α) (a b : α) :
    Decidable (e.answers a b) := by
  unfold TranspositionBounds.answers; infer_instance

omit [BoundedOrder α] in
/-- **Bounds that answer a window answer a narrower one.** Let bounds in a linear order answer
$[a, b]$, and let $a \le a'$ and $b' \le b$. Then they answer $[a', b']$ too: an exact entry has no
window to check, and a bound past an end of the wide window is past that end of the narrow one. -/
theorem TranspositionBounds.answers_of_le_of_le {e : TranspositionBounds α} {a b a' b' : α}
    (h : e.answers a b) (ha : a ≤ a') (hb : b' ≤ b) : e.answers a' b' := by
  unfold TranspositionBounds.answers at *; order_grind

/-- **Lookup after update at the same key.** For positions with decidable equality and values in a
bounded linear order, looking up a key in a table just updated at that key returns the bounds that
were stored. -/
theorem TranspositionTable.lookup_update_self (c : TranspositionTable κ α)
    (k : TranspositionKey κ) (e : TranspositionBounds α) : (c.update k e).lookup k = e := by
  induction c with
  | nil => simp [TranspositionTable.update, TranspositionTable.lookup]
  | cons hd c ih =>
      obtain ⟨k', e'⟩ := hd
      by_cases h : k' = k
      · simp [TranspositionTable.update, TranspositionTable.lookup, h]
      · simp [TranspositionTable.update, TranspositionTable.lookup, h, ih]

/-- **Lookup after update at another key.** For positions with decidable equality and values in a
bounded linear order, updating a table at one key doesn't change what lookup returns for a
different key. -/
theorem TranspositionTable.lookup_update_of_ne (c : TranspositionTable κ α)
    {k k' : TranspositionKey κ} (h : k' ≠ k) (e : TranspositionBounds α) :
    (c.update k e).lookup k' = c.lookup k' := by
  induction c with
  | nil => simp [TranspositionTable.update, TranspositionTable.lookup, Ne.symm h]
  | cons hd c ih =>
      obtain ⟨k'', e'⟩ := hd
      by_cases h₁ : k'' = k
      · subst h₁; simp [TranspositionTable.update, TranspositionTable.lookup, Ne.symm h]
      · by_cases h₂ : k'' = k'
        · subst h₂; simp [TranspositionTable.update, TranspositionTable.lookup, h]
        · simp [TranspositionTable.update, TranspositionTable.lookup, h₁, h₂, ih]

/-- **Storing valid bounds keeps a table valid.** Let values lie in a bounded linear order. If a
table is valid for a game graph and the bounds being stored at a key bracket that key's
depth-limited value, then the updated table is still valid. -/
theorem TranspositionTable.Valid.update {g : GameGraph κ α} {c : TranspositionTable κ α}
    (h : c.Valid g) {k : TranspositionKey κ} {e : TranspositionBounds α}
    (hk : e.lo ≤ graphValue g k.depth k.player k.position ∧
      graphValue g k.depth k.player k.position ≤ e.hi) :
    (c.update k e).Valid g := by
  intro k'
  by_cases hkk : k' = k
  · subst hkk; rwa [TranspositionTable.lookup_update_self]
  · rw [TranspositionTable.lookup_update_of_ne c hkk]; exact h k'

/-- **The empty table is valid.** For every game graph with values in a bounded linear order, the
empty transposition table is valid, since every lookup gives the vacuous bounds. -/
theorem TranspositionTable.Valid.empty (g : GameGraph κ α) :
    TranspositionTable.Valid g ([] : TranspositionTable κ α) := by
  intro k; simp [TranspositionTable.lookup]

omit [BoundedOrder α] in
/-- **Refinement answers the caller's window.** Let $a < b$ in a linear order, let bounds bracket
a value $v$, and let $r$ satisfy Fishburn's relation for $v$ and the window those bounds narrow
$[a, b]$ to. The refined bounds then answer $[a, b]$ itself: either the result landed inside and
the entry is exact now, or it failed low or high by enough that the same call wouldn't need to
search again. This is what makes a repeated call free, and it's where a pair of bounds earns its
keep, since the entry keeps the old bound on the side the search didn't improve. -/
theorem TranspositionBounds.refine_answers {a b v r : α} {e : TranspositionBounds α}
    (hab : a < b) (hlo : e.lo ≤ v) (hhi : v ≤ e.hi)
    (hf : Fishburn (max a e.lo) (min b e.hi) v r) :
    (e.refine (max a e.lo) (min b e.hi) r).answers a b := by
  unfold TranspositionBounds.answers TranspositionBounds.refine Fishburn at *
  simp only at *
  order_grind

end Table

section Search

variable {κ : Type u} {α : Type v} {σ : Type w} [DecidableEq κ] [LinearOrder α]
  [BoundedOrder α]

/-- **Outcome of a game-graph search.** A search of a graph returns a fail-soft value, the state
threaded through it — a transposition table for the cached search, `Unit` for the uncached one —
and a work count. Work counts position visits the table didn't answer, a terminal position or one
at the horizon included. It doesn't count lookup or update. Derived here. -/
structure GraphSearchOutcome (α : Type v) (σ : Type w) where
  /-- The fail-soft value the search returned. -/
  value : α
  /-- The state after the search, which the next sibling or call receives. -/
  state : σ
  /-- How many position visits the table didn't answer. -/
  work : ℕ
deriving DecidableEq, Repr

/-! The scan and the expansion below are `alphaBetaSoftList` and its caller with three changes,
none of them algorithmic. Children are positions rather than subtrees, the child search is a
parameter, and a state flows from each child to the next alongside the work count. Taking the child
search as a parameter is what lets one traversal serve the cached search, the uncached baseline,
and the recursion on depth, and it's what a later table interface will reuse. The accumulator, the
window passed to a child, and the cutoff test are exactly the fail-soft ones. -/

/-- **Fail-soft scan of graph successors.** Given player $p$ to move, a child search taking a
position, a window, and a state, a window $[a, b]$, an accumulator $m$ holding the best value seen
so far, successors to visit in order, and a state, the scan runs the child search on the successors
in order. The maximizer searches each successor with window $[\max(m, a), b]$, replaces $m$ by
$\max(m, v)$, where $v$ is the returned value, and stops as soon as $b \le m$; the minimizer
searches with $[a, \min(m, b)]$, replaces $m$ by $\min(m, v)$, and stops as soon as $m \le a$.
Either way an exhausted scan returns the accumulator itself, $m$ for an empty list. The state from
one successor goes to the next, so later siblings see everything earlier ones learned, and the work
is the total work of the successors visited. -/
def alphaBetaSoftGraphList :
    Bool → (κ → α → α → σ → GraphSearchOutcome α σ) → α → α → α → List κ → σ →
      GraphSearchOutcome α σ
  | _, _, _, _, m, [], s => ⟨m, s, 0⟩
  | true, child, a, b, m, q :: qs, s =>
      let out := child q (max m a) b s
      let m' := max m out.value
      if b ≤ m' then ⟨m', out.state, out.work⟩
      else
        let rest := alphaBetaSoftGraphList true child a b m' qs out.state
        ⟨rest.value, rest.state, out.work + rest.work⟩
  | false, child, a, b, m, q :: qs, s =>
      let out := child q a (min m b) s
      let m' := min m out.value
      if m' ≤ a then ⟨m', out.state, out.work⟩
      else
        let rest := alphaBetaSoftGraphList false child a b m' qs out.state
        ⟨rest.value, rest.state, out.work + rest.work⟩

/-- **Expanding one game-graph position.** With depth to spare, a position without successors
scores at once, and any other position runs the fail-soft scan of its successors with the other
player to move, starting the accumulator at $\bot$ for the maximizer and at $\top$ for the
minimizer. The child search takes the player as well as the position, window, and state. Expanding
charges one unit for the position itself, on top of whatever its successors cost. -/
def graphExpand (g : GameGraph κ α)
    (child : Bool → κ → α → α → σ → GraphSearchOutcome α σ)
    (p : Bool) (a b : α) (s : σ) (x : κ) : GraphSearchOutcome α σ :=
  if g.successors x = [] then ⟨g.score x, s, 1⟩
  else
    match p with
    | true =>
        let out := alphaBetaSoftGraphList true (child false) a b ⊥ (g.successors x) s
        ⟨out.value, out.state, out.work + 1⟩
    | false =>
        let out := alphaBetaSoftGraphList false (child true) a b ⊤ (g.successors x) s
        ⟨out.value, out.state, out.work + 1⟩

/-- **The transposition-table probe around one visit.** Let values lie in a bounded linear order.
Given an exact-depth key, a window $[a, b]$, a table, and a raw search taking a window and a table,
the probe first looks the key up. Exact bounds return their value at no work, an upper bound at or
below $a$ returns that bound, and a lower bound at or above $b$ returns that bound, with the table
untouched in each case. Otherwise the raw search runs on the narrowed window
$[\max(a, lo), \min(b, hi)]$, and its result refines the bounds that were found before the updated
table goes back to the caller. Keeping the probe apart from the recursion makes the window reasoning
one lemma about Fishburn's relation. Derived here.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5)][nipkow2025functional]. -/
def withTranspositionTable (k : TranspositionKey κ) (a b : α)
    (c : TranspositionTable κ α)
    (raw : α → α → TranspositionTable κ α →
      GraphSearchOutcome α (TranspositionTable κ α)) :
    GraphSearchOutcome α (TranspositionTable κ α) :=
  let e := c.lookup k
  if e.lo = e.hi then ⟨e.lo, c, 0⟩
  else if e.hi ≤ a then ⟨e.hi, c, 0⟩
  else if b ≤ e.lo then ⟨e.lo, c, 0⟩
  else
    let a' := max a e.lo
    let b' := min b e.hi
    let out := raw a' b' c
    ⟨out.value, out.state.update k (e.refine a' b' out.value), out.work⟩

/-- **Depth-limited fail-soft search with a transposition table.** Let positions have decidable
equality and values lie in a bounded linear order. At every position the table gets first say,
through the probe at that visit's exact-depth key; what the table can't answer is scored at the
horizon or expanded fail-soft with whatever window the stored bounds left, and the result goes
back into the table before the caller moves on. Children therefore see everything their earlier
siblings learned, which is the whole point in a graph: a position reached again, by a transposition
or around a cycle at the same remaining depth, can be answered or narrowed by the first visit.
Cycles terminate because the depth runs out, not because the table detects them. Derived here.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5)][nipkow2025functional]. -/
def alphaBetaSoftCached (g : GameGraph κ α) :
    ℕ → Bool → α → α → TranspositionTable κ α → κ →
      GraphSearchOutcome α (TranspositionTable κ α)
  | 0, p, a, b, c, x =>
      withTranspositionTable ⟨0, p, x⟩ a b c fun _ _ c' => ⟨g.score x, c', 1⟩
  | n + 1, p, a, b, c, x =>
      withTranspositionTable ⟨n + 1, p, x⟩ a b c fun a' b' c' =>
        graphExpand g (fun p' q y z s => alphaBetaSoftCached g n p' y z s q) p a' b' c' x

/-- **Depth-limited fail-soft search without a table.** This is the baseline for the work
comparison: the same expansion and the same fail-soft scan as the cached search, with `Unit` for a
state and no probe, so every visit to a position counts as work however often that position has
been reached before. Its value is exactly the fail-soft value of the unfolded tree
(`alphaBetaSoftUncached_value`), so the comparison isn't against an unverified program. -/
def alphaBetaSoftUncached (g : GameGraph κ α) :
    ℕ → Bool → α → α → κ → GraphSearchOutcome α Unit
  | 0, _, _, _, x => ⟨g.score x, (), 1⟩
  | n + 1, p, a, b, x =>
      graphExpand g (fun p' q y z _ => alphaBetaSoftUncached g n p' y z q) p a b () x

end Search

section Correctness

variable {κ : Type u} {α : Type v} {σ : Type w} [DecidableEq κ] [LinearOrder α]
  [BoundedOrder α]

/-! The list proofs take what they need to know about a child as a hypothesis, and that hypothesis
also mentions an arbitrary invariant `P` on the threaded state — table validity in the application,
and whatever a later table needs in its turn. The abstraction keeps the scan ignorant of what the
state means. Once the first child's fact, the rest of the list's fact, and the accumulator bound are
in context, what's left is the fail-soft argument of `FailSoft`, with the unfolding standing where
a subtree stood. -/

omit [DecidableEq κ] [BoundedOrder α] in
/-- **The maximizer's graph scan never goes below its accumulator.** For every child search into an
arbitrary state, all values $a$ and $b$ in a linear order, every list of successors, accumulator
$m$, and state, the value returned by the maximizer's fail-soft scan is at least $m$, with no
assumption on the window or on what the child search does. -/
theorem le_alphaBetaSoftGraphList_true
    (child : κ → α → α → σ → GraphSearchOutcome α σ) (a b : α) (qs : List κ) :
    ∀ {m : α} {s : σ}, m ≤ (alphaBetaSoftGraphList true child a b m qs s).value := by
  induction qs with
  | nil => intro m s; simp [alphaBetaSoftGraphList]
  | cons q qs ih =>
      intro m s
      simp only [alphaBetaSoftGraphList]
      split_ifs
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans ih

omit [DecidableEq κ] [BoundedOrder α] in
/-- **The minimizer's graph scan never goes above its accumulator.** For every child search into an
arbitrary state, all values $a$ and $b$ in a linear order, every list of successors, accumulator
$m$, and state, the value returned by the minimizer's fail-soft scan is at most $m$, with no
assumption on the window or on what the child search does. -/
theorem alphaBetaSoftGraphList_false_le
    (child : κ → α → α → σ → GraphSearchOutcome α σ) (a b : α) (qs : List κ) :
    ∀ {m : α} {s : σ}, (alphaBetaSoftGraphList false child a b m qs s).value ≤ m := by
  induction qs with
  | nil => intro m s; simp [alphaBetaSoftGraphList]
  | cons q qs ih =>
      intro m s
      simp only [alphaBetaSoftGraphList]
      split_ifs
      · exact min_le_left _ _
      · exact ih.trans (min_le_left _ _)

omit [DecidableEq κ] in
/-- **Correctness of the maximizer's graph scan.** Let values lie in a bounded linear order, let
$P$ be an invariant on an arbitrary state, let $t$ assign a game tree to each position, and suppose
the child search satisfies Fishburn's relation for `minimax false (t q)` and preserves $P$, for
every successor $q$ in a list, every nonempty window, and every state satisfying $P$. If
$\max(m, a) < b$ and the starting state satisfies $P$, then the maximizer's fail-soft scan of the
list, with window $[a, b]$ and accumulator $m$, satisfies Fishburn's relation for
`minimaxList true (qs.map t)` and the window $[\max(m, a), b]$, and its final state satisfies $P$.
The state hypothesis is the only addition to `alphaBetaSoftList_true_fishburn`; the cutoff argument
is that theorem's. -/
theorem alphaBetaSoftGraphList_true_fishburn {P : σ → Prop}
    {child : κ → α → α → σ → GraphSearchOutcome α σ} {t : κ → GameTree α} (qs : List κ)
    (h : ∀ q ∈ qs, ∀ {a b : α} {s : σ}, a < b → P s →
      Fishburn a b (minimax false (t q)) (child q a b s).value ∧ P (child q a b s).state) :
    ∀ {a b m : α} {s : σ}, max m a < b → P s →
      Fishburn (max m a) b (minimaxList true (qs.map t))
          (alphaBetaSoftGraphList true child a b m qs s).value ∧
        P (alphaBetaSoftGraphList true child a b m qs s).state := by
  induction qs with
  | nil =>
      intro a b m s hab hs
      refine ⟨?_, hs⟩
      simp only [alphaBetaSoftGraphList, minimaxList, List.map_nil]
      unfold Fishburn; order_grind
  | cons q qs ih =>
      intro a b m s hab hs
      have ht := h q (by simp) hab hs
      by_cases hstop : b ≤ max m (child q (max m a) b s).value
      · have htf := ht.1
        simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte, List.map_cons, minimaxList]
        exact ⟨by unfold Fishburn at *; order_grind, ht.2⟩
      · have hts := ih (fun u hu => h u (List.mem_cons_of_mem q hu))
          (a := a) (b := b) (m := max m (child q (max m a) b s).value)
          (s := (child q (max m a) b s).state) (by order_grind) ht.2
        have hge := le_alphaBetaSoftGraphList_true child a b qs
          (m := max m (child q (max m a) b s).value) (s := (child q (max m a) b s).state)
        have htf := ht.1
        have htsf := hts.1
        simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte, List.map_cons, minimaxList]
        exact ⟨by unfold Fishburn at *; order_grind, hts.2⟩

omit [DecidableEq κ] in
/-- **Correctness of the minimizer's graph scan.** Let values lie in a bounded linear order, let
$P$ be an invariant on an arbitrary state, let $t$ assign a game tree to each position, and suppose
the child search satisfies Fishburn's relation for `minimax true (t q)` and preserves $P$, for
every successor $q$ in a list, every nonempty window, and every state satisfying $P$. If
$a < \min(m, b)$ and the starting state satisfies $P$, then the minimizer's fail-soft scan satisfies
Fishburn's relation for `minimaxList false (qs.map t)` and the window $[a, \min(m, b)]$, and its
final state satisfies $P$. -/
theorem alphaBetaSoftGraphList_false_fishburn {P : σ → Prop}
    {child : κ → α → α → σ → GraphSearchOutcome α σ} {t : κ → GameTree α} (qs : List κ)
    (h : ∀ q ∈ qs, ∀ {a b : α} {s : σ}, a < b → P s →
      Fishburn a b (minimax true (t q)) (child q a b s).value ∧ P (child q a b s).state) :
    ∀ {a b m : α} {s : σ}, a < min m b → P s →
      Fishburn a (min m b) (minimaxList false (qs.map t))
          (alphaBetaSoftGraphList false child a b m qs s).value ∧
        P (alphaBetaSoftGraphList false child a b m qs s).state := by
  induction qs with
  | nil =>
      intro a b m s hab hs
      refine ⟨?_, hs⟩
      simp only [alphaBetaSoftGraphList, minimaxList, List.map_nil]
      unfold Fishburn; order_grind
  | cons q qs ih =>
      intro a b m s hab hs
      have ht := h q (by simp) hab hs
      by_cases hstop : min m (child q a (min m b) s).value ≤ a
      · have htf := ht.1
        simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte, List.map_cons, minimaxList]
        exact ⟨by unfold Fishburn at *; order_grind, ht.2⟩
      · have hts := ih (fun u hu => h u (List.mem_cons_of_mem q hu))
          (a := a) (b := b) (m := min m (child q a (min m b) s).value)
          (s := (child q a (min m b) s).state) (by order_grind) ht.2
        have hle := alphaBetaSoftGraphList_false_le child a b qs
          (m := min m (child q a (min m b) s).value) (s := (child q a (min m b) s).state)
        have htf := ht.1
        have htsf := hts.1
        simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte, List.map_cons, minimaxList]
        exact ⟨by unfold Fishburn at *; order_grind, hts.2⟩

omit [DecidableEq κ] in
/-- **Correctness of one expansion.** Let values lie in a bounded linear order and $P$ be an
invariant on an arbitrary state. Suppose a child search satisfies Fishburn's relation for the
depth-$n$ value of every position, for either player and every nonempty window, and preserves $P$.
Then expanding a position with that child search satisfies Fishburn's relation for its
depth-$(n+1)$ value and preserves $P$. A terminal position is a leaf of the unfolding, so there's
nothing to prove there beyond the score being exact. -/
theorem graphExpand_fishburn {P : σ → Prop} {g : GameGraph κ α} {n : ℕ}
    {child : Bool → κ → α → α → σ → GraphSearchOutcome α σ}
    (h : ∀ (p : Bool) (q : κ) {a b : α} {s : σ}, a < b → P s →
      Fishburn a b (graphValue g n p q) (child p q a b s).value ∧ P (child p q a b s).state)
    {p : Bool} {a b : α} {s : σ} {x : κ} (hab : a < b) (hs : P s) :
    Fishburn a b (graphValue g (n + 1) p x) (graphExpand g child p a b s x).value ∧
      P (graphExpand g child p a b s x).state := by
  by_cases hsucc : g.successors x = []
  · rw [graphValue_succ_of_successors_eq_nil g n p hsucc]
    simp [graphExpand, hsucc, hs, Fishburn.refl]
  · cases p
    · rw [graphValue_succ_of_ne_nil g n false hsucc]
      have hlist := alphaBetaSoftGraphList_false_fishburn (g.successors x)
        (fun q _ => h true q) (m := (⊤ : α)) (by simpa using hab) hs
      simpa [graphExpand, hsucc] using hlist
    · rw [graphValue_succ_of_ne_nil g n true hsucc]
      have hlist := alphaBetaSoftGraphList_true_fishburn (g.successors x)
        (fun q _ => h false q) (m := (⊥ : α)) (by simpa using hab) hs
      simpa [graphExpand, hsucc] using hlist

omit [DecidableEq κ] [BoundedOrder α] in
private theorem fishburn_of_upper_le {a b v u : α} (hab : a < b) (hv : v ≤ u)
    (h : u ≤ a) : Fishburn a b v u := by
  unfold Fishburn; order_grind

omit [DecidableEq κ] [BoundedOrder α] in
private theorem fishburn_of_le_lower {a b v l : α} (hab : a < b) (hv : l ≤ v)
    (h : b ≤ l) : Fishburn a b v l := by
  unfold Fishburn; order_grind

omit [DecidableEq κ] [BoundedOrder α] in
private theorem narrowed_lt {a b v : α} {e : TranspositionBounds α} (hab : a < b)
    (hlo : e.lo ≤ v) (hhi : v ≤ e.hi) (hne : e.lo ≠ e.hi)
    (h₁ : ¬ e.hi ≤ a) (h₂ : ¬ b ≤ e.lo) : max a e.lo < min b e.hi := by
  order_grind

omit [DecidableEq κ] [BoundedOrder α] in
private theorem TranspositionBounds.refine_valid {a b v r : α} {e : TranspositionBounds α}
    (hlo : e.lo ≤ v) (hhi : v ≤ e.hi) (hf : Fishburn a b v r) :
    (e.refine a b r).lo ≤ v ∧ v ≤ (e.refine a b r).hi := by
  have h₁ := hf.le_value
  have h₂ := hf.value_le
  unfold TranspositionBounds.refine
  simp only
  split_ifs <;> constructor <;> order_grind

/-- **Correctness of the transposition-table probe.** This is the heart of the file, and it's
deliberately ignorant of alpha-beta recursion. Given any raw search that satisfies Fishburn's
relation for a key's depth-limited value at every nonempty window and preserves validity, wrapping
it in the probe at a nonempty window still satisfies Fishburn's relation for the caller's original
window, still preserves validity, and leaves bounds that answer that same window next time. The
early returns are sound because a valid bound past an end of the window is itself a Fishburn answer
for it; the searching case is `Fishburn.of_narrowed` together with refinement. The raw search may
update the table freely in between. Its descendants have strictly less depth in the real algorithm,
so they can't even name this key, but the statement doesn't need that fact, since the refined bounds
overwrite the key with valid ones regardless. -/
theorem withTranspositionTable_spec {g : GameGraph κ α}
    {k : TranspositionKey κ} {a b : α} {c : TranspositionTable κ α}
    {raw : α → α → TranspositionTable κ α →
      GraphSearchOutcome α (TranspositionTable κ α)}
    (hab : a < b) (hvalid : c.Valid g)
    (hraw : ∀ {a b : α} {c : TranspositionTable κ α}, a < b → c.Valid g →
      Fishburn a b (graphValue g k.depth k.player k.position) (raw a b c).value ∧
        (raw a b c).state.Valid g) :
    Fishburn a b (graphValue g k.depth k.player k.position)
        (withTranspositionTable k a b c raw).value ∧
      (withTranspositionTable k a b c raw).state.Valid g ∧
      ((withTranspositionTable k a b c raw).state.lookup k).answers a b := by
  have hk := hvalid k
  by_cases hexact : (c.lookup k).lo = (c.lookup k).hi
  · have hv : (c.lookup k).hi = graphValue g k.depth k.player k.position := by order_grind
    simp only [withTranspositionTable, hexact, ↓reduceIte]
    exact ⟨by rw [hv]; exact Fishburn.refl, hvalid,
      by unfold TranspositionBounds.answers; exact Or.inl hexact⟩
  · by_cases hhi : (c.lookup k).hi ≤ a
    · simp only [withTranspositionTable, hexact, hhi, ↓reduceIte]
      exact ⟨fishburn_of_upper_le hab hk.2 hhi, hvalid,
        by unfold TranspositionBounds.answers; exact Or.inr (Or.inl hhi)⟩
    · by_cases hlo : b ≤ (c.lookup k).lo
      · simp only [withTranspositionTable, hexact, hhi, hlo, ↓reduceIte]
        exact ⟨fishburn_of_le_lower hab hk.1 hlo, hvalid,
          by unfold TranspositionBounds.answers; exact Or.inr (Or.inr hlo)⟩
      · have hlt := narrowed_lt hab hk.1 hk.2 hexact hhi hlo
        have hr := hraw hlt hvalid
        simp only [withTranspositionTable, hexact, hhi, hlo, ↓reduceIte]
        refine ⟨Fishburn.of_narrowed hk.1 hk.2 hr.1,
          hr.2.update (TranspositionBounds.refine_valid hk.1 hk.2 hr.1), ?_⟩
        rw [TranspositionTable.lookup_update_self]
        exact TranspositionBounds.refine_answers hab hk.1 hk.2 hr.1

private theorem alphaBetaSoftCached_spec (g : GameGraph κ α) (n : ℕ) :
    ∀ {p : Bool} {a b : α} {c : TranspositionTable κ α} {x : κ},
      a < b → c.Valid g →
        Fishburn a b (graphValue g n p x) (alphaBetaSoftCached g n p a b c x).value ∧
          (alphaBetaSoftCached g n p a b c x).state.Valid g ∧
          ((alphaBetaSoftCached g n p a b c x).state.lookup ⟨n, p, x⟩).answers a b := by
  induction n with
  | zero =>
      intro p a b c x hab hvalid
      apply withTranspositionTable_spec hab hvalid
      intro y z c' _ hvalid'
      simp [graphValue_zero, Fishburn.refl, hvalid']
  | succ n ih =>
      intro p a b c x hab hvalid
      apply withTranspositionTable_spec hab hvalid
      intro y z c' hxy hvalid'
      refine graphExpand_fishburn ?_ hxy hvalid'
      intro p' q y z s h₁ h₂
      exact ⟨(ih h₁ h₂).1, (ih h₁ h₂).2.1⟩

/-- **Cached search is correct in Fishburn's sense.** Let values lie in a bounded linear order,
let a table be valid for a game graph, and let $a < b$. The value cached fail-soft search returns
for a position, with any depth, either player to move, and window $[a, b]$, satisfies Fishburn's
relation for the depth-limited value: it's exact strictly inside the window, an upper bound at or
below $a$, and a lower bound at or above $b$. Exact hits, bound hits, and narrowed searches are all
covered, because the probe handles them before the recursion ever sees a window. Derived here. -/
theorem alphaBetaSoftCached_fishburn {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b : α} {c : TranspositionTable κ α} {x : κ}
    (hab : a < b) (hvalid : c.Valid g) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftCached g n p a b c x).value :=
  (alphaBetaSoftCached_spec g n hab hvalid).1

/-- **Cached search preserves validity.** Let values lie in a bounded linear order and let $a < b$.
A cached fail-soft search that starts from a table valid for the graph returns a table valid for
the graph, which is what licenses threading it into the next sibling or the next top-level call.
Derived here. -/
theorem TranspositionTable.Valid.alphaBetaSoftCached {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b : α} {c : TranspositionTable κ α} {x : κ}
    (hab : a < b) (hvalid : c.Valid g) :
    (alphaBetaSoftCached g n p a b c x).state.Valid g :=
  (alphaBetaSoftCached_spec g n hab hvalid).2.1

/-- **A search leaves its own key answering its window.** Let values lie in a bounded linear order,
let the starting table be valid, and let $a < b$. The bounds the returned table holds for the exact
depth, player, and position that were searched answer $[a, b]$, whether that visit searched or the
table answered it. Derived here. -/
theorem alphaBetaSoftCached_answers {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b : α} {c : TranspositionTable κ α} {x : κ}
    (hab : a < b) (hvalid : c.Valid g) :
    ((alphaBetaSoftCached g n p a b c x).state.lookup ⟨n, p, x⟩).answers a b :=
  (alphaBetaSoftCached_spec g n hab hvalid).2.2

end Correctness

section Uncached

variable {κ : Type u} {α : Type v} {σ : Type w} [DecidableEq κ] [LinearOrder α]
  [BoundedOrder α]

/-! The baseline needs no correctness proof of its own, because it isn't a new algorithm. Its value
is exactly `alphaBetaSoft` on the unfolding, for every window, the crossed and single-point ones
included. Correctness and exactness below are therefore the `FailSoft` theorems read through that
identification. The cached search can't be handled this way, since what a hit returns depends on
the table's history, which is why the scan proofs above carry a state invariant. -/

omit [DecidableEq κ] in
private theorem alphaBetaSoftGraphList_true_value
    {child : κ → α → α → σ → GraphSearchOutcome α σ} {t : κ → GameTree α} (qs : List κ)
    (h : ∀ q a b s, (child q a b s).value = (alphaBetaSoft false a b (t q)).ret) :
    ∀ {a b m : α} {s : σ},
      (alphaBetaSoftGraphList true child a b m qs s).value =
        (alphaBetaSoftList true a b m (qs.map t)).ret := by
  induction qs with
  | nil => intro a b m s; simp [alphaBetaSoftGraphList, alphaBetaSoftList]
  | cons q qs ih =>
      intro a b m s
      simp only [List.map_cons, alphaBetaSoftGraphList, alphaBetaSoftList, TimeM.ret_bind, h q]
      split_ifs
      · rfl
      · exact ih

omit [DecidableEq κ] in
private theorem alphaBetaSoftGraphList_false_value
    {child : κ → α → α → σ → GraphSearchOutcome α σ} {t : κ → GameTree α} (qs : List κ)
    (h : ∀ q a b s, (child q a b s).value = (alphaBetaSoft true a b (t q)).ret) :
    ∀ {a b m : α} {s : σ},
      (alphaBetaSoftGraphList false child a b m qs s).value =
        (alphaBetaSoftList false a b m (qs.map t)).ret := by
  induction qs with
  | nil => intro a b m s; simp [alphaBetaSoftGraphList, alphaBetaSoftList]
  | cons q qs ih =>
      intro a b m s
      simp only [List.map_cons, alphaBetaSoftGraphList, alphaBetaSoftList, TimeM.ret_bind, h q]
      split_ifs
      · rfl
      · exact ih

omit [DecidableEq κ] in
/-- **Uncached graph search is fail-soft search of the unfolding.** Let values lie in a bounded
linear order. For every game graph, depth, player, window $[a, b]$, and position, the value of the
uncached graph search equals `(alphaBetaSoft p a b (graphTree g n x)).ret`, value for value and with
no assumption on the window. Sharing and cycles make no difference without a table, since the
search simply walks the unfolding. Derived here. -/
theorem alphaBetaSoftUncached_value (g : GameGraph κ α) (n : ℕ) (p : Bool) (a b : α) (x : κ) :
    (alphaBetaSoftUncached g n p a b x).value = (alphaBetaSoft p a b (graphTree g n x)).ret := by
  induction n generalizing p a b x with
  | zero => simp [alphaBetaSoftUncached, graphTree, alphaBetaSoft]
  | succ n ih =>
      by_cases hsucc : g.successors x = []
      · simp [alphaBetaSoftUncached, graphExpand, hsucc, graphTree, alphaBetaSoft]
      · cases p
        · simp only [alphaBetaSoftUncached, graphExpand, hsucc, ↓reduceIte, graphTree,
            alphaBetaSoft]
          exact alphaBetaSoftGraphList_false_value (g.successors x) fun q y z _ => ih true y z q
        · simp only [alphaBetaSoftUncached, graphExpand, hsucc, ↓reduceIte, graphTree,
            alphaBetaSoft]
          exact alphaBetaSoftGraphList_true_value (g.successors x) fun q y z _ => ih false y z q

omit [DecidableEq κ] in
/-- **Uncached graph search is correct in Fishburn's sense.** Let values lie in a bounded linear
order and let $a < b$. The uncached search of any position, with any depth and either player to
move, satisfies Fishburn's relation for the depth-limited value and the window $[a, b]$. This is
Theorem 27.2 of the source, in the form `alphaBetaSoft_fishburn` gives it, read through the
unfolding.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.4, Theorem 27.2)][nipkow2025functional]. -/
theorem alphaBetaSoftUncached_fishburn {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {x : κ} (hab : a < b) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftUncached g n p a b x).value := by
  rw [alphaBetaSoftUncached_value]
  exact alphaBetaSoft_fishburn p (graphTree g n x) hab

omit [DecidableEq κ] in
/-- **Uncached graph search is exact for a value in the closed window.** Let values lie in a
bounded linear order. If $a$ is at or below a position's depth-limited value and that value is at
or below $b$, then the uncached search with window $[a, b]$ returns the value exactly, a
single-point window included. The cached statement here asks for a nonempty window, because
the probe's correctness is stated for $a < b$. -/
theorem alphaBetaSoftUncached_exact {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {x : κ}
    (ha : a ≤ graphValue g n p x) (hb : graphValue g n p x ≤ b) :
    (alphaBetaSoftUncached g n p a b x).value = graphValue g n p x := by
  rw [alphaBetaSoftUncached_value]
  exact alphaBetaSoft_exact ha hb

omit [DecidableEq κ] in
/-- **Uncached graph search with the full window.** Let values lie in a bounded linear order. For
every depth, player, and position, the uncached search with window $[\bot, \top]$ returns the
depth-limited value exactly, the degenerate order with $\bot = \top$ included. -/
theorem alphaBetaSoftUncached_bot_top {g : GameGraph κ α} {n : ℕ} {p : Bool} {x : κ} :
    (alphaBetaSoftUncached g n p ⊥ ⊤ x).value = graphValue g n p x :=
  alphaBetaSoftUncached_exact bot_le le_top

omit [DecidableEq κ] in
private theorem eq_of_not_bot_lt_top (h : ¬ (⊥ : α) < ⊤) (x y : α) : x = y := by
  have h₁ : (⊥ : α) ≤ x := bot_le
  have h₂ : x ≤ (⊤ : α) := le_top
  have h₃ : (⊥ : α) ≤ y := bot_le
  have h₄ : y ≤ (⊤ : α) := le_top
  have h₅ : (⊥ : α) ≤ ⊤ := bot_le
  order_grind

/-- **Cached search is exact for a value in the closed window.** Let values lie in a bounded
linear order, let the table be valid, and let $a < b$. If the depth-limited value lies between $a$
and $b$ inclusively, cached search with window $[a, b]$ returns it exactly, whatever the table
already held. Derived here, from `Fishburn.eq_of_le_of_le`. -/
theorem alphaBetaSoftCached_exact {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {c : TranspositionTable κ α} {x : κ} (hab : a < b) (hvalid : c.Valid g)
    (ha : a ≤ graphValue g n p x) (hb : graphValue g n p x ≤ b) :
    (alphaBetaSoftCached g n p a b c x).value = graphValue g n p x :=
  Fishburn.eq_of_le_of_le ha hb (alphaBetaSoftCached_fishburn hab hvalid)

/-- **Cached search with the full window returns the depth-limited value.** Let values lie in a
bounded linear order and let the table be valid. For every depth, player, and position, cached
search with window $[\bot, \top]$ returns the depth-limited value exactly. A warm table is no
obstacle, provided it's valid, and neither is a cycle, because the value is the depth-limited one.
The degenerate order whose bounds don't separate has one element anyway. Derived here. -/
theorem alphaBetaSoftCached_bot_top {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {c : TranspositionTable κ α} {x : κ} (hvalid : c.Valid g) :
    (alphaBetaSoftCached g n p ⊥ ⊤ c x).value = graphValue g n p x := by
  by_cases h : (⊥ : α) < ⊤
  · exact alphaBetaSoftCached_exact h hvalid bot_le le_top
  · exact eq_of_not_bot_lt_top h _ _

/-- **Cached search from an empty table with the full window.** Let values lie in a bounded linear
order. The usual top-level call, an empty table and window $[\bot, \top]$, returns the
depth-limited value of the position exactly. -/
theorem alphaBetaSoftCached_empty_bot_top {g : GameGraph κ α} {n : ℕ} {p : Bool} {x : κ} :
    (alphaBetaSoftCached g n p ⊥ ⊤ [] x).value = graphValue g n p x :=
  alphaBetaSoftCached_bot_top (TranspositionTable.Valid.empty g)

end Uncached

section ZeroWork

variable {κ : Type u} {α : Type v} [DecidableEq κ] [LinearOrder α] [BoundedOrder α]

/-- **A probe the table answers does no work.** If the bounds stored for a key answer the window
$[a, b]$, the probe returns at zero work and leaves the table untouched, whatever the raw search
would have done. No validity is needed, since this says something about the probe's control flow
rather than about the value it returns. -/
theorem withTranspositionTable_of_answers {k : TranspositionKey κ} {a b : α}
    {c : TranspositionTable κ α}
    {raw : α → α → TranspositionTable κ α →
      GraphSearchOutcome α (TranspositionTable κ α)}
    (h : (c.lookup k).answers a b) :
    (withTranspositionTable k a b c raw).work = 0 ∧
      (withTranspositionTable k a b c raw).state = c := by
  simp only [withTranspositionTable]
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exfalso
    unfold TranspositionBounds.answers at h
    tauto

/-- **A visit the table answers does no work.** When the bounds for a visit's exact-depth key
answer its window — exactly, or with a bound that already settles the window — cached search
visits no positions and doesn't touch the table. This needs no validity assumption. -/
theorem alphaBetaSoftCached_of_answers {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b : α} {c : TranspositionTable κ α} {x : κ}
    (h : (c.lookup ⟨n, p, x⟩).answers a b) :
    (alphaBetaSoftCached g n p a b c x).work = 0 ∧
      (alphaBetaSoftCached g n p a b c x).state = c := by
  cases n <;> exact withTranspositionTable_of_answers h

/-- **Repeating a call does no work.** Let values lie in a bounded linear order, let the starting
table be valid, and let $a < b$. Repeating a cached call with the table the first call returned
visits no positions and returns that table unchanged, whatever nonempty window the first used. The
interesting case isn't the exact one: a search that failed low or high still stored a bound strong
enough to settle that same window on sight. Derived here. -/
theorem alphaBetaSoftCached_repeat {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b : α} {c : TranspositionTable κ α} {x : κ}
    (hab : a < b) (hvalid : c.Valid g) :
    (alphaBetaSoftCached g n p a b (alphaBetaSoftCached g n p a b c x).state x).work = 0 ∧
      (alphaBetaSoftCached g n p a b (alphaBetaSoftCached g n p a b c x).state x).state =
        (alphaBetaSoftCached g n p a b c x).state :=
  alphaBetaSoftCached_of_answers (alphaBetaSoftCached_answers hab hvalid)

/-- **Repeating a call at a narrower window does no work.** Let the starting table be valid, let
$a < b$, and let $[a', b']$ sit inside $[a, b]$, with $a \le a'$ and $b' \le b$. A second call at
$[a', b']$, using the table the first returned, visits no positions and leaves the table unchanged.
The narrower window needn't be nonempty, since the probe settles the call before any window
reasoning starts. Derived here. -/
theorem alphaBetaSoftCached_repeat_of_le_of_le {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b a' b' : α} {c : TranspositionTable κ α} {x : κ}
    (hab : a < b) (hvalid : c.Valid g) (ha : a ≤ a') (hb : b' ≤ b) :
    (alphaBetaSoftCached g n p a' b' (alphaBetaSoftCached g n p a b c x).state x).work = 0 ∧
      (alphaBetaSoftCached g n p a' b' (alphaBetaSoftCached g n p a b c x).state x).state =
        (alphaBetaSoftCached g n p a b c x).state :=
  alphaBetaSoftCached_of_answers
    (TranspositionBounds.answers_of_le_of_le (alphaBetaSoftCached_answers hab hvalid) ha hb)

end ZeroWork

section Work

variable {κ : Type u} {α : Type v} {σ : Type w} {τ : Type w'} [DecidableEq κ] [LinearOrder α]
  [BoundedOrder α]

/-! The true global comparison isn't warm against cold; it's any valid table against no table at
all. Its proof rests on a fact the prefix discussion in §27.2.5 hints at but doesn't need in this
form: Fishburn's relation determines a node's traversal. Suppose a maximizer searches a child at
effective lower bound `A` and upper bound `b`, and the child's true value is `v`. If the answer
doesn't cut off, the next effective bound is `max A v`, whatever fail-soft value the child returned
and whether a bound hit, an exact hit, or an honest expansion produced it. So when one window sits
inside another, the narrow node visits a prefix of the wide node's children, each at a window still
inside the corresponding wide window. The states threaded through siblings never have to be related
to each other, which is why this comparison works when the warm-against-cold one doesn't: the
invariant alone travels, and every child can be shadowed on its own.

The list lemmas state that invariant directly. The unprimed side is the narrow, stateful one and the
primed side shadows it, and the hypothesis on children already allows any nested pair of windows, so
the probe's narrowing is absorbed without a second argument. -/

omit [DecidableEq κ] [BoundedOrder α] in
/-- **The maximizer's narrow scan does no more work than a wide one.** Let $P$ be an invariant on
one state type, let $v$ assign a true value to each position, and consider two child searches, an
unprimed one threading a state and a primed one shadowing it. Suppose both satisfy Fishburn's
relation for $v$ at nonempty windows on a list of successors, the unprimed one preserves $P$, and
the unprimed child never does more work than the primed child at a nested pair of windows. If the
unprimed effective window sits inside the primed one, with $\max(m', a') \le \max(m, a)$,
$b \le b'$, and $\max(m, a) < b$, then the maximizer's unprimed scan of the list does no more work
than the primed scan, and its final state satisfies $P$. Derived here. -/
theorem alphaBetaSoftGraphList_true_work_le {P : σ → Prop}
    {child : κ → α → α → σ → GraphSearchOutcome α σ}
    {child' : κ → α → α → τ → GraphSearchOutcome α τ} {v : κ → α} (qs : List κ)
    (h : ∀ q ∈ qs, ∀ {a b : α} {s : σ}, a < b → P s →
      Fishburn a b (v q) (child q a b s).value ∧ P (child q a b s).state)
    (h' : ∀ q ∈ qs, ∀ {a b : α} {s : τ}, a < b →
      Fishburn a b (v q) (child' q a b s).value)
    (hw : ∀ q ∈ qs, ∀ {a b a' b' : α} {s : σ} {s' : τ},
      a' ≤ a → b ≤ b' → a < b → P s → (child q a b s).work ≤ (child' q a' b' s').work) :
    ∀ {a b m a' b' m' : α} {s : σ} {s' : τ},
      max m' a' ≤ max m a → b ≤ b' → max m a < b → P s →
        (alphaBetaSoftGraphList true child a b m qs s).work ≤
            (alphaBetaSoftGraphList true child' a' b' m' qs s').work ∧
          P (alphaBetaSoftGraphList true child a b m qs s).state := by
  induction qs with
  | nil => intro a b m a' b' m' s s' _ _ _ hs; simp [alphaBetaSoftGraphList, hs]
  | cons q qs ih =>
      intro a b m a' b' m' s s' hle hb hlt hs
      have hlt' : max m' a' < b' := by order_grind
      have hc := h q (by simp) hlt hs
      have hu := h' q (by simp) (s := s') hlt'
      have hwork := hw q (by simp) (s' := s') hle hb hlt hs
      by_cases hstop : b ≤ max m (child q (max m a) b s).value
      · by_cases hstop' : b' ≤ max m' (child' q (max m' a') b' s').value
        · simp only [alphaBetaSoftGraphList, hstop, hstop', ↓reduceIte]
          exact ⟨hwork, hc.2⟩
        · simp only [alphaBetaSoftGraphList, hstop, hstop', ↓reduceIte]
          exact ⟨by omega, hc.2⟩
      · have hstop' : ¬ b' ≤ max m' (child' q (max m' a') b' s').value := by
          have hcf := hc.1
          unfold Fishburn at hcf hu
          order_grind
        have hnext : max (max m' (child' q (max m' a') b' s').value) a' ≤
            max (max m (child q (max m a) b s).value) a := by
          have hcf := hc.1
          have huf := h' q (by simp) (s := s') hlt'
          unfold Fishburn at hcf huf
          order_grind
        have hlt'' : max (max m (child q (max m a) b s).value) a < b := by order_grind
        have hrest := ih (fun u hu => h u (List.mem_cons_of_mem q hu))
          (fun u hu => h' u (List.mem_cons_of_mem q hu))
          (fun u hu => hw u (List.mem_cons_of_mem q hu))
          (s' := (child' q (max m' a') b' s').state) hnext hb hlt'' hc.2
        simp only [alphaBetaSoftGraphList, hstop, hstop', ↓reduceIte]
        exact ⟨by omega, hrest.2⟩

omit [DecidableEq κ] [BoundedOrder α] in
/-- **The minimizer's narrow scan does no more work than a wide one.** Under the same hypotheses on
the two child searches as `alphaBetaSoftGraphList_true_work_le`, if $a' \le a$,
$\min(m, b) \le \min(m', b')$, and $a < \min(m, b)$, then the minimizer's unprimed scan of the list
does no more work than the primed scan, and its final state satisfies $P$. Derived here. -/
theorem alphaBetaSoftGraphList_false_work_le {P : σ → Prop}
    {child : κ → α → α → σ → GraphSearchOutcome α σ}
    {child' : κ → α → α → τ → GraphSearchOutcome α τ} {v : κ → α} (qs : List κ)
    (h : ∀ q ∈ qs, ∀ {a b : α} {s : σ}, a < b → P s →
      Fishburn a b (v q) (child q a b s).value ∧ P (child q a b s).state)
    (h' : ∀ q ∈ qs, ∀ {a b : α} {s : τ}, a < b →
      Fishburn a b (v q) (child' q a b s).value)
    (hw : ∀ q ∈ qs, ∀ {a b a' b' : α} {s : σ} {s' : τ},
      a' ≤ a → b ≤ b' → a < b → P s → (child q a b s).work ≤ (child' q a' b' s').work) :
    ∀ {a b m a' b' m' : α} {s : σ} {s' : τ},
      a' ≤ a → min m b ≤ min m' b' → a < min m b → P s →
        (alphaBetaSoftGraphList false child a b m qs s).work ≤
            (alphaBetaSoftGraphList false child' a' b' m' qs s').work ∧
          P (alphaBetaSoftGraphList false child a b m qs s).state := by
  induction qs with
  | nil => intro a b m a' b' m' s s' _ _ _ hs; simp [alphaBetaSoftGraphList, hs]
  | cons q qs ih =>
      intro a b m a' b' m' s s' ha hle hlt hs
      have hlt' : a' < min m' b' := by order_grind
      have hc := h q (by simp) hlt hs
      have hu := h' q (by simp) (s := s') hlt'
      have hwork := hw q (by simp) (s' := s') ha hle hlt hs
      by_cases hstop : min m (child q a (min m b) s).value ≤ a
      · by_cases hstop' : min m' (child' q a' (min m' b') s').value ≤ a'
        · simp only [alphaBetaSoftGraphList, hstop, hstop', ↓reduceIte]
          exact ⟨hwork, hc.2⟩
        · simp only [alphaBetaSoftGraphList, hstop, hstop', ↓reduceIte]
          exact ⟨by omega, hc.2⟩
      · have hstop' : ¬ min m' (child' q a' (min m' b') s').value ≤ a' := by
          have hcf := hc.1
          unfold Fishburn at hcf hu
          order_grind
        have hnext : min (min m (child q a (min m b) s).value) b ≤
            min (min m' (child' q a' (min m' b') s').value) b' := by
          have hcf := hc.1
          have huf := h' q (by simp) (s := s') hlt'
          unfold Fishburn at hcf huf
          order_grind
        have hlt'' : a < min (min m (child q a (min m b) s).value) b := by order_grind
        have hrest := ih (fun u hu => h u (List.mem_cons_of_mem q hu))
          (fun u hu => h' u (List.mem_cons_of_mem q hu))
          (fun u hu => hw u (List.mem_cons_of_mem q hu))
          (s' := (child' q a' (min m' b') s').state) ha hnext hlt'' hc.2
        simp only [alphaBetaSoftGraphList, hstop, hstop', ↓reduceIte]
        exact ⟨by omega, hrest.2⟩

omit [DecidableEq κ] in
/-- **A narrow expansion does no more work than a wide one.** Let $P$ be an invariant on one state
type, and suppose two child searches both satisfy Fishburn's relation for the depth-$n$ value of
every position at nonempty windows, the unprimed one preserves $P$, and the unprimed child never
does more work than the primed child at a nested pair of windows. If $a' \le a$, $b \le b'$, and
$a < b$, then expanding a position with the unprimed child at $[a, b]$ does no more work than
expanding it with the primed child at $[a', b']$. Both expansions charge one unit for the position
itself, so the scan comparison carries the rest. Derived here. -/
theorem graphExpand_work_le {P : σ → Prop} {g : GameGraph κ α} {n : ℕ}
    {child : Bool → κ → α → α → σ → GraphSearchOutcome α σ}
    {child' : Bool → κ → α → α → τ → GraphSearchOutcome α τ}
    (h : ∀ (p : Bool) (q : κ) {a b : α} {s : σ}, a < b → P s →
      Fishburn a b (graphValue g n p q) (child p q a b s).value ∧ P (child p q a b s).state)
    (h' : ∀ (p : Bool) (q : κ) {a b : α} {s : τ}, a < b →
      Fishburn a b (graphValue g n p q) (child' p q a b s).value)
    (hw : ∀ (p : Bool) (q : κ) {a b a' b' : α} {s : σ} {s' : τ},
      a' ≤ a → b ≤ b' → a < b → P s → (child p q a b s).work ≤ (child' p q a' b' s').work)
    {p : Bool} {a b a' b' : α} {s : σ} {s' : τ} {x : κ}
    (ha : a' ≤ a) (hb : b ≤ b') (hlt : a < b) (hs : P s) :
    (graphExpand g child p a b s x).work ≤ (graphExpand g child' p a' b' s' x).work := by
  by_cases hsucc : g.successors x = []
  · simp [graphExpand, hsucc]
  · cases p
    · have hscan := (alphaBetaSoftGraphList_false_work_le (child := child true)
        (child' := child' true) (g.successors x) (fun q _ => h true q)
        (fun q _ => h' true q) (fun q _ => hw true q)
        (a := a) (b := b) (m := ⊤) (a' := a') (b' := b') (m' := ⊤)
        (s' := s') ha (by simpa using hb) (by simpa using hlt) hs).1
      simp only [graphExpand, hsucc, ↓reduceIte]
      omega
    · have hscan := (alphaBetaSoftGraphList_true_work_le (child := child false)
        (child' := child' false) (g.successors x) (fun q _ => h false q)
        (fun q _ => h' false q) (fun q _ => hw false q)
        (a := a) (b := b) (m := ⊥) (a' := a') (b' := b') (m' := ⊥)
        (s' := s') (by simpa using ha) hb (by simpa using hlt) hs).1
      simp only [graphExpand, hsucc, ↓reduceIte]
      omega

/-- **The probe can't exceed a bound its raw search meets.** If a raw search does at most $W$ work
at every nonempty window inside $[a, b]$ and every valid table, then the probe at $[a, b]$, starting
from a valid table, also does at most $W$. Answers cost nothing, and the searching branch picks a
window inside the caller's — which is why the raw hypothesis has to allow nested windows rather than
speaking about $[a, b]$ alone. -/
theorem withTranspositionTable_work_le {g : GameGraph κ α}
    {k : TranspositionKey κ} {a b : α} {c : TranspositionTable κ α} {W : ℕ}
    {raw : α → α → TranspositionTable κ α →
      GraphSearchOutcome α (TranspositionTable κ α)}
    (hab : a < b) (hvalid : c.Valid g)
    (hraw : ∀ {x y : α} {c : TranspositionTable κ α},
      a ≤ x → y ≤ b → x < y → c.Valid g → (raw x y c).work ≤ W) :
    (withTranspositionTable k a b c raw).work ≤ W := by
  have hk := hvalid k
  by_cases hexact : (c.lookup k).lo = (c.lookup k).hi
  · simp [withTranspositionTable, hexact]
  · by_cases hhi : (c.lookup k).hi ≤ a
    · simp [withTranspositionTable, hexact, hhi]
    · by_cases hlo : b ≤ (c.lookup k).lo
      · simp [withTranspositionTable, hexact, hhi, hlo]
      · have hlt := narrowed_lt hab hk.1 hk.2 hexact hhi hlo
        simp only [withTranspositionTable, hexact, hhi, hlo, ↓reduceIte]
        exact hraw (le_max_left _ _) (min_le_left _ _) hlt hvalid

/-- **A valid table never does more work than no table, even at a nested window.** Let values lie
in a bounded linear order. The cached call may start from any valid table — warm, cold, or built by
hand — and its window $[a, b]$ may be any nonempty subwindow of the uncached call's $[a', b']$, with
$a' \le a$ and $b \le b'$. Then the cached search visits no more positions than the uncached one, at
the same depth, player, and position. This nested form is what the induction actually proves, since
the probe narrows before it searches; shadowing works because Fishburn's relation determines which
children a node visits, so validity alone has to travel from sibling to sibling. Derived here. -/
theorem alphaBetaSoftCached_work_le_alphaBetaSoftUncached_of_nested (g : GameGraph κ α) (n : ℕ) :
    ∀ {p : Bool} {a b a' b' : α} {c : TranspositionTable κ α} {x : κ},
      a' ≤ a → b ≤ b' → a < b → c.Valid g →
        (alphaBetaSoftCached g n p a b c x).work ≤
          (alphaBetaSoftUncached g n p a' b' x).work := by
  induction n with
  | zero =>
      intro p a b a' b' c x _ _ hlt hvalid
      refine withTranspositionTable_work_le hlt hvalid ?_
      intro y z c _ _ _ _
      simp [alphaBetaSoftUncached]
  | succ n ih =>
      intro p a b a' b' c x ha hb hlt hvalid
      refine withTranspositionTable_work_le hlt hvalid ?_
      intro y z c hay hzb hyz hs
      exact graphExpand_work_le (g := g) (n := n)
        (child := fun p' q y z s => alphaBetaSoftCached g n p' y z s q)
        (child' := fun p' q y z _ => alphaBetaSoftUncached g n p' y z q)
        (fun p' q {a b s} h hs =>
          ⟨alphaBetaSoftCached_fishburn h hs, TranspositionTable.Valid.alphaBetaSoftCached h hs⟩)
        (fun p' q {a b s} h => alphaBetaSoftUncached_fishburn h)
        (fun p' q => ih)
        (p := p) (x := x) (s' := ())
        (ha.trans hay) (hzb.trans hb) hyz hs

/-- **A valid table never does more work than no table.** Let values lie in a bounded linear order
and let $a < b$. Every valid table, whatever its history, makes the cached search visit no more
positions than the uncached baseline at the same depth, player, window, and position. The comparison
against a cold table instead is false; see `exists_alphaBetaSoftCached_work_gt_empty`. Derived
here. -/
theorem alphaBetaSoftCached_work_le_alphaBetaSoftUncached {g : GameGraph κ α} {n : ℕ}
    {p : Bool} {a b : α} {c : TranspositionTable κ α} {x : κ}
    (hab : a < b) (hvalid : c.Valid g) :
    (alphaBetaSoftCached g n p a b c x).work ≤ (alphaBetaSoftUncached g n p a b x).work :=
  alphaBetaSoftCached_work_le_alphaBetaSoftUncached_of_nested g n le_rfl le_rfl hab hvalid

/-- **A narrowed window is a window the tree search already understands.** When the bounds stored
for a visit leave a nonempty window, uncached fail-soft search of the unfolding at that narrowed
window evaluates no more leaves than it does at the caller's window. This is
`alphaBetaSoft_time_le_time_of_windows` applied to the probe's window, and the caveat matters: it
justifies narrowing one window, in the same way §27.2.5 uses the corresponding prefix theorem,
without by itself comparing two whole cached traversals. The global comparison above needs the
shadowing argument instead, and counts visits rather than leaves. Derived here; a leaf count
says less than the source's prefix statement, as `FailSoft` already notes.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5, Theorem 27.5)][nipkow2025functional]. -/
theorem alphaBetaSoft_time_le_of_lookup {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {c : TranspositionTable κ α} {x : κ}
    (h : max a (c.lookup ⟨n, p, x⟩).lo < min b (c.lookup ⟨n, p, x⟩).hi) :
    (alphaBetaSoft p (max a (c.lookup ⟨n, p, x⟩).lo)
        (min b (c.lookup ⟨n, p, x⟩).hi) (graphTree g n x)).time ≤
      (alphaBetaSoft p a b (graphTree g n x)).time :=
  alphaBetaSoft_time_le_time_of_windows p (graphTree g n x) h (le_max_left _ _) (min_le_left _ _)

end Work

section Counterexample

/-! One valid bound is enough to break the warm-against-cold comparison. In the graph below the
root's two replies share a position whose successors score `0` and `10`. A cold search reaches the
shared position at the full window, stores it exactly, and answers the second arrival from the
table. The warm table holds only the valid upper bound `10` for the first reply. That bound narrows
the first visit to the shared position just enough that its result is stored as a lower bound rather
than an exact entry — the search still visits both successors, since the good one comes last — and a
lower bound of `10` doesn't settle the second arrival's window. So the warm search expands
the shared position again. -/

private def warmWorkGraph : GameGraph ℕ (Fin 101) where
  successors
    | 0 => [1, 2]
    | 1 => [3]
    | 2 => [3]
    | 3 => [4, 5]
    | _ => []
  score
    | 5 => 10
    | _ => 0

private def warmWorkTable : TranspositionTable ℕ (Fin 101) :=
  [(⟨2, false, 1⟩, ⟨⊥, 10⟩)]

private theorem warmWorkTable_valid : warmWorkTable.Valid warmWorkGraph := by
  have hv : graphValue warmWorkGraph 2 false 1 = 10 := by
    have h := alphaBetaSoftCached_empty_bot_top (g := warmWorkGraph) (n := 2)
      (p := false) (x := 1)
    have h₂ : (alphaBetaSoftCached warmWorkGraph 2 false ⊥ ⊤ [] 1).value = 10 := by decide
    rw [h₂] at h
    exact h.symm
  intro k
  by_cases hk : (⟨2, false, 1⟩ : TranspositionKey ℕ) = k
  · subst hk
    simp [warmWorkTable, TranspositionTable.lookup, hv]
  · simp [warmWorkTable, TranspositionTable.lookup, hk]

/-- **A valid warm table can do strictly more work than a cold one.** There are a game graph with
values in `Fin 101` and a table valid for it such that searching the root for three moves, with the
maximizer to move and the full window, visits six positions from the empty table, eight from the
valid warm table, and nine with no table, returning `10` either way. These are kernel computations
by `decide`, not evaluations the reader has to trust.

Two boundaries are worth keeping. The warm table is valid but built by hand, and validity is the
only hypothesis this model offers, so the example disproves every warm-against-cold claim stated
from validity alone. Whether an attainability invariant — tables a sequence of earlier searches on
the same graph can actually return — rescues the comparison is a different and harder question, and
this file doesn't answer it. Work also counts visits only, exactly as everywhere else here, so the
statement isn't about lookup time in either direction. Derived here. -/
theorem exists_alphaBetaSoftCached_work_gt_empty :
    ∃ (g : GameGraph ℕ (Fin 101)) (c : TranspositionTable ℕ (Fin 101)),
      c.Valid g ∧
        (alphaBetaSoftCached g 3 true ⊥ ⊤ [] 0).work = 6 ∧
        (alphaBetaSoftCached g 3 true ⊥ ⊤ c 0).work = 8 ∧
        (alphaBetaSoftUncached g 3 true ⊥ ⊤ 0).work = 9 ∧
        (alphaBetaSoftCached g 3 true ⊥ ⊤ [] 0).value = 10 ∧
        (alphaBetaSoftCached g 3 true ⊥ ⊤ c 0).value = 10 :=
  ⟨warmWorkGraph, warmWorkTable, warmWorkTable_valid, by decide⟩

/-- **No warm-against-cold work theorem follows from validity.** It isn't true that every valid
table matches or beats the empty table's work at the full window, even restricting to positions in
`ℕ` and values in `Fin 101`. At a nonempty window, the comparison that does hold is against no
table at all (`alphaBetaSoftCached_work_le_alphaBetaSoftUncached`). Derived here. -/
theorem not_forall_alphaBetaSoftCached_work_le_empty :
    ¬ ∀ {g : GameGraph ℕ (Fin 101)} {n : ℕ} {p : Bool}
        {c : TranspositionTable ℕ (Fin 101)} {x : ℕ},
        c.Valid g →
          (alphaBetaSoftCached g n p ⊥ ⊤ c x).work ≤
            (alphaBetaSoftCached g n p ⊥ ⊤ [] x).work := by
  obtain ⟨g, c, hvalid, hcold, hwarm, -, -, -⟩ := exists_alphaBetaSoftCached_work_gt_empty
  intro h
  have hw := h (n := 3) (p := true) (x := 0) hvalid
  rw [hwarm, hcold] at hw
  omega

end Counterexample

end Cslib.Algorithms.Lean.AlphaBeta
