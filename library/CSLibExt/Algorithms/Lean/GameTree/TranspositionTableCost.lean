/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.AvlTree.Complexity
public import CSLibExt.Algorithms.Lean.GameTree.TranspositionTable
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Transposition-table interfaces and logarithmic table cost

`CSLibExt.Algorithms.Lean.GameTree.TranspositionTable` proves cached fail-soft search over an
association list and is explicit that the list isn't a running-time model. This file separates the
search from that representation, then gives it a balanced table whose operations are counted.
`TranspositionTableOps` contains only a total lookup, with a miss reading as vacuous bounds, and a
store. Correctness asks for the least a store can promise: storing valid bounds in a valid table
leaves a valid table. A table can therefore forget entries, including the one it was just handed,
without endangering Fishburn's relation. Exact tables satisfy a stronger pointwise
lookup-after-store law, and two exact tables whose lookups agree run the identical search,
value for value and visit for visit.

The concrete balanced table is keyed by entries in ATLAS's own AVL tree. ATLAS's AVL and red-black
trees are ordered sets, and their insertion leaves an already-present element unchanged; neither is
a key-value map with replacement. The AVL module does expose its rebalancing function, its counted
rebalancing, and the invariant proofs for both, though, so this file adds only the keyed traversal
that replaces bounds at an equal key and reuses ATLAS balancing and its logarithmic height bound.
That distinction matters more than the choice of tree name. `Std.ExtTreeMap` would supply a map
without this traversal, but its supported map API exposes no depth or counted-operation theorem to
state the cost result with, and Batteries' red-black tree is a deprecated, empty recycling
module at the pinned toolchain. Reaching into `Std` implementation details, or duplicating
red-black balancing inside `GameTree`, would both make a worse library boundary.

The headline cost theorem isn't expansions times a logarithm, because that product is false for
this search. A hit probes the table and visits no position, so a root with many already-answered
successors can have one expansion and arbitrarily many lookups. The accounted search therefore
counts probes separately from expansions. Stores are exactly the expansions. From a valid sound
table at a nonempty window, probes never exceed the positions the uncached search visits at a
window around it, and the AVL steps for the whole run are at most twice the uncached visits at
that window times an explicit `Nat.log2` bound at the initial table size plus those visits.
The tighter accounting in terms of the run's own probes and expansions needs no validity at all.

Iterative deepening, aspiration windows, weakening eviction policies, and a bounded generational
AVL table all fit the sound-table interface, so they're here as corollaries of it rather than as new
searches. Exact-depth keys limit what iterative deepening can reuse: the same position reached at
the same distance in the next stage has one more move of depth and therefore names another
subproblem. The theorems claim correctness and a bound against uncached stages, not the speedup a
chess program gets from depth comparisons and stored best moves, neither of which this model has.

## What a step is

The AVL operation count follows `AvlTree.Complexity`: one unit for a visit to a nonempty node, one
for each executed key comparison, and the inspections and node rebuilds that counted rebalancing
charges, with one more rebuild when replacement writes new bounds at an equal key. Counted lookup
and update are proved to return the plain operations, so the count can't drift from the program it
measures. A key comparison is still one unit here, although the key order is lexicographic in depth,
player, and position; comparing positions costs whatever the position order costs. The model doesn't
charge for comparing game values, calling `GameGraph.successors` or `GameGraph.score`, walking
successor lists apart from the probes they cause, cached-height arithmetic, allocation beyond node
rebuilds, or garbage collection. AVL size is a recursive entry count used only in statements. The
unbounded search never computes it, and the bounded table tracks stores in its current generation
instead of traversing the tree to test capacity.

The bounded table has no accounted total here. Its lookup and the tree update a store runs are each
logarithmic in the capacity, but the generic accounted interface caps operations by a table that
only grows, and eviction deliberately breaks that premise. A capacity-based total would need its
own accounting invariant. There's also no hash table, stored-move ordering, or depth-preferred
replacement policy; those would change either the cost model or the search itself, and one file
shouldn't pretend they're small additions. Iterative deepening and aspiration search likewise get
correctness and expansion bounds here, not accounted table-step totals across their calls.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, §27.2.5)][nipkow2025functional]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u v w w'

/-- Linear-order case analysis, as in `TranspositionTable`. -/
local macro "order_grind" : tactic =>
  `(tactic| grind [lt_of_le_of_ne, le_antisymm, lt_trichotomy])

section Interface

variable {κ : Type u} {α : Type v} {σ : Type w} {τ : Type w'}

/-- **Operations of a transposition table.** A table representation `σ` for positions in `κ` and
values in `α` supplies a total lookup and a store. Lookup returns bounds rather than an option
because the probe treats a miss as the vacuous bounds `⟨⊥, ⊤⟩`; concrete tables state that
convention in their lookup. There's deliberately no empty table or specification in the structure.
The association list, the AVL tree, and an evicting table share these operations while satisfying
different laws, and each theorem below asks for the law it uses. Derived here. -/
structure TranspositionTableOps (κ : Type u) (α : Type v) (σ : Type w) where
  /-- The bounds a table currently reports for an exact-depth key. -/
  lookup : σ → TranspositionKey κ → TranspositionBounds α
  /-- The table after storing bounds at an exact-depth key, evictions included. -/
  store : σ → TranspositionKey κ → TranspositionBounds α → σ

variable [LinearOrder α] [BoundedOrder α]

/-- **Validity through a table interface.** Let values lie in a bounded linear order. A table is
valid for a game graph when, for every exact-depth key, the bounds its lookup reports bracket that
key's depth-limited value. At the association list this is `TranspositionTable.Valid` unchanged.
Validity remains semantic and unchecked, so a hand-built table with false bounds will be believed
if a caller asserts that it's valid. -/
def TranspositionTableOps.Valid (ops : TranspositionTableOps κ α σ) (g : GameGraph κ α)
    (s : σ) : Prop :=
  ∀ k, (ops.lookup s k).lo ≤ graphValue g k.depth k.player k.position ∧
    graphValue g k.depth k.player k.position ≤ (ops.lookup s k).hi

/-- **Soundness of a table store.** This is the only store property correctness needs: putting
bounds that bracket a key's value into a table valid for the same graph leaves a valid table. It
doesn't say that the stored entry survives, that other entries survive, or that any key keeps its
old bounds. That slack is exactly where an evicting table lives. -/
def TranspositionTableOps.StoreSound (ops : TranspositionTableOps κ α σ) : Prop :=
  ∀ {g : GameGraph κ α} {s : σ} {k : TranspositionKey κ} {e : TranspositionBounds α},
    ops.Valid g s →
      (e.lo ≤ graphValue g k.depth k.player k.position ∧
        graphValue g k.depth k.player k.position ≤ e.hi) →
      ops.Valid g (ops.store s k e)

/-- **Exact update semantics for a transposition table.** The stored key reads back with the bounds
that were stored, and every other key is untouched. A table with this law doesn't merely satisfy
the same correctness statement as the association list; starting from tables whose lookups agree,
it runs the identical search. No order assumption on values is part of the law itself. -/
def TranspositionTableOps.LookupStore (ops : TranspositionTableOps κ α σ) : Prop :=
  (∀ (s : σ) (k : TranspositionKey κ) (e : TranspositionBounds α),
      ops.lookup (ops.store s k e) k = e) ∧
    ∀ (s : σ) (k : TranspositionKey κ) (e : TranspositionBounds α) (k' : TranspositionKey κ),
      k' ≠ k → ops.lookup (ops.store s k e) k' = ops.lookup s k'

/-- **Tables that no lookup can tell apart.** Two tables, possibly in different representations,
agree when their lookups return the same bounds for every exact-depth key. This is the abstraction
relation for the simulation, and it's deliberately about observations rather than about entry order
or tree shape. -/
def TranspositionTableOps.LookupsAgree (ops₁ : TranspositionTableOps κ α σ)
    (ops₂ : TranspositionTableOps κ α τ) (s : σ) (t : τ) : Prop :=
  ∀ k, ops₁.lookup s k = ops₂.lookup t k

/-- **An exact table has a sound store.** Let values lie in a bounded linear order. If a store
changes its own key to the bounds it was handed and touches no other key, then storing valid bounds
in a valid table keeps the table valid. -/
theorem TranspositionTableOps.storeSound_of_lookupStore {ops : TranspositionTableOps κ α σ}
    (h : ops.LookupStore) : ops.StoreSound := by
  intro g s k e hs he k'
  by_cases hk : k' = k
  · subst hk; rwa [h.1]
  · rw [h.2 s k e k' hk]; exact hs k'

/-- **The transposition-table probe over any representation.** Given an exact-depth key, a window
`[a, b]`, a table, and a raw search taking a window and a table, the probe first looks the key up.
Exact bounds and either settling bound answer at zero work, with the table untouched. Otherwise the
raw search runs on the window the bounds narrow `[a, b]` to, and the table stores the refined
bounds before the caller moves on. This is `withTranspositionTable` with its association list
abstracted away, and no branch has changed. Derived here, as that probe was; the book argues
how a remembered bound narrows a later window and doesn't define this program.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.2.5)][nipkow2025functional]. -/
def withTranspositionTableOps (ops : TranspositionTableOps κ α σ) (k : TranspositionKey κ)
    (a b : α) (s : σ) (raw : α → α → σ → GraphSearchOutcome α σ) : GraphSearchOutcome α σ :=
  let e := ops.lookup s k
  if e.lo = e.hi then ⟨e.lo, s, 0⟩
  else if e.hi ≤ a then ⟨e.hi, s, 0⟩
  else if b ≤ e.lo then ⟨e.lo, s, 0⟩
  else
    let a' := max a e.lo
    let b' := min b e.hi
    let out := raw a' b' s
    ⟨out.value, ops.store out.state k (e.refine a' b' out.value), out.work⟩

/-- **Depth-limited fail-soft search with any transposition table.** At every position, the probe
for the supplied table operations gets first say at that visit's exact-depth key. What the table
can't answer is scored at the horizon or expanded through the existing `graphExpand`, so the
fail-soft scan, its cutoffs, and its state threading aren't redeveloped here. Work still counts
position visits the table didn't answer; the accounted search later in this file counts probes and
table steps separately. Derived here. -/
def alphaBetaSoftCachedWith (ops : TranspositionTableOps κ α σ) (g : GameGraph κ α) :
    ℕ → Bool → α → α → σ → κ → GraphSearchOutcome α σ
  | 0, p, a, b, s, x =>
      withTranspositionTableOps ops ⟨0, p, x⟩ a b s fun _ _ s' => ⟨g.score x, s', 1⟩
  | n + 1, p, a, b, s, x =>
      withTranspositionTableOps ops ⟨n + 1, p, x⟩ a b s fun a' b' s' =>
        graphExpand g (fun p' q y z t => alphaBetaSoftCachedWith ops g n p' y z t q) p a' b' s' x

end Interface

section GenericCorrectness

variable {κ : Type u} {α : Type v} {σ : Type w} {τ : Type w'} [LinearOrder α] [BoundedOrder α]

/-! Correctness is proved once against `StoreSound`. The expansion theorem from
`TranspositionTable` already takes an arbitrary threaded state and invariant, so only the probe
needs a new argument, and even there the window reasoning is the list version's. The one real
change is the third conclusion: an evicting store may drop its own entry, so "the key answers this
window afterward" becomes an implication whose hypothesis says a store can be read back. -/

omit [BoundedOrder α] in
private theorem narrowed_window_lt {a b v : α} {e : TranspositionBounds α} (hab : a < b)
    (hlo : e.lo ≤ v) (hhi : v ≤ e.hi) (hne : e.lo ≠ e.hi) (h₁ : ¬ e.hi ≤ a) (h₂ : ¬ b ≤ e.lo) :
    max a e.lo < min b e.hi := by
  order_grind

omit [BoundedOrder α] in
private theorem refine_brackets {a b v r : α} {e : TranspositionBounds α}
    (hlo : e.lo ≤ v) (hhi : v ≤ e.hi) (hf : Fishburn a b v r) :
    (e.refine a b r).lo ≤ v ∧ v ≤ (e.refine a b r).hi := by
  have h₁ := hf.le_value
  have h₂ := hf.value_le
  unfold TranspositionBounds.refine
  simp only
  split_ifs <;> constructor <;> order_grind

/-- **Correctness of the probe for any sound table.** Let values lie in a bounded linear order, let
a store be sound in the sense of `TranspositionTableOps.StoreSound`, and suppose a raw search
satisfies Fishburn's relation for a key's depth-limited value at every nonempty window while
preserving validity. Wrapping it in the probe at a nonempty window, starting from a valid table,
still satisfies Fishburn's relation for the caller's original window and still returns a valid
table. If a store can also be read back at its own key, the bounds left behind answer that same
window; without that hypothesis an eviction policy may legitimately have dropped them. -/
theorem withTranspositionTableOps_spec {ops : TranspositionTableOps κ α σ}
    (hsound : ops.StoreSound) {g : GameGraph κ α} {k : TranspositionKey κ} {a b : α} {s : σ}
    {raw : α → α → σ → GraphSearchOutcome α σ} (hab : a < b) (hvalid : ops.Valid g s)
    (hraw : ∀ {a b : α} {s : σ}, a < b → ops.Valid g s →
      Fishburn a b (graphValue g k.depth k.player k.position) (raw a b s).value ∧
        ops.Valid g (raw a b s).state) :
    Fishburn a b (graphValue g k.depth k.player k.position)
        (withTranspositionTableOps ops k a b s raw).value ∧
      ops.Valid g (withTranspositionTableOps ops k a b s raw).state ∧
      ((∀ (s : σ) (k : TranspositionKey κ) (e : TranspositionBounds α),
          ops.lookup (ops.store s k e) k = e) →
        (ops.lookup (withTranspositionTableOps ops k a b s raw).state k).answers a b) := by
  have hk := hvalid k
  by_cases hexact : (ops.lookup s k).lo = (ops.lookup s k).hi
  · simp only [withTranspositionTableOps, hexact, ↓reduceIte]
    refine ⟨?_, hvalid, fun _ => Or.inl hexact⟩
    have hv : (ops.lookup s k).hi = graphValue g k.depth k.player k.position := by order_grind
    rw [hv]; exact Fishburn.refl
  · by_cases hhi : (ops.lookup s k).hi ≤ a
    · simp only [withTranspositionTableOps, hexact, hhi, ↓reduceIte]
      refine ⟨?_, hvalid, fun _ => Or.inr (Or.inl hhi)⟩
      unfold Fishburn; order_grind
    · by_cases hlo : b ≤ (ops.lookup s k).lo
      · simp only [withTranspositionTableOps, hexact, hhi, hlo, ↓reduceIte]
        refine ⟨?_, hvalid, fun _ => Or.inr (Or.inr hlo)⟩
        unfold Fishburn; order_grind
      · have hlt := narrowed_window_lt hab hk.1 hk.2 hexact hhi hlo
        have hr := hraw hlt hvalid
        simp only [withTranspositionTableOps, hexact, hhi, hlo, ↓reduceIte]
        refine ⟨Fishburn.of_narrowed hk.1 hk.2 hr.1,
          hsound hr.2 (refine_brackets hk.1 hk.2 hr.1), fun hself => ?_⟩
        rw [hself]
        exact TranspositionBounds.refine_answers hab hk.1 hk.2 hr.1

private theorem alphaBetaSoftCachedWith_spec {ops : TranspositionTableOps κ α σ}
    (hsound : ops.StoreSound) (g : GameGraph κ α) (n : ℕ) :
    ∀ {p : Bool} {a b : α} {s : σ} {x : κ}, a < b → ops.Valid g s →
      Fishburn a b (graphValue g n p x) (alphaBetaSoftCachedWith ops g n p a b s x).value ∧
        ops.Valid g (alphaBetaSoftCachedWith ops g n p a b s x).state ∧
        ((∀ (s : σ) (k : TranspositionKey κ) (e : TranspositionBounds α),
            ops.lookup (ops.store s k e) k = e) →
          (ops.lookup (alphaBetaSoftCachedWith ops g n p a b s x).state
            ⟨n, p, x⟩).answers a b) := by
  induction n with
  | zero =>
      intro p a b s x hab hvalid
      apply withTranspositionTableOps_spec hsound hab hvalid
      intro y z s' _ hvalid'
      simp [graphValue_zero, Fishburn.refl, hvalid']
  | succ n ih =>
      intro p a b s x hab hvalid
      apply withTranspositionTableOps_spec hsound hab hvalid
      intro y z s' hyz hvalid'
      refine graphExpand_fishburn ?_ hyz hvalid'
      intro p' q y z t h₁ h₂
      exact ⟨(ih h₁ h₂).1, (ih h₁ h₂).2.1⟩

/-- **Correctness for any sound transposition table.** Let values lie in a bounded linear order,
let `a < b`, and start from a table valid for the graph. If storing valid bounds preserves validity,
cached search satisfies Fishburn's relation for the depth-limited value and returns a valid table,
whatever the representation or eviction policy may be. The AVL table, the bounded table, and every
weakening policy below are corollaries of this one statement. -/
theorem alphaBetaSoftCachedWith_correct {ops : TranspositionTableOps κ α σ}
    (hsound : ops.StoreSound) {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (hab : a < b) (hvalid : ops.Valid g s) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftCachedWith ops g n p a b s x).value ∧
      ops.Valid g (alphaBetaSoftCachedWith ops g n p a b s x).state :=
  ⟨(alphaBetaSoftCachedWith_spec hsound g n hab hvalid).1,
    (alphaBetaSoftCachedWith_spec hsound g n hab hvalid).2.1⟩

/-- **A sound table that keeps its store leaves the searched key answering the window.** The extra
hypothesis is only that a store reads back at its own key. Evicting tables that keep the entry they
were handed still qualify, even if they threw everything else away, which is why a bounded table
at positive capacity can make a repeated call free. -/
theorem alphaBetaSoftCachedWith_answers {ops : TranspositionTableOps κ α σ}
    (hsound : ops.StoreSound)
    (hself : ∀ (s : σ) (k : TranspositionKey κ) (e : TranspositionBounds α),
      ops.lookup (ops.store s k e) k = e)
    {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (hab : a < b) (hvalid : ops.Valid g s) :
    (ops.lookup (alphaBetaSoftCachedWith ops g n p a b s x).state ⟨n, p, x⟩).answers a b :=
  (alphaBetaSoftCachedWith_spec hsound g n hab hvalid).2.2 hself

/-- **A visit any table answers does no work.** When the bounds for a visit's exact-depth key answer
its window, exactly or with a settling bound, search through the interface visits no positions and
doesn't touch the table. This is control flow only and needs no validity or soundness. -/
theorem alphaBetaSoftCachedWith_of_answers {ops : TranspositionTableOps κ α σ}
    {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (h : (ops.lookup s ⟨n, p, x⟩).answers a b) :
    (alphaBetaSoftCachedWith ops g n p a b s x).work = 0 ∧
      (alphaBetaSoftCachedWith ops g n p a b s x).state = s := by
  have probe : ∀ {k : TranspositionKey κ} {raw : α → α → σ → GraphSearchOutcome α σ},
      (ops.lookup s k).answers a b →
        (withTranspositionTableOps ops k a b s raw).work = 0 ∧
          (withTranspositionTableOps ops k a b s raw).state = s := by
    intro k raw h
    simp only [withTranspositionTableOps]
    split_ifs with h₁ h₂ h₃
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd h (by unfold TranspositionBounds.answers; tauto)
  cases n <;> exact probe h

/-- **Repeating a call does no work when the table keeps its store.** Let the starting table be
valid and `a < b`. The second call, with the table the first returned, visits no positions and
returns that table unchanged, including when the first search failed low or high. A policy that
drops the searched entry doesn't get this theorem, and shouldn't. -/
theorem alphaBetaSoftCachedWith_repeat {ops : TranspositionTableOps κ α σ}
    (hsound : ops.StoreSound)
    (hself : ∀ (s : σ) (k : TranspositionKey κ) (e : TranspositionBounds α),
      ops.lookup (ops.store s k e) k = e)
    {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (hab : a < b) (hvalid : ops.Valid g s) :
    (alphaBetaSoftCachedWith ops g n p a b
        (alphaBetaSoftCachedWith ops g n p a b s x).state x).work = 0 ∧
      (alphaBetaSoftCachedWith ops g n p a b
          (alphaBetaSoftCachedWith ops g n p a b s x).state x).state =
        (alphaBetaSoftCachedWith ops g n p a b s x).state :=
  alphaBetaSoftCachedWith_of_answers (alphaBetaSoftCachedWith_answers hsound hself hab hvalid)

private theorem eq_of_not_bot_lt_top (h : ¬ (⊥ : α) < ⊤) (x y : α) : x = y := by
  have h₁ : (⊥ : α) ≤ x := bot_le
  have h₂ : x ≤ (⊤ : α) := le_top
  have h₃ : (⊥ : α) ≤ y := bot_le
  have h₄ : y ≤ (⊤ : α) := le_top
  have h₅ : (⊥ : α) ≤ ⊤ := bot_le
  order_grind

/-- **Top-level exactness for any sound table.** With the full window `[⊥, ⊤]`, search through a
sound interface from a valid table returns the depth-limited value exactly. The degenerate bounded
order whose bounds don't separate is included, since it has only one value anyway. -/
theorem alphaBetaSoftCachedWith_bot_top {ops : TranspositionTableOps κ α σ}
    (hsound : ops.StoreSound) {g : GameGraph κ α} {n : ℕ} {p : Bool} {s : σ} {x : κ}
    (hvalid : ops.Valid g s) :
    (alphaBetaSoftCachedWith ops g n p ⊥ ⊤ s x).value = graphValue g n p x := by
  by_cases h : (⊥ : α) < ⊤
  · exact Fishburn.eq_of_le_of_le bot_le le_top
      (alphaBetaSoftCachedWith_correct hsound h hvalid).1
  · exact eq_of_not_bot_lt_top h _ _

/-- **Validity after a full-window call through any sound table.** Iterative deepening needs this
form rather than the nonempty-window one. In the degenerate order every table is valid, so there
isn't anything for the search to break. -/
theorem TranspositionTableOps.Valid.alphaBetaSoftCachedWith_bot_top
    {ops : TranspositionTableOps κ α σ} (hsound : ops.StoreSound)
    {g : GameGraph κ α} {n : ℕ} {p : Bool} {s : σ} {x : κ} (hvalid : ops.Valid g s) :
    ops.Valid g (alphaBetaSoftCachedWith ops g n p ⊥ ⊤ s x).state := by
  by_cases h : (⊥ : α) < ⊤
  · exact (alphaBetaSoftCachedWith_correct hsound h hvalid).2
  · intro k
    rw [eq_of_not_bot_lt_top h ((ops.lookup _ k).lo) (graphValue _ _ _ _),
      eq_of_not_bot_lt_top h (graphValue g k.depth k.player k.position) ((ops.lookup _ k).hi)]
    exact ⟨le_rfl, le_rfl⟩

private theorem withTranspositionTableOps_work_le {ops : TranspositionTableOps κ α σ}
    {g : GameGraph κ α} {k : TranspositionKey κ} {a b : α} {s : σ} {W : ℕ}
    {raw : α → α → σ → GraphSearchOutcome α σ} (hab : a < b) (hvalid : ops.Valid g s)
    (hraw : ∀ {x y : α} {s : σ}, a ≤ x → y ≤ b → x < y → ops.Valid g s → (raw x y s).work ≤ W) :
    (withTranspositionTableOps ops k a b s raw).work ≤ W := by
  have hk := hvalid k
  by_cases hexact : (ops.lookup s k).lo = (ops.lookup s k).hi
  · simp [withTranspositionTableOps, hexact]
  · by_cases hhi : (ops.lookup s k).hi ≤ a
    · simp [withTranspositionTableOps, hexact, hhi]
    · by_cases hlo : b ≤ (ops.lookup s k).lo
      · simp [withTranspositionTableOps, hexact, hhi, hlo]
      · have hlt := narrowed_window_lt hab hk.1 hk.2 hexact hhi hlo
        simp only [withTranspositionTableOps, hexact, hhi, hlo, ↓reduceIte]
        exact hraw (le_max_left _ _) (min_le_left _ _) hlt hvalid

/-- **No valid sound table expands more than no table, even at a nested window.** The cached call
may use any representation and any sound eviction policy, and its nonempty window may sit inside
the uncached call's window. `graphExpand_work_le` already proves that Fishburn's relation lets the
uncached traversal shadow the cached one child by child; this theorem only has to show that the
probe either answers for free or searches a window inside the caller's. -/
theorem alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached_of_nested
    {ops : TranspositionTableOps κ α σ} (hsound : ops.StoreSound) (g : GameGraph κ α) (n : ℕ) :
    ∀ {p : Bool} {a b a' b' : α} {s : σ} {x : κ},
      a' ≤ a → b ≤ b' → a < b → ops.Valid g s →
        (alphaBetaSoftCachedWith ops g n p a b s x).work ≤
          (alphaBetaSoftUncached g n p a' b' x).work := by
  induction n with
  | zero =>
      intro p a b a' b' s x _ _ hlt hvalid
      refine withTranspositionTableOps_work_le hlt hvalid ?_
      intro y z s _ _ _ _
      simp [alphaBetaSoftUncached]
  | succ n ih =>
      intro p a b a' b' s x ha hb hlt hvalid
      refine withTranspositionTableOps_work_le hlt hvalid ?_
      intro y z s hay hzb hyz hs
      exact graphExpand_work_le (g := g) (n := n)
        (child := fun p' q y z t => alphaBetaSoftCachedWith ops g n p' y z t q)
        (child' := fun p' q y z _ => alphaBetaSoftUncached g n p' y z q)
        (fun p' q {a b s} h hs => alphaBetaSoftCachedWith_correct hsound h hs)
        (fun p' q {a b s} h => alphaBetaSoftUncached_fishburn h)
        (fun p' q => ih) (p := p) (x := x) (s' := ()) (ha.trans hay) (hzb.trans hb) hyz hs

/-- **No valid sound table expands more than no table.** At the same nonempty window, depth, player,
and position, every valid sound table visits no more positions than the uncached baseline. The
comparison against a cold table remains false in general, as
`exists_alphaBetaSoftCached_work_gt_empty` shows for the list; eviction doesn't rescue it. -/
theorem alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached
    {ops : TranspositionTableOps κ α σ} (hsound : ops.StoreSound)
    {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (hab : a < b) (hvalid : ops.Valid g s) :
    (alphaBetaSoftCachedWith ops g n p a b s x).work ≤
      (alphaBetaSoftUncached g n p a b x).work :=
  alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached_of_nested hsound g n le_rfl le_rfl hab
    hvalid

end GenericCorrectness

section Simulation

variable {κ : Type u} {α : Type v} {σ : Type w} {τ : Type w'} [LinearOrder α] [BoundedOrder α]

/-! The simulation is short because the probe reads the table through one lookup. Agreeing lookups
send both probes down the same branch, the scan decides cutoffs from child values alone, and exact
update is exactly what's needed for the tables to agree again after the store. Validity doesn't
appear here: exact representations agree as programs first, and their theorems transfer afterward.
The traversal lemmas take an arbitrary relation because the accounted search reuses them with a
different one. -/

omit [BoundedOrder α] in
private theorem alphaBetaSoftGraphList_true_sim {R : σ → τ → Prop}
    {child₁ : κ → α → α → σ → GraphSearchOutcome α σ}
    {child₂ : κ → α → α → τ → GraphSearchOutcome α τ} (qs : List κ)
    (h : ∀ q ∈ qs, ∀ {a b : α} {s : σ} {t : τ}, R s t →
      (child₁ q a b s).value = (child₂ q a b t).value ∧
        (child₁ q a b s).work = (child₂ q a b t).work ∧
        R (child₁ q a b s).state (child₂ q a b t).state) :
    ∀ {a b m : α} {s : σ} {t : τ}, R s t →
      (alphaBetaSoftGraphList true child₁ a b m qs s).value =
          (alphaBetaSoftGraphList true child₂ a b m qs t).value ∧
        (alphaBetaSoftGraphList true child₁ a b m qs s).work =
          (alphaBetaSoftGraphList true child₂ a b m qs t).work ∧
        R (alphaBetaSoftGraphList true child₁ a b m qs s).state
          (alphaBetaSoftGraphList true child₂ a b m qs t).state := by
  induction qs with
  | nil => intro a b m s t hst; simp [alphaBetaSoftGraphList, hst]
  | cons q qs ih =>
      intro a b m s t hst
      obtain ⟨hv, hw, hR⟩ := h q (by simp) hst
      simp only [alphaBetaSoftGraphList]
      rw [hv, hw]
      split_ifs
      · exact ⟨rfl, rfl, hR⟩
      · obtain ⟨hv₂, hw₂, hR₂⟩ := ih (fun u hu => h u (List.mem_cons_of_mem q hu)) hR
        exact ⟨hv₂, by rw [hw₂], hR₂⟩

omit [BoundedOrder α] in
private theorem alphaBetaSoftGraphList_false_sim {R : σ → τ → Prop}
    {child₁ : κ → α → α → σ → GraphSearchOutcome α σ}
    {child₂ : κ → α → α → τ → GraphSearchOutcome α τ} (qs : List κ)
    (h : ∀ q ∈ qs, ∀ {a b : α} {s : σ} {t : τ}, R s t →
      (child₁ q a b s).value = (child₂ q a b t).value ∧
        (child₁ q a b s).work = (child₂ q a b t).work ∧
        R (child₁ q a b s).state (child₂ q a b t).state) :
    ∀ {a b m : α} {s : σ} {t : τ}, R s t →
      (alphaBetaSoftGraphList false child₁ a b m qs s).value =
          (alphaBetaSoftGraphList false child₂ a b m qs t).value ∧
        (alphaBetaSoftGraphList false child₁ a b m qs s).work =
          (alphaBetaSoftGraphList false child₂ a b m qs t).work ∧
        R (alphaBetaSoftGraphList false child₁ a b m qs s).state
          (alphaBetaSoftGraphList false child₂ a b m qs t).state := by
  induction qs with
  | nil => intro a b m s t hst; simp [alphaBetaSoftGraphList, hst]
  | cons q qs ih =>
      intro a b m s t hst
      obtain ⟨hv, hw, hR⟩ := h q (by simp) hst
      simp only [alphaBetaSoftGraphList]
      rw [hv, hw]
      split_ifs
      · exact ⟨rfl, rfl, hR⟩
      · obtain ⟨hv₂, hw₂, hR₂⟩ := ih (fun u hu => h u (List.mem_cons_of_mem q hu)) hR
        exact ⟨hv₂, by rw [hw₂], hR₂⟩

private theorem graphExpand_sim {R : σ → τ → Prop} {g : GameGraph κ α}
    {child₁ : Bool → κ → α → α → σ → GraphSearchOutcome α σ}
    {child₂ : Bool → κ → α → α → τ → GraphSearchOutcome α τ}
    (h : ∀ (p : Bool) (q : κ) {a b : α} {s : σ} {t : τ}, R s t →
      (child₁ p q a b s).value = (child₂ p q a b t).value ∧
        (child₁ p q a b s).work = (child₂ p q a b t).work ∧
        R (child₁ p q a b s).state (child₂ p q a b t).state)
    {p : Bool} {a b : α} {s : σ} {t : τ} {x : κ} (hst : R s t) :
    (graphExpand g child₁ p a b s x).value = (graphExpand g child₂ p a b t x).value ∧
      (graphExpand g child₁ p a b s x).work = (graphExpand g child₂ p a b t x).work ∧
      R (graphExpand g child₁ p a b s x).state (graphExpand g child₂ p a b t x).state := by
  by_cases hsucc : g.successors x = []
  · simp [graphExpand, hsucc, hst]
  · cases p
    · obtain ⟨hv, hw, hR⟩ := alphaBetaSoftGraphList_false_sim (child₁ := child₁ true)
        (child₂ := child₂ true) (g.successors x) (fun q _ => h true q) (a := a) (b := b)
        (m := ⊤) hst
      simp [graphExpand, hsucc, hv, hw, hR]
    · obtain ⟨hv, hw, hR⟩ := alphaBetaSoftGraphList_true_sim (child₁ := child₁ false)
        (child₂ := child₂ false) (g.successors x) (fun q _ => h false q) (a := a) (b := b)
        (m := ⊥) hst
      simp [graphExpand, hsucc, hv, hw, hR]

omit [BoundedOrder α] in
private theorem withTranspositionTableOps_sim {ops₁ : TranspositionTableOps κ α σ}
    {ops₂ : TranspositionTableOps κ α τ} (h₁ : ops₁.LookupStore) (h₂ : ops₂.LookupStore)
    {k : TranspositionKey κ} {a b : α} {s : σ} {t : τ}
    {raw₁ : α → α → σ → GraphSearchOutcome α σ} {raw₂ : α → α → τ → GraphSearchOutcome α τ}
    (hagree : ops₁.LookupsAgree ops₂ s t)
    (hraw : ∀ {a b : α} {s : σ} {t : τ}, ops₁.LookupsAgree ops₂ s t →
      (raw₁ a b s).value = (raw₂ a b t).value ∧ (raw₁ a b s).work = (raw₂ a b t).work ∧
        ops₁.LookupsAgree ops₂ (raw₁ a b s).state (raw₂ a b t).state) :
    (withTranspositionTableOps ops₁ k a b s raw₁).value =
        (withTranspositionTableOps ops₂ k a b t raw₂).value ∧
      (withTranspositionTableOps ops₁ k a b s raw₁).work =
        (withTranspositionTableOps ops₂ k a b t raw₂).work ∧
      ops₁.LookupsAgree ops₂ (withTranspositionTableOps ops₁ k a b s raw₁).state
        (withTranspositionTableOps ops₂ k a b t raw₂).state := by
  simp only [withTranspositionTableOps, hagree k]
  split_ifs
  · exact ⟨rfl, rfl, hagree⟩
  · exact ⟨rfl, rfl, hagree⟩
  · exact ⟨rfl, rfl, hagree⟩
  · obtain ⟨hv, hw, hR⟩ := hraw hagree
    refine ⟨hv, hw, ?_⟩
    intro k'
    by_cases hk : k' = k
    · subst hk; rw [h₁.1, h₂.1, hv]
    · rw [h₁.2 _ _ _ _ hk, h₂.2 _ _ _ _ hk]; exact hR k'

/-- **Exact tables run the identical search.** Let two table representations both satisfy exact
update semantics, for values in a bounded linear order. From tables whose lookups agree, cached
search returns the same value, visits the same number of positions, and finishes with lookups that
still agree. Every window and every pair of starting tables is covered, valid or not, because this
says the programs coincide rather than that both are correct. -/
theorem alphaBetaSoftCachedWith_sim {ops₁ : TranspositionTableOps κ α σ}
    {ops₂ : TranspositionTableOps κ α τ} (h₁ : ops₁.LookupStore) (h₂ : ops₂.LookupStore)
    (g : GameGraph κ α) (n : ℕ) :
    ∀ {p : Bool} {a b : α} {s : σ} {t : τ} {x : κ}, ops₁.LookupsAgree ops₂ s t →
      (alphaBetaSoftCachedWith ops₁ g n p a b s x).value =
          (alphaBetaSoftCachedWith ops₂ g n p a b t x).value ∧
        (alphaBetaSoftCachedWith ops₁ g n p a b s x).work =
          (alphaBetaSoftCachedWith ops₂ g n p a b t x).work ∧
        ops₁.LookupsAgree ops₂ (alphaBetaSoftCachedWith ops₁ g n p a b s x).state
          (alphaBetaSoftCachedWith ops₂ g n p a b t x).state := by
  induction n with
  | zero =>
      intro p a b s t x hagree
      refine withTranspositionTableOps_sim h₁ h₂ hagree ?_
      intro y z s t hagree
      exact ⟨rfl, rfl, hagree⟩
  | succ n ih =>
      intro p a b s t x hagree
      refine withTranspositionTableOps_sim h₁ h₂ hagree ?_
      intro y z s t hagree
      exact graphExpand_sim (fun p' q => ih) hagree

/-- **The association list as a table interface.** Positions need decidable equality and values lie
in a bounded linear order. Lookup and store are exactly `TranspositionTable.lookup` and
`TranspositionTable.update`, so this instance anchors the simulation to the search in
`TranspositionTable` rather than to a third program that resembles it. -/
def listTranspositionOps [DecidableEq κ] :
    TranspositionTableOps κ α (TranspositionTable κ α) where
  lookup := TranspositionTable.lookup
  store := TranspositionTable.update

/-- **The association list has exact update semantics.** Updating a list table replaces the entry
lookup would have found, duplicates in a hand-built table included, and leaves every other key's
lookup alone. -/
theorem listTranspositionOps_lookupStore [DecidableEq κ] :
    (listTranspositionOps (κ := κ) (α := α)).LookupStore :=
  ⟨fun s k e => TranspositionTable.lookup_update_self s k e,
    fun s _k e _k' hk => TranspositionTable.lookup_update_of_ne s hk e⟩

/-- **Search through the list interface is the original cached search.** The equality is between
whole outcomes, table included, for every graph, depth, player, window, table, and position. The
interface therefore hasn't quietly changed the algorithm it was meant to abstract. -/
theorem alphaBetaSoftCachedWith_listTranspositionOps [DecidableEq κ] (g : GameGraph κ α) (n : ℕ)
    (p : Bool) (a b : α) (c : TranspositionTable κ α) (x : κ) :
    alphaBetaSoftCachedWith listTranspositionOps g n p a b c x =
      alphaBetaSoftCached g n p a b c x := by
  induction n generalizing p a b c x with
  | zero => rfl
  | succ n ih =>
      simp only [alphaBetaSoftCachedWith, alphaBetaSoftCached]
      have hchild :
          (fun p' q y z t => alphaBetaSoftCachedWith listTranspositionOps g n p' y z t q) =
          (fun p' q y z s => alphaBetaSoftCached g n p' y z s q) := by
        funext p' q y z s
        exact ih p' y z s q
      rw [hchild]
      rfl

/-- **Validity transfers across agreeing lookups.** If no lookup can tell two tables apart and one
is valid for a graph, the other is valid too. A caller can therefore state hypotheses about
whichever representation they happen to hold. -/
theorem TranspositionTableOps.valid_of_lookupsAgree {ops₁ : TranspositionTableOps κ α σ}
    {ops₂ : TranspositionTableOps κ α τ} {g : GameGraph κ α} {s : σ} {t : τ}
    (hagree : ops₁.LookupsAgree ops₂ s t) (h : ops₂.Valid g t) : ops₁.Valid g s := by
  intro k
  rw [hagree k]
  exact h k

end Simulation

section Reuse

variable {κ : Type u} {α : Type v} {σ : Type w} [LinearOrder α] [BoundedOrder α]

/-! Both wrappers thread one table through several top-level calls, and validity preservation is
all their correctness needs. They differ in what exact-depth keys let them reuse. Aspiration search
asks about the same key twice, so a bound the table keeps from the guessed window can narrow
the repair; a policy that dropped it simply pays for the wider call.
Iterative deepening usually doesn't: a position reached at the same distance in the next stage has
one more move of depth, and only a transposition or cycle reached at a different distance can name
an old key. -/

/-- **Iterative deepening through any transposition table.** Search depths `0, 1, …, n` in order at
the full window, handing each stage the table the previous one returned and adding the position
visits across stages. Exact-depth keys keep this honest about what can be reused; there's no
shallower entry answering a deeper subproblem, and no stored best move to reorder successors. -/
def iterativeDeepening (ops : TranspositionTableOps κ α σ) (g : GameGraph κ α) (p : Bool)
    (x : κ) : ℕ → σ → GraphSearchOutcome α σ
  | 0, s => alphaBetaSoftCachedWith ops g 0 p ⊥ ⊤ s x
  | n + 1, s =>
      let prev := iterativeDeepening ops g p x n s
      let out := alphaBetaSoftCachedWith ops g (n + 1) p ⊥ ⊤ prev.state x
      ⟨out.value, out.state, prev.work + out.work⟩

/-- **Iterative deepening is exact at its final depth.** For any sound table valid at the start, the
last stage returns the depth-`n` value and the threaded table stays valid throughout, degenerate
bounded order included. Soundness is enough because eviction can cost visits but can't make a
valid bound false. -/
theorem iterativeDeepening_correct {ops : TranspositionTableOps κ α σ} (hsound : ops.StoreSound)
    {g : GameGraph κ α} {p : Bool} {x : κ} (n : ℕ) {s : σ} (hvalid : ops.Valid g s) :
    (iterativeDeepening ops g p x n s).value = graphValue g n p x ∧
      ops.Valid g (iterativeDeepening ops g p x n s).state := by
  induction n generalizing s with
  | zero =>
      exact ⟨alphaBetaSoftCachedWith_bot_top hsound hvalid,
        TranspositionTableOps.Valid.alphaBetaSoftCachedWith_bot_top hsound hvalid⟩
  | succ n ih =>
      have hp := ih hvalid
      simp only [iterativeDeepening]
      exact ⟨alphaBetaSoftCachedWith_bot_top hsound hp.2,
        TranspositionTableOps.Valid.alphaBetaSoftCachedWith_bot_top hsound hp.2⟩

/-- **Uncached visits for the stages of iterative deepening.** This is the sum of the full-window
uncached work at depths `0, 1, …, n`, stated as its own function so the comparison theorem doesn't
hide repeated stages inside a single search's bound. -/
def iterativeUncachedWork (g : GameGraph κ α) (p : Bool) (x : κ) : ℕ → ℕ
  | 0 => (alphaBetaSoftUncached g 0 p ⊥ ⊤ x).work
  | n + 1 => iterativeUncachedWork g p x n + (alphaBetaSoftUncached g (n + 1) p ⊥ ⊤ x).work

/-- **Iterative deepening never expands more than its uncached stages.** Assume `⊥ < ⊤`, since the
work theorem needs a nonempty window, and start from a valid sound table. Stage by stage the
threaded table visits no more positions than no table does. This doesn't claim a speedup over one
search at the final depth, which exact-depth keys wouldn't support in general. -/
theorem iterativeDeepening_work_le {ops : TranspositionTableOps κ α σ} (hsound : ops.StoreSound)
    {g : GameGraph κ α} {p : Bool} {x : κ} (hlt : (⊥ : α) < ⊤) (n : ℕ) {s : σ}
    (hvalid : ops.Valid g s) :
    (iterativeDeepening ops g p x n s).work ≤ iterativeUncachedWork g p x n := by
  induction n generalizing s with
  | zero => exact alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached hsound hlt hvalid
  | succ n ih =>
      have hprev := ih hvalid
      have hvalid' := (iterativeDeepening_correct hsound (p := p) (x := x) n hvalid).2
      have hout := alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached hsound (g := g)
        (n := n + 1) (p := p) (x := x) hlt hvalid'
      simp only [iterativeDeepening, iterativeUncachedWork]
      omega

/-- **Aspiration search through any transposition table.** Search a guessed window first, then
repair a failure with one one-sided re-search that keeps the table. A result strictly inside the
guess is already exact. Failing low bounds the value by `a`, so `[⊥, a]` settles it, and failing
high is dual; when the one-sided window would be empty the first result was exact anyway, so the
code keeps it rather than inventing a call. Unlike iterative deepening, the repair asks about the
same exact-depth key, so the first call's bound can genuinely narrow it. -/
def aspirationSearch (ops : TranspositionTableOps κ α σ) (g : GameGraph κ α) (n : ℕ) (p : Bool)
    (a b : α) (s : σ) (x : κ) : GraphSearchOutcome α σ :=
  let first := alphaBetaSoftCachedWith ops g n p a b s x
  if first.value ≤ a then
    if (⊥ : α) < a then
      let out := alphaBetaSoftCachedWith ops g n p ⊥ a first.state x
      ⟨out.value, out.state, first.work + out.work⟩
    else first
  else if b ≤ first.value then
    if b < (⊤ : α) then
      let out := alphaBetaSoftCachedWith ops g n p b ⊤ first.state x
      ⟨out.value, out.state, first.work + out.work⟩
    else first
  else first

/-- **Aspiration search is exact.** For a nonempty guessed window and a valid sound table, the
repaired call returns the depth-limited value and a valid table. Its visits are bounded by the
uncached guessed window plus both uncached one-sided windows it might need. That's a crude sum, but
it doesn't hide the re-search or pretend the guess was right. -/
theorem aspirationSearch_correct {ops : TranspositionTableOps κ α σ} (hsound : ops.StoreSound)
    {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (hab : a < b) (hvalid : ops.Valid g s) :
    (aspirationSearch ops g n p a b s x).value = graphValue g n p x ∧
      ops.Valid g (aspirationSearch ops g n p a b s x).state ∧
      (aspirationSearch ops g n p a b s x).work ≤
        (alphaBetaSoftUncached g n p a b x).work + (alphaBetaSoftUncached g n p ⊥ a x).work +
          (alphaBetaSoftUncached g n p b ⊤ x).work := by
  have hfirst := alphaBetaSoftCachedWith_correct hsound (n := n) (p := p) (x := x) hab hvalid
  have hwfirst := alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached hsound (n := n)
    (p := p) (x := x) hab hvalid
  by_cases hlow : (alphaBetaSoftCachedWith ops g n p a b s x).value ≤ a
  · by_cases hbot : (⊥ : α) < a
    · have hout := alphaBetaSoftCachedWith_correct hsound (g := g) (n := n) (p := p)
        (x := x) hbot hfirst.2
      have hwout := alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached hsound (g := g)
        (n := n) (p := p) (x := x) hbot hfirst.2
      simp only [aspirationSearch, hlow, hbot, ↓reduceIte]
      refine ⟨?_, hout.2, by omega⟩
      have h₁ := hfirst.1
      have h₂ := hout.1
      unfold Fishburn at h₁ h₂
      have h₃ : (⊥ : α) ≤ graphValue g n p x := bot_le
      order_grind
    · simp only [aspirationSearch, hlow, hbot, ↓reduceIte]
      refine ⟨?_, hfirst.2, by omega⟩
      have h₁ := hfirst.1
      unfold Fishburn at h₁
      have h₂ : (⊥ : α) ≤ graphValue g n p x := bot_le
      have h₃ : (⊥ : α) ≤ a := bot_le
      order_grind
  · by_cases hhigh : b ≤ (alphaBetaSoftCachedWith ops g n p a b s x).value
    · by_cases htop : b < (⊤ : α)
      · have hout := alphaBetaSoftCachedWith_correct hsound (g := g) (n := n) (p := p)
          (x := x) htop hfirst.2
        have hwout := alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached hsound (g := g)
          (n := n) (p := p) (x := x) htop hfirst.2
        simp only [aspirationSearch, hlow, hhigh, htop, ↓reduceIte]
        refine ⟨?_, hout.2, by omega⟩
        have h₁ := hfirst.1
        have h₂ := hout.1
        unfold Fishburn at h₁ h₂
        have h₃ : graphValue g n p x ≤ (⊤ : α) := le_top
        order_grind
      · simp only [aspirationSearch, hlow, hhigh, htop, ↓reduceIte]
        refine ⟨?_, hfirst.2, by omega⟩
        have h₁ := hfirst.1
        unfold Fishburn at h₁
        have h₂ : graphValue g n p x ≤ (⊤ : α) := le_top
        have h₃ : b ≤ (⊤ : α) := le_top
        order_grind
    · simp only [aspirationSearch, hlow, hhigh, ↓reduceIte]
      refine ⟨?_, hfirst.2, by omega⟩
      have h₁ := hfirst.1
      unfold Fishburn at h₁
      order_grind

/-- **A correct aspiration guess needs no repair.** When the first result lies strictly inside the
guessed window, aspiration search is that first call as a whole outcome. No validity is needed,
since this only reads the wrapper's branches. -/
theorem aspirationSearch_of_inside {ops : TranspositionTableOps κ α σ}
    {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (h : a < (alphaBetaSoftCachedWith ops g n p a b s x).value ∧
      (alphaBetaSoftCachedWith ops g n p a b s x).value < b) :
    aspirationSearch ops g n p a b s x = alphaBetaSoftCachedWith ops g n p a b s x := by
  simp [aspirationSearch, not_le.mpr h.1, not_le.mpr h.2]

end Reuse

section Eviction

variable {κ : Type u} {α : Type v} {σ : Type w} [LinearOrder α] [BoundedOrder α]

/-- **A table with an eviction policy after every store.** Lookup doesn't change, and storing runs
the underlying store followed by the policy. The policy may drop the entry that was just stored;
nothing in correctness forbids it, although the repeated-call theorem then stops applying. -/
def TranspositionTableOps.evicting (ops : TranspositionTableOps κ α σ) (evict : σ → σ) :
    TranspositionTableOps κ α σ where
  lookup := ops.lookup
  store s k e := evict (ops.store s k e)

/-- **An eviction policy that only weakens a table.** Every key either keeps exactly its old bounds
or is forgotten outright, reading as the vacuous bounds. A policy that widens bounds in some other
way could also be sound, but this is the obligation ordinary forgetting policies meet. -/
def TranspositionTableOps.Weakens (ops : TranspositionTableOps κ α σ) (evict : σ → σ) : Prop :=
  ∀ s k, ops.lookup (evict s) k = ops.lookup s k ∨ ops.lookup (evict s) k = ⟨⊥, ⊤⟩

/-- **Forgetting valid entries keeps a table valid.** A weakening policy leaves each key with bounds
that were already valid or with vacuous bounds, and both bracket the key's value. -/
theorem TranspositionTableOps.valid_evict_of_weakens {ops : TranspositionTableOps κ α σ}
    {evict : σ → σ} (h : ops.Weakens evict) {g : GameGraph κ α} {s : σ}
    (hvalid : ops.Valid g s) : ops.Valid g (evict s) := by
  intro k
  rcases h s k with hk | hk <;> rw [hk]
  · exact hvalid k
  · simp

/-- **Eviction preserves store soundness.** Any weakening policy after the stores of a sound table
is still sound, so Fishburn correctness, exact top-level values, aspiration search, iterative
deepening, and the work bound against no table all carry over without touching the policy. What
eviction can change is how many positions get revisited. -/
theorem TranspositionTableOps.storeSound_evicting {ops : TranspositionTableOps κ α σ}
    {evict : σ → σ} (hsound : ops.StoreSound) (h : ops.Weakens evict) :
    (ops.evicting evict).StoreSound := by
  intro g s k e hs he
  exact TranspositionTableOps.valid_evict_of_weakens h (hsound hs he)

/-- **Search with a weakening eviction policy.** From a valid table and a nonempty window, the
evicting search satisfies Fishburn's relation and visits no more positions than the uncached
baseline. No comparison against another cache is claimed; no table is the comparison validity
actually supports. -/
theorem alphaBetaSoftCachedWith_evicting_correct {ops : TranspositionTableOps κ α σ}
    {evict : σ → σ} (hsound : ops.StoreSound) (h : ops.Weakens evict)
    {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {s : σ} {x : κ}
    (hab : a < b) (hvalid : ops.Valid g s) :
    Fishburn a b (graphValue g n p x)
        (alphaBetaSoftCachedWith (ops.evicting evict) g n p a b s x).value ∧
      (alphaBetaSoftCachedWith (ops.evicting evict) g n p a b s x).work ≤
        (alphaBetaSoftUncached g n p a b x).work :=
  ⟨(alphaBetaSoftCachedWith_correct (TranspositionTableOps.storeSound_evicting hsound h)
      hab hvalid).1,
    alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached
      (TranspositionTableOps.storeSound_evicting hsound h) hab hvalid⟩

end Eviction

section AccountedSearch

variable {κ : Type u} {α : Type v} {σ : Type w} {τ : Type w'} [LinearOrder α] [BoundedOrder α]

/-! A costed table extends the interface with exactly what a total-cost theorem needs. Each
operation has a step count that may depend on the table and key, because a lookup that stops at the
root shouldn't pay for the whole height. A monotone bound then caps both operations by the current
entry count. Monotonicity of the size is the restrictive field: every table in a run is no larger
than the table at the end, so one cap covers the run. Eviction breaks that premise, which is why
the bounded table later gets per-operation capacity bounds rather than pretending to fit here. -/

/-- **A transposition table with counted operations.** The structure bundles table operations with
the steps one lookup or store actually takes, an entry count, and a monotone cap on either operation
at any entry count. A store doesn't shrink the table and grows it by at most one entry. Those size
laws are part of the data because the accounted search is proved once for any table meeting them,
while the AVL instance discharges them from its inorder traversal. -/
structure CostedTranspositionTable (κ : Type u) (α : Type v) (σ : Type w) where
  /-- Lookup and store, as the unaccounted search uses them. -/
  ops : TranspositionTableOps κ α σ
  /-- Steps one lookup takes on this table and key. -/
  lookupSteps : σ → TranspositionKey κ → ℕ
  /-- Steps one store takes on this table, key, and bounds. -/
  storeSteps : σ → TranspositionKey κ → TranspositionBounds α → ℕ
  /-- The number of entries, used in statements rather than computed by search. -/
  tableSize : σ → ℕ
  /-- A cap on either operation, given the entry count. -/
  stepBound : ℕ → ℕ
  /-- A larger table doesn't get a smaller operation cap. -/
  stepBound_mono : ∀ {m n : ℕ}, m ≤ n → stepBound m ≤ stepBound n
  /-- Every lookup meets the cap at its table's current size. -/
  lookupSteps_le : ∀ s k, lookupSteps s k ≤ stepBound (tableSize s)
  /-- Every store meets the cap at its table's current size. -/
  storeSteps_le : ∀ s k e, storeSteps s k e ≤ stepBound (tableSize s)
  /-- A store doesn't shrink the table and adds at most one entry. -/
  tableSize_store : ∀ s k e, tableSize s ≤ tableSize (ops.store s k e) ∧
    tableSize (ops.store s k e) ≤ tableSize s + 1

/-- **What a search has spent on its table.** Probes and stores count operations, and `steps` adds
the step counts of those operations on the tables they actually ran against. The account doesn't
repeat `GraphSearchOutcome.work`, because one of the first accounting theorems says stores and
expansions are the same number. Probes can't be recovered from work, since hits are probes with no
expansion. -/
structure TranspositionAccount where
  /-- How many table lookups the search has made, hits included. -/
  probes : ℕ
  /-- How many table stores the search has made. -/
  stores : ℕ
  /-- The total counted steps of those lookups and stores. -/
  steps : ℕ
deriving DecidableEq, Repr

/-- **The empty table account.** A top-level accounted call ordinarily starts here, although the
simulation and most invariants allow any starting account. -/
def TranspositionAccount.zero : TranspositionAccount := ⟨0, 0, 0⟩

/-- **Charge one table lookup.** The probe count rises by one and the supplied lookup steps join
the total; stores don't change. -/
def TranspositionAccount.afterProbe (a : TranspositionAccount) (c : ℕ) : TranspositionAccount :=
  ⟨a.probes + 1, a.stores, a.steps + c⟩

/-- **Charge one table store.** The store count rises by one and the supplied store steps join the
total; probes don't change. -/
def TranspositionAccount.afterStore (a : TranspositionAccount) (c : ℕ) : TranspositionAccount :=
  ⟨a.probes, a.stores + 1, a.steps + c⟩

/-- **The transposition-table probe with its operations charged.** The lookup is charged before the
probe looks at the answer, so exact hits and settling bounds pay for their lookup even though their
work is zero. A store is charged against the table the raw search finished with, because that's the
table insertion really runs on. Taken literally as Lean code, the step functions would walk an AVL
tree again; like a time function, this is a measuring instrument for the plain search rather than a
program to run for speed. -/
def withTranspositionCosted (C : CostedTranspositionTable κ α σ) (k : TranspositionKey κ)
    (a b : α) (s : σ × TranspositionAccount)
    (raw : α → α → σ × TranspositionAccount → GraphSearchOutcome α (σ × TranspositionAccount)) :
    GraphSearchOutcome α (σ × TranspositionAccount) :=
  let e := C.ops.lookup s.1 k
  let s₁ : σ × TranspositionAccount := (s.1, s.2.afterProbe (C.lookupSteps s.1 k))
  if e.lo = e.hi then ⟨e.lo, s₁, 0⟩
  else if e.hi ≤ a then ⟨e.hi, s₁, 0⟩
  else if b ≤ e.lo then ⟨e.lo, s₁, 0⟩
  else
    let a' := max a e.lo
    let b' := min b e.hi
    let out := raw a' b' s₁
    let e' := e.refine a' b' out.value
    ⟨out.value,
      (C.ops.store out.state.1 k e', out.state.2.afterStore (C.storeSteps out.state.1 k e')),
      out.work⟩

/-- **Depth-limited cached search that accounts for table operations.** The recursion and expansion
are `alphaBetaSoftCachedWith`'s, with an account riding beside the table in the threaded state.
Only the probe changes, so the simulation below can say accounting changes neither the value nor
the visits nor the finished table. -/
def alphaBetaSoftCosted (C : CostedTranspositionTable κ α σ) (g : GameGraph κ α) :
    ℕ → Bool → α → α → σ × TranspositionAccount → κ →
      GraphSearchOutcome α (σ × TranspositionAccount)
  | 0, p, a, b, s, x =>
      withTranspositionCosted C ⟨0, p, x⟩ a b s fun _ _ s' => ⟨g.score x, s', 1⟩
  | n + 1, p, a, b, s, x =>
      withTranspositionCosted C ⟨n + 1, p, x⟩ a b s fun a' b' s' =>
        graphExpand g (fun p' q y z t => alphaBetaSoftCosted C g n p' y z t q) p a' b' s' x

omit [BoundedOrder α] in
private theorem withTranspositionCosted_sim {C : CostedTranspositionTable κ α σ}
    {k : TranspositionKey κ} {a b : α} {s : σ} {acc : TranspositionAccount}
    {raw : α → α → σ × TranspositionAccount → GraphSearchOutcome α (σ × TranspositionAccount)}
    {raw₀ : α → α → σ → GraphSearchOutcome α σ}
    (hraw : ∀ {x y : α} {t : σ} {acc : TranspositionAccount},
      (raw x y (t, acc)).value = (raw₀ x y t).value ∧
        (raw x y (t, acc)).work = (raw₀ x y t).work ∧
        (raw x y (t, acc)).state.1 = (raw₀ x y t).state) :
    (withTranspositionCosted C k a b (s, acc) raw).value =
        (withTranspositionTableOps C.ops k a b s raw₀).value ∧
      (withTranspositionCosted C k a b (s, acc) raw).work =
        (withTranspositionTableOps C.ops k a b s raw₀).work ∧
      (withTranspositionCosted C k a b (s, acc) raw).state.1 =
        (withTranspositionTableOps C.ops k a b s raw₀).state := by
  simp only [withTranspositionCosted, withTranspositionTableOps]
  split_ifs
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨hv, hw, hs⟩ := hraw (x := max a (C.ops.lookup s k).lo)
      (y := min b (C.ops.lookup s k).hi) (t := s)
      (acc := acc.afterProbe (C.lookupSteps s k))
    exact ⟨hv, hw, by rw [hs, hv]⟩

/-- **Accounting changes nothing the search does.** From any starting account, the accounted search
and `alphaBetaSoftCachedWith` return the same value, visit the same number of positions, and finish
with the same table. Every window is covered, valid or not, because this says the programs coincide
rather than that both are correct. -/
theorem alphaBetaSoftCosted_sim (C : CostedTranspositionTable κ α σ) (g : GameGraph κ α)
    (n : ℕ) :
    ∀ {p : Bool} {a b : α} {s : σ} {acc : TranspositionAccount} {x : κ},
      (alphaBetaSoftCosted C g n p a b (s, acc) x).value =
          (alphaBetaSoftCachedWith C.ops g n p a b s x).value ∧
        (alphaBetaSoftCosted C g n p a b (s, acc) x).work =
          (alphaBetaSoftCachedWith C.ops g n p a b s x).work ∧
        (alphaBetaSoftCosted C g n p a b (s, acc) x).state.1 =
          (alphaBetaSoftCachedWith C.ops g n p a b s x).state := by
  induction n with
  | zero =>
      intro p a b s acc x
      exact withTranspositionCosted_sim (fun {x y t acc} => ⟨rfl, rfl, rfl⟩)
  | succ n ih =>
      intro p a b s acc x
      refine withTranspositionCosted_sim ?_
      intro y z t acc
      exact graphExpand_sim
        (R := fun (u : σ × TranspositionAccount) (t : σ) => u.1 = t) (g := g)
        (child₁ := fun p' q y z u => alphaBetaSoftCosted C g n p' y z u q)
        (child₂ := fun p' q y z t => alphaBetaSoftCachedWith C.ops g n p' y z t q)
        (by
          intro p' q a b u t hu
          obtain ⟨t, acc⟩ := u
          subst hu
          exact ih)
        (p := p) (a := y) (b := z) (s := (t, acc)) (t := t) (x := x) rfl

/-- **Correctness of the accounted search.** If the underlying store is sound, the window is
nonempty, and the starting table is valid, the accounted result satisfies Fishburn's relation and
its table remains valid. This is read straight off the simulation; the account itself has no
semantic hypothesis to meet. -/
theorem alphaBetaSoftCosted_correct {C : CostedTranspositionTable κ α σ}
    (hsound : C.ops.StoreSound) {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {s : σ × TranspositionAccount} {x : κ} (hab : a < b) (hvalid : C.ops.Valid g s.1) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftCosted C g n p a b s x).value ∧
      C.ops.Valid g (alphaBetaSoftCosted C g n p a b s x).state.1 := by
  obtain ⟨t, acc⟩ := s
  have hsim := alphaBetaSoftCosted_sim C g n (p := p) (a := a) (b := b) (s := t) (acc := acc)
    (x := x)
  have h := alphaBetaSoftCachedWith_correct hsound (g := g) (n := n) (p := p) (x := x) hab hvalid
  rwa [hsim.1, hsim.2.2]

/-! Two invariants carry the accounting. A raw expansion is sharper than a probe by exactly the
store that hasn't happened yet: it charges one visit for itself, but it hasn't written its own
entry. Keeping that off-by-one explicit is what makes "stores are expansions" an equality instead
of an inequality with unexplained slack. -/

private def AccountedSpec (C : CostedTranspositionTable κ α σ) (s : σ × TranspositionAccount)
    (out : GraphSearchOutcome α (σ × TranspositionAccount)) : Prop :=
  out.state.2.stores = s.2.stores + out.work ∧
    s.2.probes + out.work ≤ out.state.2.probes ∧
    C.tableSize s.1 ≤ C.tableSize out.state.1 ∧
    C.tableSize out.state.1 ≤ C.tableSize s.1 + out.work ∧ s.2.steps ≤ out.state.2.steps

private def RawAccountedSpec (C : CostedTranspositionTable κ α σ) (s : σ × TranspositionAccount)
    (out : GraphSearchOutcome α (σ × TranspositionAccount)) : Prop :=
  out.state.2.stores + 1 = s.2.stores + out.work ∧
    s.2.probes + out.work ≤ out.state.2.probes + 1 ∧
    C.tableSize s.1 ≤ C.tableSize out.state.1 ∧
    C.tableSize out.state.1 + 1 ≤ C.tableSize s.1 + out.work ∧
    s.2.steps ≤ out.state.2.steps ∧ 1 ≤ out.work

omit [BoundedOrder α] in
private theorem alphaBetaSoftGraphList_true_accounted {C : CostedTranspositionTable κ α σ}
    {child : κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)} (qs : List κ)
    (h : ∀ q ∈ qs, ∀ {a b : α} {s : σ × TranspositionAccount},
      AccountedSpec C s (child q a b s)) :
    ∀ {a b m : α} {s : σ × TranspositionAccount},
      AccountedSpec C s (alphaBetaSoftGraphList true child a b m qs s) := by
  induction qs with
  | nil => intro a b m s; exact ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons q qs ih =>
      intro a b m s
      have hc := h q (by simp) (a := max m a) (b := b) (s := s)
      by_cases hstop : b ≤ max m (child q (max m a) b s).value
      · simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte]
        exact hc
      · have hr := ih (fun u hu => h u (List.mem_cons_of_mem q hu)) (a := a) (b := b)
          (m := max m (child q (max m a) b s).value) (s := (child q (max m a) b s).state)
        simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5⟩ := hc
        obtain ⟨g1, g2, g3, g4, g5⟩ := hr
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

omit [BoundedOrder α] in
private theorem alphaBetaSoftGraphList_false_accounted {C : CostedTranspositionTable κ α σ}
    {child : κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)} (qs : List κ)
    (h : ∀ q ∈ qs, ∀ {a b : α} {s : σ × TranspositionAccount},
      AccountedSpec C s (child q a b s)) :
    ∀ {a b m : α} {s : σ × TranspositionAccount},
      AccountedSpec C s (alphaBetaSoftGraphList false child a b m qs s) := by
  induction qs with
  | nil => intro a b m s; exact ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons q qs ih =>
      intro a b m s
      have hc := h q (by simp) (a := a) (b := min m b) (s := s)
      by_cases hstop : min m (child q a (min m b) s).value ≤ a
      · simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte]
        exact hc
      · have hr := ih (fun u hu => h u (List.mem_cons_of_mem q hu)) (a := a) (b := b)
          (m := min m (child q a (min m b) s).value) (s := (child q a (min m b) s).state)
        simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5⟩ := hc
        obtain ⟨g1, g2, g3, g4, g5⟩ := hr
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem graphExpand_accounted {C : CostedTranspositionTable κ α σ} {g : GameGraph κ α}
    {child : Bool → κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)}
    (h : ∀ (p : Bool) (q : κ) {a b : α} {s : σ × TranspositionAccount},
      AccountedSpec C s (child p q a b s))
    {p : Bool} {a b : α} {s : σ × TranspositionAccount} {x : κ} :
    RawAccountedSpec C s (graphExpand g child p a b s x) := by
  by_cases hsucc : g.successors x = []
  · simp [graphExpand, hsucc, RawAccountedSpec]
  · cases p
    · have hc := alphaBetaSoftGraphList_false_accounted (C := C) (child := child true)
        (g.successors x) (fun q _ => h true q) (a := a) (b := b) (m := ⊤) (s := s)
      simp only [graphExpand, hsucc, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
    · have hc := alphaBetaSoftGraphList_true_accounted (C := C) (child := child false)
        (g.successors x) (fun q _ => h false q) (a := a) (b := b) (m := ⊥) (s := s)
      simp only [graphExpand, hsucc, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

omit [BoundedOrder α] in
private theorem withTranspositionCosted_accounted {C : CostedTranspositionTable κ α σ}
    {k : TranspositionKey κ} {a b : α} {s : σ × TranspositionAccount}
    {raw : α → α → σ × TranspositionAccount → GraphSearchOutcome α (σ × TranspositionAccount)}
    (hraw : ∀ {x y : α} {t : σ × TranspositionAccount}, RawAccountedSpec C t (raw x y t)) :
    AccountedSpec C s (withTranspositionCosted C k a b s raw) := by
  simp only [withTranspositionCosted]
  split_ifs with h1 h2 h3
  · exact ⟨rfl, by simp [TranspositionAccount.afterProbe], le_rfl, le_rfl,
      by simp [TranspositionAccount.afterProbe]⟩
  · exact ⟨rfl, by simp [TranspositionAccount.afterProbe], le_rfl, le_rfl,
      by simp [TranspositionAccount.afterProbe]⟩
  · exact ⟨rfl, by simp [TranspositionAccount.afterProbe], le_rfl, le_rfl,
      by simp [TranspositionAccount.afterProbe]⟩
  · have hr := hraw (x := max a (C.ops.lookup s.1 k).lo)
      (y := min b (C.ops.lookup s.1 k).hi)
      (t := (s.1, s.2.afterProbe (C.lookupSteps s.1 k)))
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
    have hstore := C.tableSize_store
      (raw (max a (C.ops.lookup s.1 k).lo) (min b (C.ops.lookup s.1 k).hi)
        (s.1, s.2.afterProbe (C.lookupSteps s.1 k))).state.1 k
      ((C.ops.lookup s.1 k).refine (max a (C.ops.lookup s.1 k).lo)
        (min b (C.ops.lookup s.1 k).hi)
        (raw (max a (C.ops.lookup s.1 k).lo) (min b (C.ops.lookup s.1 k).hi)
          (s.1, s.2.afterProbe (C.lookupSteps s.1 k))).value)
    simp only [TranspositionAccount.afterProbe, TranspositionAccount.afterStore]
      at h1 h2 h3 h4 h5 h6 hstore ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem alphaBetaSoftCosted_accounted (C : CostedTranspositionTable κ α σ)
    (g : GameGraph κ α) (n : ℕ) :
    ∀ {p : Bool} {a b : α} {s : σ × TranspositionAccount} {x : κ},
      AccountedSpec C s (alphaBetaSoftCosted C g n p a b s x) := by
  induction n with
  | zero =>
      intro p a b s x
      refine withTranspositionCosted_accounted ?_
      intro y z t
      exact ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ n ih =>
      intro p a b s x
      refine withTranspositionCosted_accounted ?_
      intro y z t
      exact graphExpand_accounted (fun p' q => ih)

/-! The step bound goes through an invariant rather than a sum. Fix a cap `N` that the finished
table doesn't exceed. A probe or store adds one operation and at most the operation bound at `N`,
since the table it runs on is no larger than the final one; scans and expansions only thread that
fact through their children. Nobody has to know `N` in advance, because the lemmas take the
finished size as a hypothesis. -/

private def StepsWithin (C : CostedTranspositionTable κ α σ) (N : ℕ)
    (s : σ × TranspositionAccount) : Prop :=
  s.2.steps ≤ (s.2.probes + s.2.stores) * C.stepBound N

omit [LinearOrder α] [BoundedOrder α] in
private theorem StepsWithin.afterProbe {C : CostedTranspositionTable κ α σ} {N : ℕ}
    {s : σ × TranspositionAccount} {k : TranspositionKey κ} (h : StepsWithin C N s)
    (hN : C.tableSize s.1 ≤ N) :
    StepsWithin C N (s.1, s.2.afterProbe (C.lookupSteps s.1 k)) := by
  have hc := le_trans (C.lookupSteps_le s.1 k) (C.stepBound_mono hN)
  have hring : (s.2.probes + 1 + s.2.stores) * C.stepBound N =
      (s.2.probes + s.2.stores) * C.stepBound N + C.stepBound N := by ring
  simp only [StepsWithin, TranspositionAccount.afterProbe] at h ⊢
  omega

omit [LinearOrder α] [BoundedOrder α] in
private theorem StepsWithin.afterStore {C : CostedTranspositionTable κ α σ} {N : ℕ}
    {s : σ × TranspositionAccount} {k : TranspositionKey κ} {e : TranspositionBounds α} {t : σ}
    (h : StepsWithin C N s) (hN : C.tableSize s.1 ≤ N) :
    StepsWithin C N (t, s.2.afterStore (C.storeSteps s.1 k e)) := by
  have hc := le_trans (C.storeSteps_le s.1 k e) (C.stepBound_mono hN)
  have hring : (s.2.probes + (s.2.stores + 1)) * C.stepBound N =
      (s.2.probes + s.2.stores) * C.stepBound N + C.stepBound N := by ring
  simp only [StepsWithin, TranspositionAccount.afterStore] at h ⊢
  omega

omit [BoundedOrder α] in
private theorem alphaBetaSoftGraphList_true_steps {C : CostedTranspositionTable κ α σ} {N : ℕ}
    {child : κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)} (qs : List κ)
    (hacc : ∀ q ∈ qs, ∀ {a b : α} {s : σ × TranspositionAccount},
      AccountedSpec C s (child q a b s))
    (hP : ∀ q ∈ qs, ∀ {a b : α} {s : σ × TranspositionAccount}, StepsWithin C N s →
      C.tableSize (child q a b s).state.1 ≤ N → StepsWithin C N (child q a b s).state) :
    ∀ {a b m : α} {s : σ × TranspositionAccount}, StepsWithin C N s →
      C.tableSize (alphaBetaSoftGraphList true child a b m qs s).state.1 ≤ N →
        StepsWithin C N (alphaBetaSoftGraphList true child a b m qs s).state := by
  induction qs with
  | nil => intro a b m s hs _; exact hs
  | cons q qs ih =>
      intro a b m s hs hN
      by_cases hstop : b ≤ max m (child q (max m a) b s).value
      · simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte] at hN ⊢
        exact hP q (by simp) hs hN
      · have hrestAcc := alphaBetaSoftGraphList_true_accounted (C := C) (child := child) qs
          (fun u hu => hacc u (List.mem_cons_of_mem q hu)) (a := a) (b := b)
          (m := max m (child q (max m a) b s).value) (s := (child q (max m a) b s).state)
        simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte] at hN ⊢
        refine ih (fun u hu => hacc u (List.mem_cons_of_mem q hu))
          (fun u hu => hP u (List.mem_cons_of_mem q hu)) ?_ hN
        exact hP q (by simp) hs (le_trans hrestAcc.2.2.1 hN)

omit [BoundedOrder α] in
private theorem alphaBetaSoftGraphList_false_steps {C : CostedTranspositionTable κ α σ} {N : ℕ}
    {child : κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)} (qs : List κ)
    (hacc : ∀ q ∈ qs, ∀ {a b : α} {s : σ × TranspositionAccount},
      AccountedSpec C s (child q a b s))
    (hP : ∀ q ∈ qs, ∀ {a b : α} {s : σ × TranspositionAccount}, StepsWithin C N s →
      C.tableSize (child q a b s).state.1 ≤ N → StepsWithin C N (child q a b s).state) :
    ∀ {a b m : α} {s : σ × TranspositionAccount}, StepsWithin C N s →
      C.tableSize (alphaBetaSoftGraphList false child a b m qs s).state.1 ≤ N →
        StepsWithin C N (alphaBetaSoftGraphList false child a b m qs s).state := by
  induction qs with
  | nil => intro a b m s hs _; exact hs
  | cons q qs ih =>
      intro a b m s hs hN
      by_cases hstop : min m (child q a (min m b) s).value ≤ a
      · simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte] at hN ⊢
        exact hP q (by simp) hs hN
      · have hrestAcc := alphaBetaSoftGraphList_false_accounted (C := C) (child := child) qs
          (fun u hu => hacc u (List.mem_cons_of_mem q hu)) (a := a) (b := b)
          (m := min m (child q a (min m b) s).value) (s := (child q a (min m b) s).state)
        simp only [alphaBetaSoftGraphList, hstop, ↓reduceIte] at hN ⊢
        refine ih (fun u hu => hacc u (List.mem_cons_of_mem q hu))
          (fun u hu => hP u (List.mem_cons_of_mem q hu)) ?_ hN
        exact hP q (by simp) hs (le_trans hrestAcc.2.2.1 hN)

private theorem graphExpand_steps {C : CostedTranspositionTable κ α σ} {N : ℕ}
    {g : GameGraph κ α}
    {child : Bool → κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)}
    (hacc : ∀ (p : Bool) (q : κ) {a b : α} {s : σ × TranspositionAccount},
      AccountedSpec C s (child p q a b s))
    (hP : ∀ (p : Bool) (q : κ) {a b : α} {s : σ × TranspositionAccount}, StepsWithin C N s →
      C.tableSize (child p q a b s).state.1 ≤ N → StepsWithin C N (child p q a b s).state)
    {p : Bool} {a b : α} {s : σ × TranspositionAccount} {x : κ} (hs : StepsWithin C N s)
    (hN : C.tableSize (graphExpand g child p a b s x).state.1 ≤ N) :
    StepsWithin C N (graphExpand g child p a b s x).state := by
  by_cases hsucc : g.successors x = []
  · simp only [graphExpand, hsucc, ↓reduceIte]; exact hs
  · cases p
    · simp only [graphExpand, hsucc, ↓reduceIte] at hN ⊢
      exact alphaBetaSoftGraphList_false_steps (g.successors x) (fun q _ => hacc true q)
        (fun q _ => hP true q) hs hN
    · simp only [graphExpand, hsucc, ↓reduceIte] at hN ⊢
      exact alphaBetaSoftGraphList_true_steps (g.successors x) (fun q _ => hacc false q)
        (fun q _ => hP false q) hs hN

omit [BoundedOrder α] in
private theorem withTranspositionCosted_steps {C : CostedTranspositionTable κ α σ} {N : ℕ}
    {k : TranspositionKey κ} {a b : α} {s : σ × TranspositionAccount}
    {raw : α → α → σ × TranspositionAccount → GraphSearchOutcome α (σ × TranspositionAccount)}
    (hacc : ∀ {x y : α} {t : σ × TranspositionAccount}, RawAccountedSpec C t (raw x y t))
    (hP : ∀ {x y : α} {t : σ × TranspositionAccount}, StepsWithin C N t →
      C.tableSize (raw x y t).state.1 ≤ N → StepsWithin C N (raw x y t).state)
    (hs : StepsWithin C N s)
    (hN : C.tableSize (withTranspositionCosted C k a b s raw).state.1 ≤ N) :
    StepsWithin C N (withTranspositionCosted C k a b s raw).state := by
  simp only [withTranspositionCosted] at hN ⊢
  split_ifs at hN ⊢
  · exact hs.afterProbe hN
  · exact hs.afterProbe hN
  · exact hs.afterProbe hN
  · have hr := hacc (x := max a (C.ops.lookup s.1 k).lo)
      (y := min b (C.ops.lookup s.1 k).hi)
      (t := (s.1, s.2.afterProbe (C.lookupSteps s.1 k)))
    have hstore := (C.tableSize_store
      (raw (max a (C.ops.lookup s.1 k).lo) (min b (C.ops.lookup s.1 k).hi)
        (s.1, s.2.afterProbe (C.lookupSteps s.1 k))).state.1 k
      ((C.ops.lookup s.1 k).refine (max a (C.ops.lookup s.1 k).lo)
        (min b (C.ops.lookup s.1 k).hi)
        (raw (max a (C.ops.lookup s.1 k).lo) (min b (C.ops.lookup s.1 k).hi)
          (s.1, s.2.afterProbe (C.lookupSteps s.1 k))).value)).1
    have hrawN : C.tableSize (raw (max a (C.ops.lookup s.1 k).lo)
        (min b (C.ops.lookup s.1 k).hi)
        (s.1, s.2.afterProbe (C.lookupSteps s.1 k))).state.1 ≤ N := le_trans hstore hN
    have hsN : C.tableSize s.1 ≤ N := le_trans hr.2.2.1 hrawN
    exact (hP (hs.afterProbe hsN) hrawN).afterStore hrawN

private theorem alphaBetaSoftCosted_steps (C : CostedTranspositionTable κ α σ) (g : GameGraph κ α)
    (n : ℕ) (N : ℕ) :
    ∀ {p : Bool} {a b : α} {s : σ × TranspositionAccount} {x : κ}, StepsWithin C N s →
      C.tableSize (alphaBetaSoftCosted C g n p a b s x).state.1 ≤ N →
        StepsWithin C N (alphaBetaSoftCosted C g n p a b s x).state := by
  induction n with
  | zero =>
      intro p a b s x hs hN
      refine withTranspositionCosted_steps ?_ ?_ hs hN
      · intro y z t; exact ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      · intro y z t ht _; exact ht
  | succ n ih =>
      intro p a b s x hs hN
      refine withTranspositionCosted_steps ?_ ?_ hs hN
      · intro y z t
        exact graphExpand_accounted (fun p' q => alphaBetaSoftCosted_accounted C g n)
      · intro y z t ht hNt
        exact graphExpand_steps (fun p' q => alphaBetaSoftCosted_accounted C g n)
          (fun p' q => ih) ht hNt

/-- **Stores are exactly the expansions.** This isn't a bound that happens to be tight. Every unit
of work comes from a probe the table couldn't answer, and every such probe writes exactly one
entry before it returns, whatever the window or starting table may be. -/
theorem alphaBetaSoftCosted_stores (C : CostedTranspositionTable κ α σ) (g : GameGraph κ α)
    (n : ℕ) (p : Bool) (a b : α) (s : σ × TranspositionAccount) (x : κ) :
    (alphaBetaSoftCosted C g n p a b s x).state.2.stores =
      s.2.stores + (alphaBetaSoftCosted C g n p a b s x).work :=
  (alphaBetaSoftCosted_accounted C g n).1

/-- **Every expansion was probed first.** The gap between probes and expansions is the number of
hits, and nothing in the search keeps that gap small for a warm table. That's why the total-cost
statements keep probes as a separate currency. -/
theorem alphaBetaSoftCosted_work_le_probes (C : CostedTranspositionTable κ α σ)
    (g : GameGraph κ α) (n : ℕ) (p : Bool) (a b : α) (s : σ × TranspositionAccount) (x : κ) :
    s.2.probes + (alphaBetaSoftCosted C g n p a b s x).work ≤
      (alphaBetaSoftCosted C g n p a b s x).state.2.probes :=
  (alphaBetaSoftCosted_accounted C g n).2.1

/-- **A costed table only grows during a search.** It grows by at most one entry per expansion,
because replacements don't add entries and hits don't store. The first half is the field eviction
doesn't satisfy, not a fact about caches in general. -/
theorem alphaBetaSoftCosted_tableSize (C : CostedTranspositionTable κ α σ) (g : GameGraph κ α)
    (n : ℕ) (p : Bool) (a b : α) (s : σ × TranspositionAccount) (x : κ) :
    C.tableSize s.1 ≤ C.tableSize (alphaBetaSoftCosted C g n p a b s x).state.1 ∧
      C.tableSize (alphaBetaSoftCosted C g n p a b s x).state.1 ≤
        C.tableSize s.1 + (alphaBetaSoftCosted C g n p a b s x).work :=
  ⟨(alphaBetaSoftCosted_accounted C g n).2.2.1,
    (alphaBetaSoftCosted_accounted C g n).2.2.2.1⟩

/-- **The total table cost of a search, for any costed table.** Steps are at most the operations
the run actually performed — one lookup per probe and one store per expansion — times the operation
bound at a size no table in the run exceeds. Validity, soundness, and a nonempty window are all
absent, because this is accounting rather than correctness: a search from a nonsense table still
pays for its operations in exactly this way. -/
theorem alphaBetaSoftCosted_steps_le (C : CostedTranspositionTable κ α σ) (g : GameGraph κ α)
    (n : ℕ) (p : Bool) (a b : α) (t : σ) (x : κ) :
    (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.2.steps ≤
      ((alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.2.probes +
          (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).work) *
        C.stepBound (C.tableSize t +
          (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).work) := by
  have hacc := alphaBetaSoftCosted_accounted C g n (p := p) (a := a) (b := b)
    (s := (t, TranspositionAccount.zero)) (x := x)
  have hsteps := alphaBetaSoftCosted_steps C g n
    (C.tableSize t + (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).work)
    (p := p) (a := a) (b := b) (s := (t, TranspositionAccount.zero)) (x := x)
    (by simp [StepsWithin, TranspositionAccount.zero]) hacc.2.2.2.1
  have hstores : (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.2.stores =
      (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).work := by
    simpa [TranspositionAccount.zero] using hacc.1
  unfold StepsWithin at hsteps
  rwa [hstores] at hsteps

/-- **Total table cost at the finished table's size.** This is the form the invariant proves
directly. The version above trades a little slack for a size a caller can bound before running
anything, which is the form the uncached comparison uses. -/
theorem alphaBetaSoftCosted_steps_le_final (C : CostedTranspositionTable κ α σ)
    (g : GameGraph κ α) (n : ℕ) (p : Bool) (a b : α) (t : σ) (x : κ) :
    (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.2.steps ≤
      ((alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.2.probes +
          (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).work) *
        C.stepBound (C.tableSize
          (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.1) := by
  have hacc := alphaBetaSoftCosted_accounted C g n (p := p) (a := a) (b := b)
    (s := (t, TranspositionAccount.zero)) (x := x)
  have hsteps := alphaBetaSoftCosted_steps C g n
    (C.tableSize (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.1)
    (p := p) (a := a) (b := b) (s := (t, TranspositionAccount.zero)) (x := x)
    (by simp [StepsWithin, TranspositionAccount.zero]) le_rfl
  have hstores : (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.2.stores =
      (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).work := by
    simpa [TranspositionAccount.zero] using hacc.1
  unfold StepsWithin at hsteps
  rwa [hstores] at hsteps

end AccountedSearch

section Probes

variable {κ : Type u} {α : Type v} {σ : Type w} {τ : Type w'} [LinearOrder α] [BoundedOrder α]

/-! The total theorem is only as useful as the caller's grip on probes. The upper bound reuses the
work theorem's shadowing idea rather than that theorem itself, since work has forgotten the hits by
the time it's stated. Fishburn's relation determines which children a node visits, up to nesting of
the windows, so the cached node visits a prefix of the uncached node's children. A probe the table
answers costs one here and zero there, and the uncached call shadowing it always visits at least
one position. -/

omit [BoundedOrder α] in
private theorem alphaBetaSoftGraphList_true_probes_le {P : σ × TranspositionAccount → Prop}
    {childC : κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)}
    {childU : κ → α → α → τ → GraphSearchOutcome α τ} {v : κ → α} (qs : List κ)
    (hC : ∀ q ∈ qs, ∀ {a b : α} {s : σ × TranspositionAccount}, a < b → P s →
      Fishburn a b (v q) (childC q a b s).value ∧ P (childC q a b s).state)
    (hU : ∀ q ∈ qs, ∀ {a b : α} {t : τ}, a < b → Fishburn a b (v q) (childU q a b t).value)
    (hW : ∀ q ∈ qs, ∀ {aC bC aU bU : α} {s : σ × TranspositionAccount} {t : τ},
      aU ≤ aC → bC ≤ bU → aC < bC → P s →
        (childC q aC bC s).state.2.probes ≤ s.2.probes + (childU q aU bU t).work) :
    ∀ {aC bC mC aU bU mU : α} {s : σ × TranspositionAccount} {t : τ},
      max mU aU ≤ max mC aC → bC ≤ bU → max mC aC < bC → P s →
        (alphaBetaSoftGraphList true childC aC bC mC qs s).state.2.probes ≤
            s.2.probes + (alphaBetaSoftGraphList true childU aU bU mU qs t).work ∧
          P (alphaBetaSoftGraphList true childC aC bC mC qs s).state := by
  induction qs with
  | nil => intro aC bC mC aU bU mU s t _ _ _ hs; simp [alphaBetaSoftGraphList, hs]
  | cons q qs ih =>
      intro aC bC mC aU bU mU s t hle hb hlt hs
      have hltU : max mU aU < bU := by order_grind
      have hc := hC q (by simp) hlt hs
      have hu := hU q (by simp) (t := t) hltU
      have hw := hW q (by simp) (t := t) hle hb hlt hs
      by_cases hstopC : bC ≤ max mC (childC q (max mC aC) bC s).value
      · by_cases hstopU : bU ≤ max mU (childU q (max mU aU) bU t).value
        · simp only [alphaBetaSoftGraphList, hstopC, hstopU, ↓reduceIte]; exact ⟨hw, hc.2⟩
        · simp only [alphaBetaSoftGraphList, hstopC, hstopU, ↓reduceIte]; exact ⟨by omega, hc.2⟩
      · have hstopU : ¬ bU ≤ max mU (childU q (max mU aU) bU t).value := by
          have hcf := hc.1
          clear hw hc hC hU hW ih
          unfold Fishburn at hcf hu
          order_grind
        have hnext : max (max mU (childU q (max mU aU) bU t).value) aU ≤
            max (max mC (childC q (max mC aC) bC s).value) aC := by
          have hcf := hc.1
          have huf := hU q (by simp) (t := t) hltU
          clear hw hc hC hU hW ih hu
          unfold Fishburn at hcf huf
          order_grind
        have hlt' : max (max mC (childC q (max mC aC) bC s).value) aC < bC := by
          clear hw hc hC hU hW ih hu hnext hstopU
          order_grind
        have hrest := ih (fun u hu => hC u (List.mem_cons_of_mem q hu))
          (fun u hu => hU u (List.mem_cons_of_mem q hu))
          (fun u hu => hW u (List.mem_cons_of_mem q hu))
          (t := (childU q (max mU aU) bU t).state) hnext hb hlt' hc.2
        simp only [alphaBetaSoftGraphList, hstopC, hstopU, ↓reduceIte]
        exact ⟨by omega, hrest.2⟩

omit [BoundedOrder α] in
private theorem alphaBetaSoftGraphList_false_probes_le {P : σ × TranspositionAccount → Prop}
    {childC : κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)}
    {childU : κ → α → α → τ → GraphSearchOutcome α τ} {v : κ → α} (qs : List κ)
    (hC : ∀ q ∈ qs, ∀ {a b : α} {s : σ × TranspositionAccount}, a < b → P s →
      Fishburn a b (v q) (childC q a b s).value ∧ P (childC q a b s).state)
    (hU : ∀ q ∈ qs, ∀ {a b : α} {t : τ}, a < b → Fishburn a b (v q) (childU q a b t).value)
    (hW : ∀ q ∈ qs, ∀ {aC bC aU bU : α} {s : σ × TranspositionAccount} {t : τ},
      aU ≤ aC → bC ≤ bU → aC < bC → P s →
        (childC q aC bC s).state.2.probes ≤ s.2.probes + (childU q aU bU t).work) :
    ∀ {aC bC mC aU bU mU : α} {s : σ × TranspositionAccount} {t : τ},
      aU ≤ aC → min mC bC ≤ min mU bU → aC < min mC bC → P s →
        (alphaBetaSoftGraphList false childC aC bC mC qs s).state.2.probes ≤
            s.2.probes + (alphaBetaSoftGraphList false childU aU bU mU qs t).work ∧
          P (alphaBetaSoftGraphList false childC aC bC mC qs s).state := by
  induction qs with
  | nil => intro aC bC mC aU bU mU s t _ _ _ hs; simp [alphaBetaSoftGraphList, hs]
  | cons q qs ih =>
      intro aC bC mC aU bU mU s t ha hle hlt hs
      have hltU : aU < min mU bU := by order_grind
      have hc := hC q (by simp) hlt hs
      have hu := hU q (by simp) (t := t) hltU
      have hw := hW q (by simp) (t := t) ha hle hlt hs
      by_cases hstopC : min mC (childC q aC (min mC bC) s).value ≤ aC
      · by_cases hstopU : min mU (childU q aU (min mU bU) t).value ≤ aU
        · simp only [alphaBetaSoftGraphList, hstopC, hstopU, ↓reduceIte]; exact ⟨hw, hc.2⟩
        · simp only [alphaBetaSoftGraphList, hstopC, hstopU, ↓reduceIte]; exact ⟨by omega, hc.2⟩
      · have hstopU : ¬ min mU (childU q aU (min mU bU) t).value ≤ aU := by
          have hcf := hc.1
          clear hw hc hC hU hW ih
          unfold Fishburn at hcf hu
          order_grind
        have hnext : min (min mC (childC q aC (min mC bC) s).value) bC ≤
            min (min mU (childU q aU (min mU bU) t).value) bU := by
          have hcf := hc.1
          have huf := hU q (by simp) (t := t) hltU
          clear hw hc hC hU hW ih hu
          unfold Fishburn at hcf huf
          order_grind
        have hlt' : aC < min (min mC (childC q aC (min mC bC) s).value) bC := by
          clear hw hc hC hU hW ih hu hnext hstopU
          order_grind
        have hrest := ih (fun u hu => hC u (List.mem_cons_of_mem q hu))
          (fun u hu => hU u (List.mem_cons_of_mem q hu))
          (fun u hu => hW u (List.mem_cons_of_mem q hu))
          (t := (childU q aU (min mU bU) t).state) ha hnext hlt' hc.2
        simp only [alphaBetaSoftGraphList, hstopC, hstopU, ↓reduceIte]
        exact ⟨by omega, hrest.2⟩

private theorem graphExpand_probes_le {P : σ × TranspositionAccount → Prop}
    {g : GameGraph κ α} {n : ℕ}
    {childC : Bool → κ → α → α → σ × TranspositionAccount →
      GraphSearchOutcome α (σ × TranspositionAccount)}
    {childU : Bool → κ → α → α → τ → GraphSearchOutcome α τ}
    (hC : ∀ (p : Bool) (q : κ) {a b : α} {s : σ × TranspositionAccount}, a < b → P s →
      Fishburn a b (graphValue g n p q) (childC p q a b s).value ∧ P (childC p q a b s).state)
    (hU : ∀ (p : Bool) (q : κ) {a b : α} {t : τ}, a < b →
      Fishburn a b (graphValue g n p q) (childU p q a b t).value)
    (hW : ∀ (p : Bool) (q : κ) {aC bC aU bU : α} {s : σ × TranspositionAccount} {t : τ},
      aU ≤ aC → bC ≤ bU → aC < bC → P s →
        (childC p q aC bC s).state.2.probes ≤ s.2.probes + (childU p q aU bU t).work)
    {p : Bool} {aC bC aU bU : α} {s : σ × TranspositionAccount} {t : τ} {x : κ}
    (ha : aU ≤ aC) (hb : bC ≤ bU) (hlt : aC < bC) (hs : P s) :
    (graphExpand g childC p aC bC s x).state.2.probes + 1 ≤
      s.2.probes + (graphExpand g childU p aU bU t x).work := by
  by_cases hsucc : g.successors x = []
  · simp [graphExpand, hsucc]
  · cases p
    · have h := (alphaBetaSoftGraphList_false_probes_le (childC := childC true)
        (childU := childU true) (g.successors x) (fun q _ => hC true q)
        (fun q _ => hU true q) (fun q _ => hW true q) (aC := aC) (bC := bC) (mC := ⊤)
        (aU := aU) (bU := bU) (mU := ⊤) (t := t) ha (by simpa using hb) (by simpa using hlt) hs).1
      simp [graphExpand, hsucc]
      omega
    · have h := (alphaBetaSoftGraphList_true_probes_le (childC := childC false)
        (childU := childU false) (g.successors x) (fun q _ => hC false q)
        (fun q _ => hU false q) (fun q _ => hW false q) (aC := aC) (bC := bC) (mC := ⊥)
        (aU := aU) (bU := bU) (mU := ⊥) (t := t) (by simpa using ha) hb (by simpa using hlt) hs).1
      simp [graphExpand, hsucc]
      omega

private theorem one_le_graphExpand_work {g : GameGraph κ α}
    {child : Bool → κ → α → α → τ → GraphSearchOutcome α τ} (p : Bool) (a b : α) (t : τ)
    (x : κ) : 1 ≤ (graphExpand g child p a b t x).work := by
  by_cases hsucc : g.successors x = []
  · simp [graphExpand, hsucc]
  · cases p <;> simp [graphExpand, hsucc]

private theorem withTranspositionCosted_probes_le {C : CostedTranspositionTable κ α σ}
    {g : GameGraph κ α} {k : TranspositionKey κ} {a b : α} {s : σ × TranspositionAccount}
    {W : ℕ}
    {raw : α → α → σ × TranspositionAccount → GraphSearchOutcome α (σ × TranspositionAccount)}
    (hab : a < b) (hvalid : C.ops.Valid g s.1) (hW : 1 ≤ W)
    (hraw : ∀ {x y : α} {t : σ × TranspositionAccount}, a ≤ x → y ≤ b → x < y →
      C.ops.Valid g t.1 → (raw x y t).state.2.probes + 1 ≤ t.2.probes + W) :
    (withTranspositionCosted C k a b s raw).state.2.probes ≤ s.2.probes + W := by
  have hk := hvalid k
  simp only [withTranspositionCosted]
  split_ifs with hexact hhi hlo
  · simp [TranspositionAccount.afterProbe]; omega
  · simp [TranspositionAccount.afterProbe]; omega
  · simp [TranspositionAccount.afterProbe]; omega
  · have hlt := narrowed_window_lt hab hk.1 hk.2 hexact hhi hlo
    have hr := hraw (le_max_left _ _) (min_le_left _ _) hlt
      (t := (s.1, s.2.afterProbe (C.lookupSteps s.1 k))) hvalid
    simp only [TranspositionAccount.afterProbe, TranspositionAccount.afterStore] at hr ⊢
    omega

/-- **A valid table never probes more than the uncached search expands, even at a nested window.**
Hits are included. The uncached traversal shadows the cached one child by child, just as it does for
expansions, and a position the table answers is still a position the uncached search has to visit.
That one observation is why this statement can be about probes rather than work. -/
theorem alphaBetaSoftCosted_probes_le_alphaBetaSoftUncached_of_nested
    {C : CostedTranspositionTable κ α σ} (hsound : C.ops.StoreSound) (g : GameGraph κ α)
    (n : ℕ) :
    ∀ {p : Bool} {aC bC aU bU : α} {s : σ × TranspositionAccount} {x : κ},
      aU ≤ aC → bC ≤ bU → aC < bC → C.ops.Valid g s.1 →
        (alphaBetaSoftCosted C g n p aC bC s x).state.2.probes ≤
          s.2.probes + (alphaBetaSoftUncached g n p aU bU x).work := by
  induction n with
  | zero =>
      intro p aC bC aU bU s x _ _ hlt hvalid
      refine withTranspositionCosted_probes_le hlt hvalid (by simp [alphaBetaSoftUncached]) ?_
      intro y z t _ _ _ _
      simp [alphaBetaSoftUncached]
  | succ n ih =>
      intro p aC bC aU bU s x ha hb hlt hvalid
      have hW : 1 ≤ (alphaBetaSoftUncached g (n + 1) p aU bU x).work :=
        one_le_graphExpand_work p aU bU () x
      refine withTranspositionCosted_probes_le hlt hvalid hW ?_
      intro y z t hay hyb hyz ht
      exact graphExpand_probes_le (P := fun u : σ × TranspositionAccount => C.ops.Valid g u.1)
        (g := g) (n := n)
        (childC := fun p' q y z u => alphaBetaSoftCosted C g n p' y z u q)
        (childU := fun p' q y z _ => alphaBetaSoftUncached g n p' y z q)
        (fun p' q {a b s} h hs => alphaBetaSoftCosted_correct hsound h hs)
        (fun p' q {a b t} h => alphaBetaSoftUncached_fishburn h)
        (fun p' q => ih) (p := p) (x := x) (t := ())
        (le_trans ha hay) (le_trans hyb hb) hyz ht

/-- **Probes don't exceed uncached expansions at the same window.** A valid warm table can expand
more than a cold one, but it can't probe past the uncached baseline either. The starting account is
allowed to be nonzero, and the statement bounds only the probes this call adds. -/
theorem alphaBetaSoftCosted_probes_le_alphaBetaSoftUncached {C : CostedTranspositionTable κ α σ}
    (hsound : C.ops.StoreSound) {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {s : σ × TranspositionAccount} {x : κ} (hab : a < b) (hvalid : C.ops.Valid g s.1) :
    (alphaBetaSoftCosted C g n p a b s x).state.2.probes ≤
      s.2.probes + (alphaBetaSoftUncached g n p a b x).work :=
  alphaBetaSoftCosted_probes_le_alphaBetaSoftUncached_of_nested hsound g n le_rfl le_rfl hab hvalid

/-- **Total table cost against the uncached baseline, for any costed table.** Write `U` for the
uncached expansions. At most `U` probes and at most `U` stores happen, no table in the run has more
than the initial entries plus `U`, and the steps are at most `2 * U` operations at that size.
Validity is needed here and wasn't in the run's own accounting, because it's what keeps a warm
table from sending the search somewhere the uncached one never goes. -/
theorem alphaBetaSoftCosted_steps_le_alphaBetaSoftUncached {C : CostedTranspositionTable κ α σ}
    (hsound : C.ops.StoreSound) {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α} {t : σ}
    {x : κ} (hab : a < b) (hvalid : C.ops.Valid g t) :
    (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.2.steps ≤
      2 * (alphaBetaSoftUncached g n p a b x).work *
        C.stepBound (C.tableSize t + (alphaBetaSoftUncached g n p a b x).work) := by
  have hsteps := alphaBetaSoftCosted_steps_le C g n p a b t x
  have hprobes := alphaBetaSoftCosted_probes_le_alphaBetaSoftUncached hsound (g := g) (n := n)
    (p := p) (s := (t, TranspositionAccount.zero)) (x := x) hab hvalid
  have hsim := alphaBetaSoftCosted_sim C g n (p := p) (a := a) (b := b) (s := t)
    (acc := TranspositionAccount.zero) (x := x)
  have hwork : (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).work ≤
      (alphaBetaSoftUncached g n p a b x).work := by
    rw [hsim.2.1]
    exact alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached hsound hab hvalid
  have hprobes' :
      (alphaBetaSoftCosted C g n p a b (t, TranspositionAccount.zero) x).state.2.probes ≤
        (alphaBetaSoftUncached g n p a b x).work := by
    simpa [TranspositionAccount.zero] using hprobes
  refine le_trans hsteps (Nat.mul_le_mul (by omega) ?_)
  exact C.stepBound_mono (by omega)

end Probes

section AvlTable

variable {κ : Type u} {α : Type v} [LinearOrder κ] [LinearOrder α] [BoundedOrder α]

/-- **Lexicographic order on transposition keys.** When positions are linearly ordered, keys compare
first by exact remaining depth, then by player, and only then by position. The AVL traversal counts
one such comparison as one unit, following the counted AVL model; it doesn't unfold the cost of
comparing positions themselves. -/
instance instLinearOrderTranspositionKey : LinearOrder (TranspositionKey κ) :=
  LinearOrder.lift' (fun k => toLex (k.depth, toLex (k.player, k.position))) fun a b h => by
    simp only [toLex_inj, Prod.mk.injEq] at h
    cases a; cases b; simp_all

/-- **One entry of an AVL transposition table.** An entry pairs an exact-depth key with the bounds
currently stored for it. Ordering of the tree is by the key alone, which is why this isn't simply
ATLAS's ordered-set insertion on entries: two entries with one key and different bounds must occupy
one place, not two. -/
abbrev AvlTranspositionEntry (κ : Type u) (α : Type v) :=
  TranspositionKey κ × TranspositionBounds α

/-- **Ordered keys in an AVL entry tree.** The inorder traversal's keys are strictly increasing.
Stating order through inorder lets ATLAS's exact inorder preservation under rebalancing carry the
map proofs, without checking rotations again. -/
def AvlTranspositionTable.OrderedTree (t : AvlTree.Tree (AvlTranspositionEntry κ α)) : Prop :=
  (AvlTree.inorder t).Pairwise fun a b => a.1 < b.1

/-- **A transposition table in ATLAS's AVL tree.** The table bundles an AVL tree of key-bound
entries with the three facts its operations need: inorder keys are strictly increasing,
cached heights are correct, and sibling heights differ by at most one. Bundling them makes
lookup and store total on the table type and makes the logarithmic bounds unconditional. The
tree, rebalancing, cached heights, and height bound are ATLAS's; only the keyed traversal
below is new. -/
structure AvlTranspositionTable (κ : Type u) (α : Type v) [LinearOrder κ] where
  /-- The AVL tree holding one entry per key. -/
  tree : AvlTree.Tree (AvlTranspositionEntry κ α)
  /-- Inorder keys are strictly increasing. -/
  ordered : AvlTranspositionTable.OrderedTree tree
  /-- Every cached height in the tree is correct. -/
  cacheCorrect : AvlTree.CacheCorrect tree
  /-- Sibling subtree heights differ by at most one throughout the tree. -/
  balanced : AvlTree.Balanced tree

/-- **Looking up a key in an AVL entry tree.** The empty tree gives the vacuous bounds. At a node,
the search follows the key comparison left or right, and an equal key returns the bounds stored
there. Bounds don't participate in the comparison. -/
def AvlTranspositionTable.lookupTree :
    AvlTree.Tree (AvlTranspositionEntry κ α) → TranspositionKey κ → TranspositionBounds α
  | .empty, _ => ⟨⊥, ⊤⟩
  | .node _ l e r, k =>
      if k < e.1 then AvlTranspositionTable.lookupTree l k
      else if e.1 < k then AvlTranspositionTable.lookupTree r k
      else e.2

/-- **Storing bounds in an AVL entry tree.** A missing key becomes a new leaf on the search path. A
present key keeps its node, cached height, and children, with only its bounds replaced; this equal
case is the whole reason the traversal can't be ordered-set insertion. Every recursive case rebuilds
through ATLAS's `AvlTree.balance`, so rotations and their invariant proofs aren't duplicated
here. -/
def AvlTranspositionTable.updateTree (k : TranspositionKey κ) (b : TranspositionBounds α) :
    AvlTree.Tree (AvlTranspositionEntry κ α) → AvlTree.Tree (AvlTranspositionEntry κ α)
  | .empty => AvlTree.mkNode .empty (k, b) .empty
  | .node c l e r =>
      if k < e.1 then AvlTree.balance (AvlTranspositionTable.updateTree k b l) e r
      else if e.1 < k then AvlTree.balance l e (AvlTranspositionTable.updateTree k b r)
      else .node c l (k, b) r

/-- **Counted lookup in an AVL entry tree.** Each nonempty node on the search path charges one visit
and one for each key comparison the traversal executes, exactly as `AvlTree.containsT` charges set
search. Returning stored or vacuous bounds is free. The theorem below says the returned bounds are
the plain lookup's, so this measures that program rather than a similar one. -/
def AvlTranspositionTable.lookupTreeT (k : TranspositionKey κ) :
    AvlTree.Tree (AvlTranspositionEntry κ α) → TimeM ℕ (TranspositionBounds α)
  | .empty => pure ⟨⊥, ⊤⟩
  | .node _ l e r => do
      TimeM.tick 1
      TimeM.tick 1
      if k < e.1 then AvlTranspositionTable.lookupTreeT k l
      else do
        TimeM.tick 1
        if e.1 < k then AvlTranspositionTable.lookupTreeT k r else pure e.2

/-- **Counted update of an AVL entry tree.** The traversal charges visits and executed key
comparisons as counted AVL insertion does, counted rebalancing charges its inspections and rebuilds,
and replacing bounds at an equal key charges one node rebuild. A new leaf is one counted smart
constructor. Cached-height reads and arithmetic remain free, following `AvlTree.Complexity`. -/
def AvlTranspositionTable.updateTreeT (k : TranspositionKey κ) (b : TranspositionBounds α) :
    AvlTree.Tree (AvlTranspositionEntry κ α) →
      TimeM ℕ (AvlTree.Tree (AvlTranspositionEntry κ α))
  | .empty => AvlTree.mkNodeT .empty (k, b) .empty
  | .node c l e r => do
      TimeM.tick 1
      TimeM.tick 1
      if k < e.1 then
        let nl ← AvlTranspositionTable.updateTreeT k b l
        AvlTree.balanceT nl e r
      else do
        TimeM.tick 1
        if e.1 < k then
          let nr ← AvlTranspositionTable.updateTreeT k b r
          AvlTree.balanceT l e nr
        else do
          TimeM.tick 1
          pure (.node c l (k, b) r)

/-- **Counted AVL lookup returns the plain lookup.** No order, balance, or cache hypothesis is
needed; the counted traversal takes the same branches and only adds ticks. -/
@[simp] theorem AvlTranspositionTable.ret_lookupTreeT (k : TranspositionKey κ)
    (t : AvlTree.Tree (AvlTranspositionEntry κ α)) :
    (AvlTranspositionTable.lookupTreeT k t).ret = AvlTranspositionTable.lookupTree t k := by
  induction t with
  | empty => rfl
  | node c l e r ihl ihr =>
      by_cases h1 : k < e.1 <;> by_cases h2 : e.1 < k <;>
        simp [AvlTranspositionTable.lookupTreeT, AvlTranspositionTable.lookupTree, h1, h2, ihl,
          ihr]

omit [LinearOrder α] [BoundedOrder α] in
/-- **Counted AVL update returns the plain update.** Replacement at a present key is included, and
counted rebalancing already knows that it returns ATLAS's plain `AvlTree.balance`. -/
@[simp] theorem AvlTranspositionTable.ret_updateTreeT (k : TranspositionKey κ)
    (b : TranspositionBounds α) (t : AvlTree.Tree (AvlTranspositionEntry κ α)) :
    (AvlTranspositionTable.updateTreeT k b t).ret = AvlTranspositionTable.updateTree k b t := by
  induction t with
  | empty => simp [AvlTranspositionTable.updateTreeT, AvlTranspositionTable.updateTree]
  | node c l e r ihl ihr =>
      by_cases h1 : k < e.1 <;> by_cases h2 : e.1 < k <;>
        simp [AvlTranspositionTable.updateTreeT, AvlTranspositionTable.updateTree, h1, h2, ihl,
          ihr]

/-! The map proofs go through the inorder traversal. That's the useful abstraction here: ATLAS
proves rebalancing preserves inorder exactly, so lookup, replacement, key membership, and size
never have to inspect a rotation. Order is therefore stated as pairwise increasing inorder keys
rather than as a new recursive predicate that each rotation would have to be checked against. -/

open AvlTranspositionTable

private theorem transpositionTable_lookup_eq_of_not_mem {xs : TranspositionTable κ α}
    {k : TranspositionKey κ} (h : k ∉ xs.map Prod.fst) :
    TranspositionTable.lookup xs k = ⟨⊥, ⊤⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
      obtain ⟨k', e⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp [TranspositionTable.lookup, Ne.symm h.1, ih h.2]

private theorem transpositionTable_lookup_append_of_mem {xs ys : TranspositionTable κ α}
    {k : TranspositionKey κ} (h : k ∈ xs.map Prod.fst) :
    TranspositionTable.lookup (xs ++ ys) k = TranspositionTable.lookup xs k := by
  induction xs with
  | nil => simp at h
  | cons p xs ih =>
      obtain ⟨k', e⟩ := p
      by_cases hk : k' = k
      · simp [TranspositionTable.lookup, hk]
      · simp only [List.map_cons, List.mem_cons] at h
        simp [TranspositionTable.lookup, hk, ih (h.resolve_left (Ne.symm hk))]

private theorem transpositionTable_lookup_append_of_not_mem {xs ys : TranspositionTable κ α}
    {k : TranspositionKey κ} (h : k ∉ xs.map Prod.fst) :
    TranspositionTable.lookup (xs ++ ys) k = TranspositionTable.lookup ys k := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
      obtain ⟨k', e⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp [TranspositionTable.lookup, Ne.symm h.1, ih h.2]

private theorem transpositionTable_lookup_append_of_not_mem_right
    {xs ys : TranspositionTable κ α} {k : TranspositionKey κ} (h : k ∉ ys.map Prod.fst) :
    TranspositionTable.lookup (xs ++ ys) k = TranspositionTable.lookup xs k := by
  by_cases hm : k ∈ xs.map Prod.fst
  · exact transpositionTable_lookup_append_of_mem hm
  · rw [transpositionTable_lookup_append_of_not_mem hm,
      transpositionTable_lookup_eq_of_not_mem h, transpositionTable_lookup_eq_of_not_mem hm]

omit [LinearOrder α] [BoundedOrder α] in
private theorem avlOrdered_node {c : ℕ} {l r : AvlTree.Tree (AvlTranspositionEntry κ α)}
    {e : AvlTranspositionEntry κ α} (h : OrderedTree (.node c l e r)) :
    OrderedTree l ∧ OrderedTree r ∧ (∀ p ∈ AvlTree.inorder l, p.1 < e.1) ∧
      ∀ p ∈ AvlTree.inorder r, e.1 < p.1 := by
  unfold OrderedTree at h ⊢
  rw [AvlTree.inorder_node, List.pairwise_append] at h
  obtain ⟨hl, hcons, hcross⟩ := h
  rw [List.pairwise_cons] at hcons
  exact ⟨hl, hcons.2, fun p hp => hcross p hp e (by simp), hcons.1⟩

omit [LinearOrder α] [BoundedOrder α] in
private theorem pairwise_inorder_node {l r : AvlTree.Tree (AvlTranspositionEntry κ α)}
    {e : AvlTranspositionEntry κ α} (hl : OrderedTree l) (hr : OrderedTree r)
    (hLl : ∀ p ∈ AvlTree.inorder l, p.1 < e.1) (hRr : ∀ p ∈ AvlTree.inorder r, e.1 < p.1) :
    (AvlTree.inorder l ++ e :: AvlTree.inorder r).Pairwise fun a b => a.1 < b.1 := by
  rw [List.pairwise_append]
  refine ⟨hl, ?_, ?_⟩
  · rw [List.pairwise_cons]; exact ⟨hRr, hr⟩
  · intro p hp q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hLl p hp
    · exact lt_trans (hLl p hp) (hRr q hq)

omit [LinearOrder κ] [LinearOrder α] [BoundedOrder α] in
private theorem not_mem_keys_of_forall {xs : List (AvlTranspositionEntry κ α)}
    {k : TranspositionKey κ} (h : ∀ p ∈ xs, p.1 ≠ k) : k ∉ xs.map Prod.fst := by
  simp only [List.mem_map, not_exists, not_and]
  exact fun p hp hpk => h p hp hpk

private theorem avlLookupTree_eq (t : AvlTree.Tree (AvlTranspositionEntry κ α))
    (h : OrderedTree t) (k : TranspositionKey κ) :
    lookupTree t k = TranspositionTable.lookup (AvlTree.inorder t) k := by
  induction t with
  | empty => rfl
  | node c l e r ihl ihr =>
      obtain ⟨hl, hr, hLl, hRr⟩ := avlOrdered_node h
      rw [AvlTree.inorder_node]
      by_cases hk : k < e.1
      · simp only [lookupTree, hk, ↓reduceIte]
        rw [ihl hl, transpositionTable_lookup_append_of_not_mem_right]
        apply not_mem_keys_of_forall
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ne_of_gt hk
        · exact ne_of_gt (lt_trans hk (hRr p hp))
      · by_cases hk2 : e.1 < k
        · simp only [lookupTree, hk, hk2, ↓reduceIte]
          rw [ihr hr, transpositionTable_lookup_append_of_not_mem]
          · obtain ⟨k', b⟩ := e
            simp [TranspositionTable.lookup, ne_of_lt hk2]
          · apply not_mem_keys_of_forall
            intro p hp; exact ne_of_lt (lt_trans (hLl p hp) hk2)
        · have hke : k = e.1 := le_antisymm (le_of_not_gt hk2) (le_of_not_gt hk)
          simp only [lookupTree, hk, hk2, ↓reduceIte]
          rw [transpositionTable_lookup_append_of_not_mem]
          · obtain ⟨k', b⟩ := e
            simp [TranspositionTable.lookup, hke]
          · apply not_mem_keys_of_forall
            intro p hp; rw [hke]; exact ne_of_lt (hLl p hp)

omit [LinearOrder α] [BoundedOrder α] in
private theorem mem_keys_updateTree (t : AvlTree.Tree (AvlTranspositionEntry κ α))
    (k : TranspositionKey κ)
    (b : TranspositionBounds α) (k' : TranspositionKey κ) :
    k' ∈ (AvlTree.inorder (updateTree k b t)).map Prod.fst ↔
      k' = k ∨ k' ∈ (AvlTree.inorder t).map Prod.fst := by
  induction t with
  | empty => simp [updateTree]
  | node c l e r ihl ihr =>
      by_cases hk : k < e.1
      · simp only [updateTree, hk, ↓reduceIte, AvlTree.inorder_balance, AvlTree.inorder_node,
          List.map_append, List.map_cons, List.mem_append, List.mem_cons, ihl]
        tauto
      · by_cases hk2 : e.1 < k
        · simp only [updateTree, hk, hk2, ↓reduceIte, AvlTree.inorder_balance, AvlTree.inorder_node,
            List.map_append, List.map_cons, List.mem_append, List.mem_cons, ihr]
          tauto
        · have hke : k = e.1 := le_antisymm (le_of_not_gt hk2) (le_of_not_gt hk)
          simp only [updateTree, hk, hk2, ↓reduceIte, AvlTree.inorder_node, List.map_append,
            List.map_cons, List.mem_append, List.mem_cons]
          subst hke; tauto

omit [LinearOrder α] [BoundedOrder α] in
/-- **Keyed AVL update preserves ordered keys.** Replacement keeps the key in place, and a new key
enters the inorder traversal on the side its comparisons chose. -/
theorem AvlTranspositionTable.orderedTree_updateTree
    (t : AvlTree.Tree (AvlTranspositionEntry κ α)) (h : OrderedTree t)
    (k : TranspositionKey κ) (b : TranspositionBounds α) : OrderedTree (updateTree k b t) := by
  induction t with
  | empty => simp [updateTree, OrderedTree]
  | node c l e r ihl ihr =>
      obtain ⟨hl, hr, hLl, hRr⟩ := avlOrdered_node h
      by_cases hk : k < e.1
      · simp only [updateTree, hk, ↓reduceIte]
        unfold OrderedTree
        rw [AvlTree.inorder_balance]
        apply pairwise_inorder_node (ihl hl) hr _ hRr
        intro p hp
        have hm : p.1 ∈ (AvlTree.inorder (updateTree k b l)).map Prod.fst :=
          List.mem_map.mpr ⟨p, hp, rfl⟩
        rw [mem_keys_updateTree] at hm
        rcases hm with rfl | hm
        · exact hk
        · obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
          rw [← hqp]; exact hLl q hq
      · by_cases hk2 : e.1 < k
        · simp only [updateTree, hk, hk2, ↓reduceIte]
          unfold OrderedTree
          rw [AvlTree.inorder_balance]
          apply pairwise_inorder_node hl (ihr hr) hLl
          intro p hp
          have hm : p.1 ∈ (AvlTree.inorder (updateTree k b r)).map Prod.fst :=
            List.mem_map.mpr ⟨p, hp, rfl⟩
          rw [mem_keys_updateTree] at hm
          rcases hm with rfl | hm
          · exact hk2
          · obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
            rw [← hqp]; exact hRr q hq
        · have hke : k = e.1 := le_antisymm (le_of_not_gt hk2) (le_of_not_gt hk)
          simp only [updateTree, hk, hk2, ↓reduceIte]
          unfold OrderedTree
          rw [AvlTree.inorder_node]
          apply pairwise_inorder_node hl hr
          · intro p hp; rw [hke]; exact hLl p hp
          · intro p hp; rw [hke]; exact hRr p hp

private theorem lookup_updateTree_inorder (t : AvlTree.Tree (AvlTranspositionEntry κ α))
    (h : OrderedTree t)
    (k : TranspositionKey κ) (b : TranspositionBounds α) (k' : TranspositionKey κ) :
    TranspositionTable.lookup (AvlTree.inorder (updateTree k b t)) k' =
      if k' = k then b else TranspositionTable.lookup (AvlTree.inorder t) k' := by
  induction t with
  | empty =>
      by_cases hk : k' = k
      · subst hk; simp [updateTree, TranspositionTable.lookup]
      · simp [updateTree, TranspositionTable.lookup, hk, Ne.symm hk]
  | node c l e r ihl ihr =>
      obtain ⟨hl, hr, hLl, hRr⟩ := avlOrdered_node h
      by_cases hk : k < e.1
      · simp only [updateTree, hk, ↓reduceIte, AvlTree.inorder_balance, AvlTree.inorder_node]
        by_cases hm : k' ∈ (AvlTree.inorder (updateTree k b l)).map Prod.fst
        · rw [transpositionTable_lookup_append_of_mem hm, ihl hl]
          by_cases hkk : k' = k
          · simp [hkk]
          · have hm' : k' ∈ (AvlTree.inorder l).map Prod.fst := by
              have := (mem_keys_updateTree l k b k').mp hm; tauto
            simp [hkk, transpositionTable_lookup_append_of_mem hm']
        · rw [transpositionTable_lookup_append_of_not_mem hm]
          have hkk : k' ≠ k := by
            intro hkk; apply hm; rw [mem_keys_updateTree]; exact Or.inl hkk
          have hm' : k' ∉ (AvlTree.inorder l).map Prod.fst := by
            intro hm'; apply hm; rw [mem_keys_updateTree]; exact Or.inr hm'
          rw [transpositionTable_lookup_append_of_not_mem hm']; simp [hkk]
      · by_cases hk2 : e.1 < k
        · simp only [updateTree, hk, hk2, ↓reduceIte, AvlTree.inorder_balance, AvlTree.inorder_node]
          by_cases hm : k' ∈ (AvlTree.inorder l).map Prod.fst
          · rw [transpositionTable_lookup_append_of_mem hm,
              transpositionTable_lookup_append_of_mem hm]
            have hkk : k' ≠ k := by
              obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
              intro hkk
              have h1 := hLl q hq; rw [hqp, hkk] at h1
              exact absurd (lt_trans h1 hk2) (lt_irrefl _)
            simp [hkk]
          · rw [transpositionTable_lookup_append_of_not_mem hm,
              transpositionTable_lookup_append_of_not_mem hm]
            obtain ⟨ke, be⟩ := e
            by_cases hke : ke = k'
            · have hkk : k' ≠ k := by
                rintro rfl; simp only [] at hk2; rw [hke] at hk2; exact lt_irrefl _ hk2
              simp [TranspositionTable.lookup, hke, hkk]
            · simp only [TranspositionTable.lookup, hke, ↓reduceIte]
              exact ihr hr
        · have hke : k = e.1 := le_antisymm (le_of_not_gt hk2) (le_of_not_gt hk)
          simp only [updateTree, hk, hk2, ↓reduceIte, AvlTree.inorder_node]
          by_cases hm : k' ∈ (AvlTree.inorder l).map Prod.fst
          · rw [transpositionTable_lookup_append_of_mem hm,
              transpositionTable_lookup_append_of_mem hm]
            have hkk : k' ≠ k := by
              obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
              rintro rfl; have h1 := hLl q hq; rw [hqp, hke] at h1; exact lt_irrefl _ h1
            simp [hkk]
          · rw [transpositionTable_lookup_append_of_not_mem hm,
              transpositionTable_lookup_append_of_not_mem hm]
            obtain ⟨ke, be⟩ := e
            simp only [] at hke
            by_cases hkk : k' = k
            · subst hkk; simp [TranspositionTable.lookup, hke]
            · have : ke ≠ k' := by rintro rfl; exact hkk hke.symm
              simp [TranspositionTable.lookup, this, hkk, Ne.symm hkk]

omit [LinearOrder α] [BoundedOrder α] in
private theorem length_updateTree (t : AvlTree.Tree (AvlTranspositionEntry κ α))
    (k : TranspositionKey κ)
    (b : TranspositionBounds α) :
    (AvlTree.inorder t).length ≤ (AvlTree.inorder (updateTree k b t)).length ∧
      (AvlTree.inorder (updateTree k b t)).length ≤ (AvlTree.inorder t).length + 1 := by
  induction t with
  | empty => simp [updateTree]
  | node c l e r ihl ihr =>
      by_cases hk : k < e.1
      · simp only [updateTree, hk, ↓reduceIte, AvlTree.inorder_balance, AvlTree.inorder_node,
          List.length_append, List.length_cons]
        omega
      · by_cases hk2 : e.1 < k
        · simp only [updateTree, hk, hk2, ↓reduceIte, AvlTree.inorder_balance, AvlTree.inorder_node,
            List.length_append, List.length_cons]
          omega
        · simp [updateTree, hk, hk2]

omit [LinearOrder α] [BoundedOrder α] in
/-- **Keyed AVL update preserves cached heights.** ATLAS rebalancing handles recursive cases, and
replacement keeps the node's cached height and children. -/
theorem AvlTranspositionTable.cacheCorrect_updateTree
    {t : AvlTree.Tree (AvlTranspositionEntry κ α)} (h : AvlTree.CacheCorrect t)
    (k : TranspositionKey κ) (b : TranspositionBounds α) :
    AvlTree.CacheCorrect (updateTree k b t) := by
  induction t with
  | empty => exact AvlTree.cacheCorrect_mkNode trivial trivial
  | node c l e r ihl ihr =>
      obtain ⟨hl, hr, hc⟩ := h
      by_cases hk : k < e.1
      · simp only [updateTree, hk, ↓reduceIte]
        exact AvlTree.cacheCorrect_balance (ihl hl) hr
      · by_cases hk2 : e.1 < k
        · simp only [updateTree, hk, hk2, ↓reduceIte]
          exact AvlTree.cacheCorrect_balance hl (ihr hr)
        · simp only [updateTree, hk, hk2, ↓reduceIte]; exact ⟨hl, hr, hc⟩

omit [LinearOrder α] [BoundedOrder α] in
private theorem height_updateTree_le {t : AvlTree.Tree (AvlTranspositionEntry κ α)}
    (h : AvlTree.CacheCorrect t)
    (k : TranspositionKey κ) (b : TranspositionBounds α) :
    AvlTree.height (updateTree k b t) ≤ AvlTree.height t + 1 := by
  induction t with
  | empty => simp [updateTree]
  | node c l e r ihl ihr =>
      obtain ⟨hl, hr, hc⟩ := h
      by_cases hk : k < e.1
      · have hb := AvlTree.height_balance_le (key := e) (cacheCorrect_updateTree hl k b) hr
        have := ihl hl
        simp only [updateTree, hk, ↓reduceIte, AvlTree.height_node] at *
        omega
      · by_cases hk2 : e.1 < k
        · have hb := AvlTree.height_balance_le (key := e) hl (cacheCorrect_updateTree hr k b)
          have := ihr hr
          simp only [updateTree, hk, hk2, ↓reduceIte, AvlTree.height_node] at *
          omega
        · simp [updateTree, hk, hk2]

omit [LinearOrder α] [BoundedOrder α] in
private theorem le_height_updateTree {t : AvlTree.Tree (AvlTranspositionEntry κ α)}
    (hc : AvlTree.CacheCorrect t)
    (hb : AvlTree.Balanced t) (k : TranspositionKey κ) (b : TranspositionBounds α) :
    AvlTree.height t ≤ AvlTree.height (updateTree k b t) := by
  induction t with
  | empty => simp [updateTree]
  | node c l e r ihl ihr =>
      obtain ⟨hcl, hcr, hcc⟩ := hc
      obtain ⟨hbl, hbr, hba, hbb⟩ := hb
      by_cases hk : k < e.1
      · have hi := ihl hcl hbl
        by_cases hrot : AvlTree.height r + 1 < AvlTree.height (updateTree k b l)
        · have hb2 := AvlTree.le_height_balance (key := e) (cacheCorrect_updateTree hcl k b) hcr
          simp only [updateTree, hk, ↓reduceIte, AvlTree.height_node] at *
          omega
        · have hmk : AvlTree.balance (updateTree k b l) e r =
              AvlTree.mkNode (updateTree k b l) e r :=
            AvlTree.balance_eq_mkNode_of_le (by omega) (by omega)
          simp only [updateTree, hk, ↓reduceIte, AvlTree.height_node, hmk,
            AvlTree.height_mkNode] at *
          omega
      · by_cases hk2 : e.1 < k
        · have hi := ihr hcr hbr
          by_cases hrot : AvlTree.height l + 1 < AvlTree.height (updateTree k b r)
          · have hb2 := AvlTree.le_height_balance (key := e) hcl (cacheCorrect_updateTree hcr k b)
            simp only [updateTree, hk, hk2, ↓reduceIte, AvlTree.height_node] at *
            omega
          · have hmk : AvlTree.balance l e (updateTree k b r) =
                AvlTree.mkNode l e (updateTree k b r) :=
              AvlTree.balance_eq_mkNode_of_le (by omega) (by omega)
            simp only [updateTree, hk, hk2, ↓reduceIte, AvlTree.height_node, hmk,
              AvlTree.height_mkNode] at *
            omega
        · simp [updateTree, hk, hk2]

omit [LinearOrder α] [BoundedOrder α] in
/-- **Keyed AVL update preserves balance.** One keyed insertion changes a subtree height in the
same bounded way ordered-set insertion does, so ATLAS rebalancing restores the invariant. -/
theorem AvlTranspositionTable.balanced_updateTree
    {t : AvlTree.Tree (AvlTranspositionEntry κ α)} (hc : AvlTree.CacheCorrect t)
    (hb : AvlTree.Balanced t) (k : TranspositionKey κ) (b : TranspositionBounds α) :
    AvlTree.Balanced (updateTree k b t) := by
  induction t with
  | empty => exact AvlTree.balanced_mkNode trivial trivial (by simp) (by simp)
  | node c l e r ihl ihr =>
      obtain ⟨hcl, hcr, hcc⟩ := hc
      obtain ⟨hbl, hbr, hba, hbb⟩ := hb
      by_cases hk : k < e.1
      · simp only [updateTree, hk, ↓reduceIte]
        refine AvlTree.balanced_balance (cacheCorrect_updateTree hcl k b) hcr (ihl hcl hbl) hbr
          ?_ ?_
        · have := height_updateTree_le hcl k b; omega
        · have := le_height_updateTree hcl hbl k b; omega
      · by_cases hk2 : e.1 < k
        · simp only [updateTree, hk, hk2, ↓reduceIte]
          refine AvlTree.balanced_balance hcl (cacheCorrect_updateTree hcr k b) hbl
            (ihr hcr hbr) ?_ ?_
          · have := le_height_updateTree hcr hbr k b; omega
          · have := height_updateTree_le hcr k b; omega
        · simp only [updateTree, hk, hk2, ↓reduceIte]; exact ⟨hbl, hbr, hba, hbb⟩

private theorem time_lookupTreeT_le (k : TranspositionKey κ)
    {t : AvlTree.Tree (AvlTranspositionEntry κ α)}
    (hc : AvlTree.CacheCorrect t) : (lookupTreeT k t).time ≤ 3 * AvlTree.height t := by
  induction t with
  | empty => simp [lookupTreeT]
  | node c l e r ihl ihr =>
      obtain ⟨hl, hr, hh⟩ := hc
      have bl := ihl hl; have br := ihr hr
      rw [lookupTreeT]
      simp only [TimeM.time_bind, TimeM.time_tick]
      split
      · simp only [AvlTree.height_node] at hh ⊢; omega
      · simp only [TimeM.time_bind, TimeM.time_tick]
        split <;> simp only [TimeM.time_pure, AvlTree.height_node] at * <;> omega

omit [LinearOrder α] [BoundedOrder α] in
private theorem time_updateTreeT_le (k : TranspositionKey κ) (b : TranspositionBounds α)
    {t : AvlTree.Tree (AvlTranspositionEntry κ α)} (hc : AvlTree.CacheCorrect t) :
    (updateTreeT k b t).time ≤ 8 * AvlTree.height t + 1 := by
  induction t with
  | empty => simp [updateTreeT, AvlTree.mkNodeT]
  | node c l e r ihl ihr =>
      obtain ⟨hl, hr, hh⟩ := hc
      have bl := ihl hl; have br := ihr hr
      have bbalL := AvlTree.time_balanceT_le (updateTreeT k b l).ret e r
      have bbalR := AvlTree.time_balanceT_le l e (updateTreeT k b r).ret
      rw [updateTreeT]
      simp only [TimeM.time_bind, TimeM.time_tick]
      split
      · simp only [TimeM.time_bind, AvlTree.height_node] at *; omega
      · simp only [TimeM.time_bind, TimeM.time_tick]
        split <;> simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          AvlTree.height_node] at * <;> omega

omit [LinearOrder κ] [LinearOrder α] [BoundedOrder α] in
private theorem avlSize_eq_length (t : AvlTree.Tree (AvlTranspositionEntry κ α)) :
    AvlTree.size t = (AvlTree.inorder t).length := by
  unfold AvlTree.size AvlTree.inorder
  exact BinarySearchTree.numNodes_eq_length_inorder

/-- **The empty AVL transposition table.** It holds no entries, so every lookup gives vacuous
bounds and the table is valid for every game graph. -/
def AvlTranspositionTable.empty : AvlTranspositionTable κ α where
  tree := .empty
  ordered := by simp [AvlTranspositionTable.OrderedTree]
  cacheCorrect := trivial
  balanced := trivial

/-- **The number of entries in an AVL transposition table.** This is ATLAS's recursive AVL size.
Statements use it to cap operation counts, but search never computes it; doing so before each
operation would destroy the bound being proved. -/
def AvlTranspositionTable.size (t : AvlTranspositionTable κ α) : ℕ := AvlTree.size t.tree

/-- **Looking up a key in an AVL transposition table.** The bundled order invariant means this
traversal returns the unique stored bounds for the key, or vacuous bounds when the key is absent. -/
def AvlTranspositionTable.lookup (t : AvlTranspositionTable κ α) (k : TranspositionKey κ) :
    TranspositionBounds α :=
  AvlTranspositionTable.lookupTree t.tree k

/-- **Storing bounds in an AVL transposition table.** The keyed traversal replaces a present key's
bounds or inserts one new entry, and ATLAS rebalancing restores the height invariants. The returned
table therefore carries the same ordered, cache-correct, and balanced facts as its input. -/
def AvlTranspositionTable.store (t : AvlTranspositionTable κ α) (k : TranspositionKey κ)
    (b : TranspositionBounds α) : AvlTranspositionTable κ α where
  tree := AvlTranspositionTable.updateTree k b t.tree
  ordered := AvlTranspositionTable.orderedTree_updateTree t.tree t.ordered k b
  cacheCorrect := AvlTranspositionTable.cacheCorrect_updateTree t.cacheCorrect k b
  balanced := AvlTranspositionTable.balanced_updateTree t.cacheCorrect t.balanced k b

omit [LinearOrder α] [BoundedOrder α] in
/-- **An AVL store adds at most one entry and removes none.** Replacement keeps the size, and a new
key adds one leaf; rotations only rearrange the inorder traversal. The search doesn't compute either
size, but the accounted interface needs these laws as statements. -/
theorem AvlTranspositionTable.size_store (t : AvlTranspositionTable κ α)
    (k : TranspositionKey κ) (b : TranspositionBounds α) :
    t.size ≤ (t.store k b).size ∧ (t.store k b).size ≤ t.size + 1 := by
  unfold AvlTranspositionTable.size AvlTranspositionTable.store
  simp only
  rw [avlSize_eq_length, avlSize_eq_length]
  exact length_updateTree t.tree k b

/-- **AVL transposition-table operations.** Positions are linearly ordered for the key order, and
values lie in a bounded linear order for vacuous bounds. Lookup and store are the bundled table's
own operations, with no size traversal hidden in either one. -/
def avlTranspositionOps : TranspositionTableOps κ α (AvlTranspositionTable κ α) where
  lookup := AvlTranspositionTable.lookup
  store := AvlTranspositionTable.store

/-- **The AVL table has exact update semantics.** A store reads back at its own key and leaves every
other lookup alone. The proof goes through inorder entries, where ATLAS rebalancing is known to
preserve the sequence exactly, so rotations don't enter the map argument. -/
theorem avlTranspositionOps_lookupStore :
    (avlTranspositionOps (κ := κ) (α := α)).LookupStore := by
  have hspec : ∀ (t : AvlTranspositionTable κ α) (k : TranspositionKey κ)
      (b : TranspositionBounds α) (k' : TranspositionKey κ),
      AvlTranspositionTable.lookup (t.store k b) k' =
        if k' = k then b else AvlTranspositionTable.lookup t k' := by
    intro t k b k'
    unfold AvlTranspositionTable.lookup AvlTranspositionTable.store
    simp only
    rw [avlLookupTree_eq _ (AvlTranspositionTable.orderedTree_updateTree t.tree t.ordered k b),
      lookup_updateTree_inorder t.tree t.ordered k b k', avlLookupTree_eq t.tree t.ordered]
  constructor
  · intro t k b; simp [avlTranspositionOps, hspec t k b k]
  · intro t k b k' hk; simp [avlTranspositionOps, hspec t k b k', hk]

/-- **A store in an AVL table is sound.** Exact update semantics give this at once, so every generic
correctness, work, aspiration, and iterative-deepening theorem applies to the AVL table. -/
theorem avlTranspositionOps_storeSound :
    (avlTranspositionOps (κ := κ) (α := α)).StoreSound :=
  TranspositionTableOps.storeSound_of_lookupStore avlTranspositionOps_lookupStore

/-- **The empty AVL table is valid for every graph.** Every lookup is vacuous, and vacuous bounds
bracket every depth-limited value. -/
theorem avlTranspositionOps_valid_empty (g : GameGraph κ α) :
    avlTranspositionOps.Valid g (AvlTranspositionTable.empty (κ := κ) (α := α)) := by
  intro k; simp [avlTranspositionOps, AvlTranspositionTable.lookup,
    AvlTranspositionTable.lookupTree, AvlTranspositionTable.empty]

/-- **Cached search over the AVL transposition table.** This is the interface search at the AVL
operations, with no separate traversal. Positions need a linear order so exact-depth keys can be
compared lexicographically. -/
def alphaBetaSoftAvl (g : GameGraph κ α) :
    ℕ → Bool → α → α → AvlTranspositionTable κ α → κ →
      GraphSearchOutcome α (AvlTranspositionTable κ α) :=
  alphaBetaSoftCachedWith avlTranspositionOps g

/-- **The AVL search agrees with the association-list search.** From tables whose lookups agree, the
two searches return the same value, visit the same positions, and finish with agreeing lookups, at
every window and whether or not the starting tables are valid. The balanced table is therefore a
balanced representation of the proved search, not a nearby algorithm with its own correctness
story; what balance buys is the counted operation bound below, and no comparison of running
times against the list is claimed. -/
theorem alphaBetaSoftAvl_eq_alphaBetaSoftCached {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b : α} {t : AvlTranspositionTable κ α} {c : TranspositionTable κ α} {x : κ}
    (hagree : avlTranspositionOps.LookupsAgree listTranspositionOps t c) :
    (alphaBetaSoftAvl g n p a b t x).value = (alphaBetaSoftCached g n p a b c x).value ∧
      (alphaBetaSoftAvl g n p a b t x).work = (alphaBetaSoftCached g n p a b c x).work ∧
      avlTranspositionOps.LookupsAgree listTranspositionOps
        (alphaBetaSoftAvl g n p a b t x).state (alphaBetaSoftCached g n p a b c x).state := by
  have h := alphaBetaSoftCachedWith_sim avlTranspositionOps_lookupStore
    listTranspositionOps_lookupStore g n (p := p) (a := a) (b := b) (s := t) (t := c) (x := x)
      hagree
  rwa [alphaBetaSoftCachedWith_listTranspositionOps] at h

/-- **Empty AVL and list tables agree.** Both lookups give vacuous bounds for every key, so the cold
simulation needs no agreement hypothesis from a caller. -/
theorem avlTranspositionOps_empty_lookupsAgree :
    avlTranspositionOps.LookupsAgree listTranspositionOps
      (AvlTranspositionTable.empty (κ := κ) (α := α)) ([] : TranspositionTable κ α) := by
  intro k; rfl

/-- **Cold AVL search is cold association-list search.** The value, visits, and finished lookups all
agree. In particular, sharing still saves exactly the visits the list table saved; balance changes
operation steps, not which positions the search expands. -/
theorem alphaBetaSoftAvl_empty_eq_alphaBetaSoftCached (g : GameGraph κ α) (n : ℕ) (p : Bool)
    (a b : α) (x : κ) :
    (alphaBetaSoftAvl g n p a b AvlTranspositionTable.empty x).value =
        (alphaBetaSoftCached g n p a b [] x).value ∧
      (alphaBetaSoftAvl g n p a b AvlTranspositionTable.empty x).work =
        (alphaBetaSoftCached g n p a b [] x).work ∧
      avlTranspositionOps.LookupsAgree listTranspositionOps
        (alphaBetaSoftAvl g n p a b AvlTranspositionTable.empty x).state
        (alphaBetaSoftCached g n p a b [] x).state :=
  alphaBetaSoftAvl_eq_alphaBetaSoftCached avlTranspositionOps_empty_lookupsAgree

/-- **Correctness and validity for the AVL table.** From any valid AVL table and nonempty window,
search satisfies Fishburn's relation for the depth-limited value and returns a valid table. -/
theorem alphaBetaSoftAvl_correct {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {t : AvlTranspositionTable κ α} {x : κ} (hab : a < b)
    (hvalid : avlTranspositionOps.Valid g t) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftAvl g n p a b t x).value ∧
      avlTranspositionOps.Valid g (alphaBetaSoftAvl g n p a b t x).state :=
  alphaBetaSoftCachedWith_correct avlTranspositionOps_storeSound hab hvalid

/-- **Full-window AVL search is exact.** A valid warm AVL table is no obstacle to returning the
depth-limited value, and the degenerate bounded order is included. -/
theorem alphaBetaSoftAvl_bot_top {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {t : AvlTranspositionTable κ α} {x : κ} (hvalid : avlTranspositionOps.Valid g t) :
    (alphaBetaSoftAvl g n p ⊥ ⊤ t x).value = graphValue g n p x :=
  alphaBetaSoftCachedWith_bot_top avlTranspositionOps_storeSound hvalid

/-- **A repeated AVL call visits no positions.** The table keeps the searched entry, including a
bound left by a failed-low or failed-high search. It does still make one root probe when accounted,
which is precisely the distinction the cost model keeps visible. -/
theorem alphaBetaSoftAvl_repeat {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {t : AvlTranspositionTable κ α} {x : κ} (hab : a < b)
    (hvalid : avlTranspositionOps.Valid g t) :
    (alphaBetaSoftAvl g n p a b (alphaBetaSoftAvl g n p a b t x).state x).work = 0 ∧
      (alphaBetaSoftAvl g n p a b (alphaBetaSoftAvl g n p a b t x).state x).state =
        (alphaBetaSoftAvl g n p a b t x).state :=
  alphaBetaSoftCachedWith_repeat avlTranspositionOps_storeSound
    avlTranspositionOps_lookupStore.1 hab hvalid

/-- **No valid AVL table expands more than no table.** Balance doesn't change this comparison; it
changes what each probe and store costs. -/
theorem alphaBetaSoftAvl_work_le_alphaBetaSoftUncached {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b : α} {t : AvlTranspositionTable κ α} {x : κ} (hab : a < b)
    (hvalid : avlTranspositionOps.Valid g t) :
    (alphaBetaSoftAvl g n p a b t x).work ≤ (alphaBetaSoftUncached g n p a b x).work :=
  alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached avlTranspositionOps_storeSound hab hvalid

/-- **The operation cap for an AVL transposition table.** Sixteen times one more than the base-two
logarithm of one more than the entry count caps either lookup or store, in the counted model of
`AvlTree.Complexity`. The constant matches ATLAS's counted insertion bound; lookup is considerably
cheaper, and its theorem below states the sharper fact before this common cap is used. -/
def avlTranspositionStepBound (n : ℕ) : ℕ := 16 * (Nat.log2 (n + 1) + 1)

/-- **The AVL operation cap is monotone.** More entries can't make the logarithmic cap smaller,
which lets one finished size cover every table in an accounted run. -/
theorem avlTranspositionStepBound_mono {m n : ℕ} (h : m ≤ n) :
    avlTranspositionStepBound m ≤ avlTranspositionStepBound n := by
  unfold avlTranspositionStepBound
  have hlog : Nat.log2 (m + 1) ≤ Nat.log2 (n + 1) :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
  omega

/-- **Steps for one AVL table lookup.** These are the ticks of counted lookup on the table's tree,
whose returned bounds are proved equal to the plain lookup. -/
def avlTranspositionLookupSteps (t : AvlTranspositionTable κ α) (k : TranspositionKey κ) : ℕ :=
  (AvlTranspositionTable.lookupTreeT k t.tree).time

/-- **Steps for one AVL table store.** These are the ticks of counted keyed update, rebalancing
included, whose returned tree is proved equal to the plain update. -/
def avlTranspositionStoreSteps (t : AvlTranspositionTable κ α) (k : TranspositionKey κ)
    (b : TranspositionBounds α) : ℕ :=
  (AvlTranspositionTable.updateTreeT k b t.tree).time

/-- **An AVL lookup costs logarithmically many counted steps.** The traversal charges at most three
units per level, and ATLAS's Fibonacci argument bounds a balanced tree's height by twice the
base-two logarithm of one more than its size, plus one. No hypothesis remains for a caller because
the table type bundles balance and correct caches. -/
theorem avlTranspositionLookupSteps_le (t : AvlTranspositionTable κ α)
    (k : TranspositionKey κ) :
    avlTranspositionLookupSteps t k ≤ 6 * (Nat.log2 (t.size + 1) + 1) := by
  have h1 := time_lookupTreeT_le k t.cacheCorrect
  have h2 := AvlTree.height_le_log2 t.cacheCorrect t.balanced
  unfold avlTranspositionLookupSteps AvlTranspositionTable.size
  omega

omit [LinearOrder α] [BoundedOrder α] in
/-- **An AVL store costs logarithmically many counted steps.** Keyed update follows one search path,
and counted rebalancing does bounded work at each level on the way back. Replacement stops
descending at the equal key, although the ancestors on the way back still run counted
rebalancing. -/
theorem avlTranspositionStoreSteps_le (t : AvlTranspositionTable κ α) (k : TranspositionKey κ)
    (b : TranspositionBounds α) :
    avlTranspositionStoreSteps t k b ≤ avlTranspositionStepBound t.size := by
  have h1 := time_updateTreeT_le k b t.cacheCorrect
  have h2 := AvlTree.height_le_log2 t.cacheCorrect t.balanced
  unfold avlTranspositionStoreSteps avlTranspositionStepBound AvlTranspositionTable.size
  omega

/-- **The AVL table with its costs.** Lookup and store are the plain operations, their steps come
from the counted traversals proved to return those operations, and size is present only for the
accounting statements. -/
def avlCostedTranspositionTable : CostedTranspositionTable κ α (AvlTranspositionTable κ α) where
  ops := avlTranspositionOps
  lookupSteps := avlTranspositionLookupSteps
  storeSteps := avlTranspositionStoreSteps
  tableSize := AvlTranspositionTable.size
  stepBound := avlTranspositionStepBound
  stepBound_mono := avlTranspositionStepBound_mono
  lookupSteps_le := by
    intro t k
    have h := avlTranspositionLookupSteps_le t k
    unfold avlTranspositionStepBound
    omega
  storeSteps_le := avlTranspositionStoreSteps_le
  tableSize_store := by
    intro t k b
    exact AvlTranspositionTable.size_store t k b

/-- **AVL search with table operations accounted.** The account starts empty, so its probes, stores,
and steps belong to this call alone. The simulation theorem identifies its value, visits, and table
with the plain AVL search. -/
def alphaBetaSoftAvlCosted (g : GameGraph κ α) (n : ℕ) (p : Bool) (a b : α)
    (t : AvlTranspositionTable κ α) (x : κ) :
    GraphSearchOutcome α (AvlTranspositionTable κ α × TranspositionAccount) :=
  alphaBetaSoftCosted avlCostedTranspositionTable g n p a b (t, TranspositionAccount.zero) x

/-- **Accounted AVL search is plain AVL search.** Value, position visits, and finished table all
agree, at every window. The account measures the plain program's table operations once; it isn't a
second search with matching correctness. -/
theorem alphaBetaSoftAvlCosted_sim (g : GameGraph κ α) (n : ℕ) (p : Bool) (a b : α)
    (t : AvlTranspositionTable κ α) (x : κ) :
    (alphaBetaSoftAvlCosted g n p a b t x).value = (alphaBetaSoftAvl g n p a b t x).value ∧
      (alphaBetaSoftAvlCosted g n p a b t x).work = (alphaBetaSoftAvl g n p a b t x).work ∧
      (alphaBetaSoftAvlCosted g n p a b t x).state.1 = (alphaBetaSoftAvl g n p a b t x).state :=
  alphaBetaSoftCosted_sim avlCostedTranspositionTable g n

/-- **The account of one AVL search.** Stores equal expansions, probes cover at least the
expansions, and the table grows by at most one entry per expansion. Hits explain any gap between
probes and expansions, so none of these facts needs validity. -/
theorem alphaBetaSoftAvlCosted_account (g : GameGraph κ α) (n : ℕ) (p : Bool) (a b : α)
    (t : AvlTranspositionTable κ α) (x : κ) :
    (alphaBetaSoftAvlCosted g n p a b t x).state.2.stores =
        (alphaBetaSoftAvlCosted g n p a b t x).work ∧
      (alphaBetaSoftAvlCosted g n p a b t x).work ≤
        (alphaBetaSoftAvlCosted g n p a b t x).state.2.probes ∧
      t.size ≤ (alphaBetaSoftAvlCosted g n p a b t x).state.1.size ∧
      (alphaBetaSoftAvlCosted g n p a b t x).state.1.size ≤
        t.size + (alphaBetaSoftAvlCosted g n p a b t x).work := by
  have h1 := alphaBetaSoftCosted_stores avlCostedTranspositionTable g n p a b
    (t, TranspositionAccount.zero) x
  have h2 := alphaBetaSoftCosted_work_le_probes avlCostedTranspositionTable g n p a b
    (t, TranspositionAccount.zero) x
  have h3 := alphaBetaSoftCosted_tableSize avlCostedTranspositionTable g n p a b
    (t, TranspositionAccount.zero) x
  unfold alphaBetaSoftAvlCosted
  simp only [TranspositionAccount.zero, avlCostedTranspositionTable, Nat.zero_add] at h1 h2 h3 ⊢
  exact ⟨h1, h2, h3.1, h3.2⟩

/-- **Total AVL table steps for the run itself.** Steps are at most probes plus expansions, times
the logarithmic cap at the initial size plus expansions. Keeping probes in the statement is the
honest part: a warm root whose successors all hit does many lookups and almost no expansion. -/
theorem alphaBetaSoftAvlCosted_steps_le (g : GameGraph κ α) (n : ℕ) (p : Bool) (a b : α)
    (t : AvlTranspositionTable κ α) (x : κ) :
    (alphaBetaSoftAvlCosted g n p a b t x).state.2.steps ≤
      ((alphaBetaSoftAvlCosted g n p a b t x).state.2.probes +
          (alphaBetaSoftAvlCosted g n p a b t x).work) *
        (16 * (Nat.log2 (t.size + (alphaBetaSoftAvlCosted g n p a b t x).work + 1) + 1)) :=
  alphaBetaSoftCosted_steps_le avlCostedTranspositionTable g n p a b t x

/-- **The logarithmic AVL total against the uncached baseline.** Let the starting table be valid,
let `a < b`, and write `U` for the positions the uncached search visits. Its counted table steps
are at most `2 * U` times
`16 * (Nat.log2 (t.size + U + 1) + 1)`. This charges table operations only. Successor walking,
score calls, value comparisons, and the internals of a position comparison remain outside the
model, as the module documentation says. -/
theorem alphaBetaSoftAvlCosted_total {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {t : AvlTranspositionTable κ α} {x : κ} (hab : a < b)
    (hvalid : avlTranspositionOps.Valid g t) :
    (alphaBetaSoftAvlCosted g n p a b t x).state.2.steps ≤
      2 * (alphaBetaSoftUncached g n p a b x).work *
        (16 * (Nat.log2 (t.size + (alphaBetaSoftUncached g n p a b x).work + 1) + 1)) :=
  alphaBetaSoftCosted_steps_le_alphaBetaSoftUncached avlTranspositionOps_storeSound hab hvalid

/-- **The logarithmic AVL total from a cold table.** The table can contain only what this search
wrote, so the initial size disappears from the logarithm. Probes still matter in the proof, even
though the uncached visit count bounds them in the statement. -/
theorem alphaBetaSoftAvlCosted_empty_total {g : GameGraph κ α} {n : ℕ} {p : Bool} {a b : α}
    {x : κ} (hab : a < b) :
    (alphaBetaSoftAvlCosted g n p a b AvlTranspositionTable.empty x).state.2.steps ≤
      2 * (alphaBetaSoftUncached g n p a b x).work *
        (16 * (Nat.log2 ((alphaBetaSoftUncached g n p a b x).work + 1) + 1)) := by
  have h := alphaBetaSoftAvlCosted_total (g := g) (n := n) (p := p) (a := a) (b := b)
    (t := AvlTranspositionTable.empty) (x := x) hab (avlTranspositionOps_valid_empty g)
  simpa [AvlTranspositionTable.size, AvlTranspositionTable.empty] using h

end AvlTable

section BoundedTable

variable {κ : Type u} {α : Type v} [LinearOrder κ] [LinearOrder α] [BoundedOrder α]

/-! The bounded table clears by generations. It admits at most `C` stores in a generation, so it
never holds more than `C` entries, and the next store starts again with only its own entry. Counting
stores rather than distinct entries means replacements can end a generation early. That's crude
beside a depth-preferred replacement policy, but it's honest, and it avoids traversing the AVL tree
to compute a size that the tree doesn't cache. Capacity zero is allowed and holds nothing. -/

/-- **An AVL transposition table bounded by generations.** The table carries its AVL entries, how
many stores the current generation has admitted, and proofs that the entry count doesn't exceed
that number or the capacity `C`. The counter is part of the running table precisely so capacity
doesn't require a linear size traversal. -/
structure BoundedAvlTranspositionTable (κ : Type u) (α : Type v) [LinearOrder κ] (C : ℕ) where
  /-- The AVL table for the current generation. -/
  table : AvlTranspositionTable κ α
  /-- Stores admitted in the current generation, replacements included. -/
  used : ℕ
  /-- The generation holds no more entries than stores it admitted. -/
  size_le_used : table.size ≤ used
  /-- The generation hasn't admitted more stores than the capacity. -/
  used_le_capacity : used ≤ C

/-- **The empty bounded AVL table.** At any capacity it holds no entries and hasn't admitted a
store. -/
def BoundedAvlTranspositionTable.empty (C : ℕ) : BoundedAvlTranspositionTable κ α C where
  table := AvlTranspositionTable.empty
  used := 0
  size_le_used := by simp [AvlTranspositionTable.size, AvlTranspositionTable.empty]
  used_le_capacity := Nat.zero_le C

/-- **Looking up a key in a bounded AVL table.** Lookup is the current generation's AVL lookup; hits
don't promote entries or change the generation counter, so calling this least-recently-used would
overclaim. -/
def BoundedAvlTranspositionTable.lookup {C : ℕ} (t : BoundedAvlTranspositionTable κ α C)
    (k : TranspositionKey κ) : TranspositionBounds α :=
  t.table.lookup k

/-- **Storing bounds in a bounded AVL table.** A generation with room admits the AVL store and
advances its counter, whether the key was new or replaced. A full positive-capacity generation is
cleared to the single entry just stored. At capacity zero the table stays empty. -/
def BoundedAvlTranspositionTable.store {C : ℕ} (t : BoundedAvlTranspositionTable κ α C)
    (k : TranspositionKey κ) (b : TranspositionBounds α) : BoundedAvlTranspositionTable κ α C :=
  if h : t.used < C then
    { table := t.table.store k b
      used := t.used + 1
      size_le_used := le_trans (AvlTranspositionTable.size_store t.table k b).2
        (by have := t.size_le_used; omega)
      used_le_capacity := h }
  else if hC : 0 < C then
    { table := AvlTranspositionTable.empty.store k b
      used := 1
      size_le_used := by
        have h := (AvlTranspositionTable.size_store
          (AvlTranspositionTable.empty (κ := κ) (α := α)) k b).2
        simpa [AvlTranspositionTable.size, AvlTranspositionTable.empty] using h
      used_le_capacity := hC }
  else BoundedAvlTranspositionTable.empty C

omit [LinearOrder α] [BoundedOrder α] in
/-- **A bounded AVL table never exceeds its capacity.** The subtype-like invariants do the work, and
this statement saves callers from unfolding them. The bound is on entries, although the running
policy counts stores and may clear earlier after replacements. -/
theorem BoundedAvlTranspositionTable.size_le_capacity {C : ℕ}
    (t : BoundedAvlTranspositionTable κ α C) : t.table.size ≤ C :=
  le_trans t.size_le_used t.used_le_capacity

/-- **Bounded AVL transposition-table operations.** Lookup reads the current generation, and store
applies the generational policy. Neither operation computes the AVL size. -/
def boundedAvlTranspositionOps (C : ℕ) :
    TranspositionTableOps κ α (BoundedAvlTranspositionTable κ α C) where
  lookup := BoundedAvlTranspositionTable.lookup
  store := BoundedAvlTranspositionTable.store

/-- **The bounded AVL store is sound.** A generation with room uses the exact AVL store. A cleared
generation starts from the valid empty table and stores the valid entry it was handed, and capacity
zero stays empty. Forgetting the old generation can't make any remaining bound false. -/
theorem boundedAvlTranspositionOps_storeSound (C : ℕ) :
    (boundedAvlTranspositionOps (κ := κ) (α := α) C).StoreSound := by
  intro g t k b ht hb k'
  by_cases h : t.used < C
  · have hvalid := avlTranspositionOps_storeSound ht hb k'
    simpa [boundedAvlTranspositionOps, BoundedAvlTranspositionTable.lookup,
      BoundedAvlTranspositionTable.store, h, avlTranspositionOps] using hvalid
  · by_cases hC : 0 < C
    · have hvalid := avlTranspositionOps_storeSound
        (avlTranspositionOps_valid_empty g) hb k'
      simpa [boundedAvlTranspositionOps, BoundedAvlTranspositionTable.lookup,
        BoundedAvlTranspositionTable.store, h, hC, avlTranspositionOps] using hvalid
    · simp [boundedAvlTranspositionOps, BoundedAvlTranspositionTable.lookup,
        BoundedAvlTranspositionTable.store, h, hC, BoundedAvlTranspositionTable.empty,
        AvlTranspositionTable.lookup, AvlTranspositionTable.lookupTree,
        AvlTranspositionTable.empty]

/-- **At positive capacity, a bounded store keeps its own entry.** It does so even when admitting
that entry means clearing the whole previous generation. This is the one retention fact a repeated
call needs. -/
theorem boundedAvlTranspositionOps_lookup_store_self {C : ℕ} (hC : 0 < C)
    (t : BoundedAvlTranspositionTable κ α C) (k : TranspositionKey κ)
    (b : TranspositionBounds α) :
    (boundedAvlTranspositionOps C).lookup ((boundedAvlTranspositionOps C).store t k b) k = b := by
  by_cases h : t.used < C
  · simpa [boundedAvlTranspositionOps, BoundedAvlTranspositionTable.lookup,
      BoundedAvlTranspositionTable.store, h, avlTranspositionOps] using
      avlTranspositionOps_lookupStore.1 t.table k b
  · simpa [boundedAvlTranspositionOps, BoundedAvlTranspositionTable.lookup,
      BoundedAvlTranspositionTable.store, h, hC, avlTranspositionOps] using
      avlTranspositionOps_lookupStore.1 (AvlTranspositionTable.empty (κ := κ) (α := α)) k b

/-- **The empty bounded table is valid for every graph.** Its current generation is the empty AVL
table, so every lookup is vacuous at every capacity. -/
theorem boundedAvlTranspositionOps_valid_empty (C : ℕ) (g : GameGraph κ α) :
    (boundedAvlTranspositionOps C).Valid g (BoundedAvlTranspositionTable.empty C) := by
  intro k
  have h := avlTranspositionOps_valid_empty (κ := κ) (α := α) g k
  simpa [boundedAvlTranspositionOps, BoundedAvlTranspositionTable.lookup,
    BoundedAvlTranspositionTable.empty, avlTranspositionOps] using h

/-- **Cached search over a bounded generational AVL table.** The search is the interface search; the
capacity only changes what a store keeps. -/
def alphaBetaSoftBoundedAvl (C : ℕ) (g : GameGraph κ α) :
    ℕ → Bool → α → α → BoundedAvlTranspositionTable κ α C → κ →
      GraphSearchOutcome α (BoundedAvlTranspositionTable κ α C) :=
  alphaBetaSoftCachedWith (boundedAvlTranspositionOps C) g

/-- **The bounded table is correct and stays within capacity.** From a valid table and nonempty
window, search satisfies Fishburn's relation, returns a valid table with at most `C` entries, and
visits no more positions than the uncached baseline. Eviction may make it revisit positions an
unbounded table would have answered; that cost isn't hidden by the statement. -/
theorem alphaBetaSoftBoundedAvl_correct {C : ℕ} {g : GameGraph κ α} {n : ℕ} {p : Bool}
    {a b : α} {t : BoundedAvlTranspositionTable κ α C} {x : κ} (hab : a < b)
    (hvalid : (boundedAvlTranspositionOps C).Valid g t) :
    Fishburn a b (graphValue g n p x) (alphaBetaSoftBoundedAvl C g n p a b t x).value ∧
      (boundedAvlTranspositionOps C).Valid g (alphaBetaSoftBoundedAvl C g n p a b t x).state ∧
      (alphaBetaSoftBoundedAvl C g n p a b t x).state.table.size ≤ C ∧
      (alphaBetaSoftBoundedAvl C g n p a b t x).work ≤
        (alphaBetaSoftUncached g n p a b x).work :=
  ⟨(alphaBetaSoftCachedWith_correct (boundedAvlTranspositionOps_storeSound C) hab hvalid).1,
    (alphaBetaSoftCachedWith_correct (boundedAvlTranspositionOps_storeSound C) hab hvalid).2,
    (alphaBetaSoftBoundedAvl C g n p a b t x).state.size_le_capacity,
    alphaBetaSoftCachedWith_work_le_alphaBetaSoftUncached
      (boundedAvlTranspositionOps_storeSound C) hab hvalid⟩

/-- **A repeated bounded call visits no positions at positive capacity.** The last search either
was answered at its own key or stored that key last, and the generational policy keeps a store's own
entry. Capacity zero is genuinely different, since it holds nothing to answer with. -/
theorem alphaBetaSoftBoundedAvl_repeat {C : ℕ} (hC : 0 < C) {g : GameGraph κ α} {n : ℕ}
    {p : Bool} {a b : α} {t : BoundedAvlTranspositionTable κ α C} {x : κ}
    (hab : a < b) (hvalid : (boundedAvlTranspositionOps C).Valid g t) :
    (alphaBetaSoftBoundedAvl C g n p a b (alphaBetaSoftBoundedAvl C g n p a b t x).state x).work =
      0 :=
  (alphaBetaSoftCachedWith_repeat (boundedAvlTranspositionOps_storeSound C)
    (boundedAvlTranspositionOps_lookup_store_self hC) hab hvalid).1

/-- **Steps for one bounded-table lookup.** These are the current AVL generation's counted lookup
steps. -/
def boundedAvlLookupSteps {C : ℕ} (t : BoundedAvlTranspositionTable κ α C)
    (k : TranspositionKey κ) : ℕ :=
  avlTranspositionLookupSteps t.table k

/-- **Steps for the tree update a bounded store runs.** A generation with room updates its current
tree, a full positive-capacity generation updates the empty tree, and capacity zero runs no tree
update. The counter test itself isn't charged, in line with the counted model's free arithmetic and
pattern discrimination. -/
def boundedAvlStoreSteps {C : ℕ} (t : BoundedAvlTranspositionTable κ α C)
    (k : TranspositionKey κ) (b : TranspositionBounds α) : ℕ :=
  if t.used < C then avlTranspositionStoreSteps t.table k b
  else if 0 < C then avlTranspositionStoreSteps AvlTranspositionTable.empty k b
  else 0

/-- **A bounded lookup is logarithmic in the capacity.** The current generation has at most `C`
entries, and the AVL cap is monotone. This is a per-operation fact, not an accounted total for a
table whose size can fall when a generation clears. -/
theorem boundedAvlLookupSteps_le {C : ℕ} (t : BoundedAvlTranspositionTable κ α C)
    (k : TranspositionKey κ) : boundedAvlLookupSteps t k ≤ avlTranspositionStepBound C :=
  le_trans (avlCostedTranspositionTable.lookupSteps_le t.table k)
    (avlTranspositionStepBound_mono t.size_le_capacity)

omit [LinearOrder α] [BoundedOrder α] in
/-- **A bounded store's tree update is logarithmic in the capacity.** Updating the current
generation and updating the empty tree both meet the AVL cap at `C`, while capacity zero does no
tree work. A whole-search total would need a capacity-based accounting invariant, since stores no
longer make the table monotone. -/
theorem boundedAvlStoreSteps_le {C : ℕ} (t : BoundedAvlTranspositionTable κ α C)
    (k : TranspositionKey κ) (b : TranspositionBounds α) :
    boundedAvlStoreSteps t k b ≤ avlTranspositionStepBound C := by
  unfold boundedAvlStoreSteps
  split_ifs with h hC
  · exact le_trans (avlTranspositionStoreSteps_le t.table k b)
      (avlTranspositionStepBound_mono t.size_le_capacity)
  · refine le_trans (avlTranspositionStoreSteps_le AvlTranspositionTable.empty k b) ?_
    apply avlTranspositionStepBound_mono
    simp [AvlTranspositionTable.size, AvlTranspositionTable.empty]
  · exact Nat.zero_le _

end BoundedTable

end Cslib.Algorithms.Lean.AlphaBeta
