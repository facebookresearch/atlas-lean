/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.BestMove
public import CSLibExt.Algorithms.Lean.GameTree.TranspositionTable

/-!
# Building a variable-depth game tree with heuristic leaves

Chapter 27 begins its search from a tree somebody else built. That is the right abstraction for
alpha-beta pruning, but it leaves out the construction a game program actually performs: the
program expands positions to a depth that need not be the same in every line, and it labels a
position where expansion stops with a heuristic score rather than with a terminal result. This file
supplies that construction for the `GameGraph` of
`CSLibExt.Algorithms.Lean.GameTree.TranspositionTable`, whose `score` already has exactly the two
jobs needed here. At a position without successors it is the terminal value, and elsewhere the
caller may read it as the static, heuristic evaluation.

`heuristicTree g stop n x` expands `x` for at most `n` moves. The stopping rule `stop` sees both
the depth still remaining and the position, so it can stop a quiet line early while allowing a
tactical line to use the whole cap; a rule that ignores the position gives an ordinary shallower
search, and a rule that never stops gives `graphTree g n x` exactly
(`heuristicTree_neverStop`, where the rule is written `fun _ _ => false`). Here `n` is deliberately
a hard cap, not a nominal depth to which a rule may add extensions without limit. A caller who
wants a nominal depth chooses a larger cap and writes the stopping rule in terms of the depth that
remains. That convention is what makes the construction total on graphs with cycles, without
asking the rule itself to come with a termination proof.

The correctness results separate three claims that are easy to blur:

* **The tree is the one the rule describes.** `HeuristicFrontier` records how expansion reached a
  leaf, including the player to move there. Every path to a leaf ends at such a frontier position
  and carries its score, and every frontier position is reached by a path
  (`exists_heuristicFrontier_of_pathToLeaf` and `HeuristicFrontier.exists_pathToLeaf`). The tree
  also has no empty inner nodes, its height is at most the cap, and stopping early never gives it
  more leaves than the uniform unfolding has.
* **Search is exact for the built tree.** `heuristicValue` is the minimax value of that tree, so
  fail-soft search satisfies Fishburn's relation for it and returns it exactly at the full window.
  The principal variation reaches a frontier position whose score is the heuristic value.
* **Accuracy for the underlying game is conditional, and the condition sits on the frontier.**
  If a value function satisfies the Bellman equation at every position with successors
  (`GameGraph.IsValue`), then one-sided bounds on the scores at the frontier that was actually
  built transfer to the root, in either direction. Exact scores on that frontier therefore give
  the exact underlying value (`heuristicValue_eq_of_frontier_eq`), even though the heuristic may
  be arbitrarily wrong at positions expansion passed through or never reached.

That last distinction is the warning in `CSLibExt.Algorithms.Lean.GameTree.BestMove`, made into a
theorem. Optimality of a move or a principal variation is optimality for the approximation; it
becomes a statement about the underlying game only under a hypothesis such as frontier exactness.
Values lie in a bounded linear order, so there's no numerical error bound to state in general.
The two order bounds are the corresponding statement that doesn't invent a metric.

## Cost

Building the tree isn't charged in `TimeM`. The useful comparison is structural:
`leaves_heuristicTree_le_graphTree` says a stopping rule can only remove leaves from the uniform
depth-`n` unfolding, and evaluating successors, testing the rule, and copying shared subtrees are
all outside the leaf-evaluation cost model of `AlphaBeta.lean`. Sharing is likewise lost, as it is
in `graphTree`: a transposition reached by two lines appears twice, and the transposition-table
search remains the construction that exploits it.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, §27.1)][nipkow2025functional]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u v

variable {κ : Type u} {α : Type v}

/-! ## The stopping rule and the built tree -/

/-- **A rule for stopping tree building.** A stopping rule over positions in $\kappa$ takes the
depth still remaining and a position, and says whether expansion should stop there. Seeing the
remaining depth as well as the position is what makes the depth genuinely variable: the rule can
insist on some expansion everywhere, then stop quiet positions while letting other lines run to
the cap. The rule isn't asked to prove termination, since the cap in `heuristicTree` supplies it.
Derived here. -/
abbrev StoppingRule (κ : Type u) := ℕ → κ → Bool

/-- **A variable-depth game tree with heuristic leaves.** Building from a position $x$ in a game
graph $g$, under a stopping rule `stop` and with a cap of $n$ moves, gives a leaf carrying
`g.score x` when the cap has run out, when the rule stops at $x$, or when $x$ has no successors.
Otherwise it gives an inner node whose children are the trees built from the successors of $x$ with
one move less. Successors stay in the graph's order, and a shared or repeated position is expanded
again in each line that reaches it, exactly as in `graphTree`. The score at a terminal position is
its terminal value; at any other leaf the caller is supplying a heuristic, and this construction
doesn't pretend otherwise. Derived here.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
(Chapter 27, §27.1)][nipkow2025functional]. -/
def heuristicTree (g : GameGraph κ α) (stop : StoppingRule κ) : ℕ → κ → GameTree α
  | 0, x => .leaf (g.score x)
  | n + 1, x =>
      if stop (n + 1) x = true ∨ g.successors x = [] then .leaf (g.score x)
      else .node ((g.successors x).map (heuristicTree g stop n))

/-- **Building with no depth left.** For every game graph, stopping rule, and position $x$, a cap
of $0$ gives a leaf carrying the score of $x$, whether or not $x$ is terminal. -/
@[simp] theorem heuristicTree_zero (g : GameGraph κ α) (stop : StoppingRule κ) (x : κ) :
    heuristicTree g stop 0 x = .leaf (g.score x) := rfl

/-- **A position the rule stops at is a heuristic leaf.** If `stop (n + 1) x` is true, then
building with cap $n + 1$ from $x$ gives a leaf carrying `g.score x`, however many successors $x$
has. -/
theorem heuristicTree_succ_of_stop (g : GameGraph κ α) {stop : StoppingRule κ} (n : ℕ)
    {x : κ} (h : stop (n + 1) x = true) :
    heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
  simp [heuristicTree, h]

/-- **A terminal position is a leaf at any positive cap.** If $x$ has no successors in $g$, then
building with cap $n + 1$ from $x$ gives a leaf carrying `g.score x`, whatever the stopping rule
says. This is the same choice `graphTree` makes, and for the same reason: an empty inner node
would be worth $\bot$ or $\top$ by convention instead of the position's own value. -/
theorem heuristicTree_succ_of_successors_eq_nil (g : GameGraph κ α) (stop : StoppingRule κ)
    (n : ℕ) {x : κ} (h : g.successors x = []) :
    heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
  simp [heuristicTree, h]

/-- **Expanding a position the rule doesn't stop at.** If `stop (n + 1) x` is false and $x$ has a
successor in $g$, then building with cap $n + 1$ from $x$ gives an inner node whose children are
the trees built from the successors of $x$, in order, with cap $n$. -/
theorem heuristicTree_succ_of_not_stop (g : GameGraph κ α) {stop : StoppingRule κ} (n : ℕ)
    {x : κ} (hstop : stop (n + 1) x = false) (hsucc : g.successors x ≠ []) :
    heuristicTree g stop (n + 1) x =
      .node ((g.successors x).map (heuristicTree g stop n)) := by
  simp [heuristicTree, hstop, hsucc]

/-- **A rule that never stops builds the uniform unfolding.** For every game graph $g$, cap $n$,
and position $x$, `heuristicTree g (fun _ _ => false) n x` is `graphTree g n x`, the
depth-limited unfolding of `CSLibExt.Algorithms.Lean.GameTree.TranspositionTable`, tree for tree
and not merely in value. Uniform-depth search is therefore a case of this construction rather than
a second one beside it. -/
theorem heuristicTree_neverStop (g : GameGraph κ α) (n : ℕ) (x : κ) :
    heuristicTree g (fun _ _ => false) n x = graphTree g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      by_cases h : g.successors x = []
      · simp [heuristicTree, graphTree, h]
      · simp only [heuristicTree, graphTree, h, Bool.false_eq_true, false_or, ↓reduceIte]
        congr 1
        exact List.map_congr_left fun y _ => ih y

/-! ## The frontier the rule actually built -/

/-- **A leaf position of a variable-depth build, and how expansion reached it.** For a game graph
$g$ and a stopping rule `stop`, `HeuristicFrontier g stop n p x m q z` says that building from $x$
with cap $n$ and player $p$ to move produces a leaf at position $z$, where $m$ moves of the cap
remain and $q$ is to move. A leaf arises in exactly the three ways `heuristicTree` makes one: the
cap runs out, the rule stops, or the position has no successors; otherwise expansion follows a
successor and the player alternates. Recording $q$ isn't bookkeeping for its own sake. A heuristic
score can be exact for the player actually to move at $z$ and wrong for the other one, so the
accuracy theorems below would be needlessly strong without it. Derived here. -/
inductive HeuristicFrontier (g : GameGraph κ α) (stop : StoppingRule κ) :
    ℕ → Bool → κ → ℕ → Bool → κ → Prop
  | horizon (p : Bool) (x : κ) : HeuristicFrontier g stop 0 p x 0 p x
  | leaf {n : ℕ} {p : Bool} {x : κ}
      (h : stop (n + 1) x = true ∨ g.successors x = []) :
      HeuristicFrontier g stop (n + 1) p x (n + 1) p x
  | step {n : ℕ} {p : Bool} {x y : κ} {m : ℕ} {q : Bool} {z : κ}
      (hstop : stop (n + 1) x = false) (hsucc : g.successors x ≠ [])
      (hy : y ∈ g.successors x) (h : HeuristicFrontier g stop n (!p) y m q z) :
      HeuristicFrontier g stop (n + 1) p x m q z

/-- **A frontier position never has more depth left than the cap allowed.** If
`HeuristicFrontier g stop n p x m q z` holds, for any graph, rule, players, and positions, then
$m \le n$. -/
theorem HeuristicFrontier.le {g : GameGraph κ α} {stop : StoppingRule κ}
    {n : ℕ} {p : Bool} {x : κ} {m : ℕ} {q : Bool} {z : κ}
    (h : HeuristicFrontier g stop n p x m q z) : m ≤ n := by
  induction h with
  | horizon p x => exact le_rfl
  | leaf h => exact le_rfl
  | step hstop hsucc hy h ih => omega

/-- **Every leaf of the built tree is a frontier position carrying its score.** Let a sequence of
moves lead from `heuristicTree g stop n x` to a leaf carrying $a$, with $p$ to move at $x$. Then
there are a remaining depth $m$, a player $q$, and a position $z$ such that
`HeuristicFrontier g stop n p x m q z` holds and $a$ is `g.score z`. Nothing else can appear at a
leaf, however the rule behaved along the way. -/
theorem exists_heuristicFrontier_of_pathToLeaf {g : GameGraph κ α} {stop : StoppingRule κ}
    {n : ℕ} {p : Bool} {x : κ} {moves : List ℕ} {a : α}
    (h : PathToLeaf (heuristicTree g stop n x) moves a) :
    ∃ m q z, HeuristicFrontier g stop n p x m q z ∧ a = g.score z := by
  induction n generalizing p x moves a with
  | zero =>
      cases h
      exact ⟨0, p, x, .horizon p x, rfl⟩
  | succ n ih =>
      by_cases hleaf : stop (n + 1) x = true ∨ g.successors x = []
      · have htree : heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
          simp [heuristicTree, hleaf]
        rw [htree] at h
        cases h
        exact ⟨n + 1, p, x, .leaf hleaf, rfl⟩
      · have hstop : stop (n + 1) x = false := by
          cases h' : stop (n + 1) x with
          | false => rfl
          | true => exact absurd (Or.inl h') hleaf
        have hsucc : g.successors x ≠ [] := fun h' => hleaf (Or.inr h')
        rw [heuristicTree_succ_of_not_stop g n hstop hsucc] at h
        cases h with
        | cons hchild hpath =>
            rw [List.getElem?_map] at hchild
            obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hchild
            obtain ⟨m, q, z, hfrontier, ha⟩ := ih hpath
            exact ⟨m, q, z, .step hstop hsucc (List.mem_of_getElem? hy) hfrontier, ha⟩

/-- **Every frontier position really occurs as a leaf.** If
`HeuristicFrontier g stop n p x m q z` holds, then some sequence of moves leads from
`heuristicTree g stop n x` to a leaf carrying `g.score z`. Together with
`exists_heuristicFrontier_of_pathToLeaf` this says the frontier relation describes the leaves of
the built tree exactly, rather than a superset of positions the accuracy hypotheses happen to be
convenient on. -/
theorem HeuristicFrontier.exists_pathToLeaf {g : GameGraph κ α} {stop : StoppingRule κ}
    {n : ℕ} {p : Bool} {x : κ} {m : ℕ} {q : Bool} {z : κ}
    (h : HeuristicFrontier g stop n p x m q z) :
    ∃ moves, PathToLeaf (heuristicTree g stop n x) moves (g.score z) := by
  induction h with
  | horizon p x => exact ⟨[], .leaf _⟩
  | @leaf n p x h =>
      refine ⟨[], ?_⟩
      have htree : heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
        simp [heuristicTree, h]
      rw [htree]
      exact .leaf _
  | step hstop hsucc hy h ih =>
      obtain ⟨moves, hpath⟩ := ih
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
      refine ⟨i :: moves, ?_⟩
      rw [heuristicTree_succ_of_not_stop g _ hstop hsucc]
      exact .cons (by rw [List.getElem?_map, hi]; rfl) hpath

/-- **A built tree has no empty inner nodes.** For every game graph, stopping rule, cap, and
position, `heuristicTree g stop n x` satisfies `GameTree.NoEmptyNodes`, because a position without
successors becomes a leaf instead of an empty node. The principal variation and the strategy
guarantees of `CSLibExt.Algorithms.Lean.GameTree.BestMove` therefore apply to a built tree without
an extra invariant for the caller to discharge. -/
theorem heuristicTree_noEmptyNodes (g : GameGraph κ α) (stop : StoppingRule κ) (n : ℕ)
    (x : κ) : (heuristicTree g stop n x).NoEmptyNodes := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
      by_cases hleaf : stop (n + 1) x = true ∨ g.successors x = []
      · have htree : heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
          simp [heuristicTree, hleaf]
        rw [htree]
        trivial
      · have hstop : stop (n + 1) x = false := by
          cases h' : stop (n + 1) x with
          | false => rfl
          | true => exact absurd (Or.inl h') hleaf
        have hsucc : g.successors x ≠ [] := fun h' => hleaf (Or.inr h')
        rw [heuristicTree_succ_of_not_stop g n hstop hsucc]
        refine ⟨?_, GameTree.noEmptyNodesList_iff.mpr ?_⟩
        · simp [hsucc]
        · intro t ht
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp ht
          exact ih y

private theorem foldr_max_le {xs : List ℕ} {n : ℕ} (h : ∀ x ∈ xs, x ≤ n) :
    List.foldr max 0 xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- **The cap really is a cap.** The height of `heuristicTree g stop n x` is at most $n$ for every
game graph, stopping rule, and position. A rule can shorten some lines, and it can't lengthen any
of them past the cap the caller chose. -/
theorem heuristicTree_height_le (g : GameGraph κ α) (stop : StoppingRule κ) (n : ℕ) (x : κ) :
    GameTree.height (heuristicTree g stop n x) ≤ n := by
  induction n generalizing x with
  | zero => simp [GameTree.height]
  | succ n ih =>
      by_cases hleaf : stop (n + 1) x = true ∨ g.successors x = []
      · have htree : heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
          simp [heuristicTree, hleaf]
        rw [htree]
        simp [GameTree.height]
      · have hstop : stop (n + 1) x = false := by
          cases h' : stop (n + 1) x with
          | false => rfl
          | true => exact absurd (Or.inl h') hleaf
        have hsucc : g.successors x ≠ [] := fun h' => hleaf (Or.inr h')
        rw [heuristicTree_succ_of_not_stop g n hstop hsucc]
        have hheight : GameTree.height
            (.node ((g.successors x).map (heuristicTree g stop n))) =
            1 + List.foldr max 0
              (((g.successors x).map (heuristicTree g stop n)).map GameTree.height) := by
          simp [GameTree.height]
        rw [hheight]
        have hle : List.foldr max 0
            (((g.successors x).map (heuristicTree g stop n)).map GameTree.height) ≤ n := by
          apply foldr_max_le
          intro h hh
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hh
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp ht
          exact ih y
        omega

private theorem leavesList_map_le {f h : κ → GameTree α} {xs : List κ}
    (hle : ∀ x ∈ xs, leaves (f x) ≤ leaves (h x)) :
    leavesList (xs.map f) ≤ leavesList (xs.map h) := by
  induction xs with
  | nil => simp [leavesList]
  | cons x xs ih =>
      simp only [List.map_cons, leavesList]
      exact Nat.add_le_add (hle x (by simp)) (ih fun y hy => hle y (by simp [hy]))

/-- **The uniform unfolding always has a leaf.** For every game graph, depth, and position,
`graphTree g n x` has at least one leaf, since terminal positions become leaves rather than empty
inner nodes. -/
theorem one_le_leaves_graphTree (g : GameGraph κ α) (n : ℕ) (x : κ) :
    1 ≤ leaves (graphTree g n x) := by
  induction n generalizing x with
  | zero => simp [leaves]
  | succ n ih =>
      by_cases h : g.successors x = []
      · simp [graphTree, h, leaves]
      · rw [graphTree_succ_of_ne_nil g n h]
        obtain ⟨y, ys, hy⟩ : ∃ y ys, g.successors x = y :: ys := by
          cases h' : g.successors x with
          | nil => exact absurd h' h
          | cons y ys => exact ⟨y, ys, rfl⟩
        simp only [hy, List.map_cons, leaves, leavesList]
        have := ih (x := y)
        omega

/-- **Stopping early never adds leaves.** For every game graph, stopping rule, cap $n$, and
position $x$, the variable-depth tree has at most as many leaves as the uniform depth-$n$ unfolding
`graphTree g n x`. This is a statement about the trees, not about running time: testing the rule and
generating successors aren't in the leaf-evaluation cost model, and a rule that's expensive to test
can still lose in practice while winning here. -/
theorem leaves_heuristicTree_le_graphTree (g : GameGraph κ α) (stop : StoppingRule κ)
    (n : ℕ) (x : κ) : leaves (heuristicTree g stop n x) ≤ leaves (graphTree g n x) := by
  induction n generalizing x with
  | zero => simp [leaves]
  | succ n ih =>
      by_cases hleaf : stop (n + 1) x = true ∨ g.successors x = []
      · have htree : heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
          simp [heuristicTree, hleaf]
        rw [htree]
        simpa [leaves] using one_le_leaves_graphTree g (n + 1) x
      · have hstop : stop (n + 1) x = false := by
          cases h' : stop (n + 1) x with
          | false => rfl
          | true => exact absurd (Or.inl h') hleaf
        have hsucc : g.successors x ≠ [] := fun h' => hleaf (Or.inr h')
        rw [heuristicTree_succ_of_not_stop g n hstop hsucc, graphTree_succ_of_ne_nil g n hsucc]
        simp only [leaves]
        exact leavesList_map_le fun y _ => ih y

/-! ## The heuristic value, and search over the built tree -/

variable [LinearOrder α] [BoundedOrder α]

/-- **The value of a variable-depth build.** Let values lie in a bounded linear order. The
heuristic value of a position $x$ in a game graph $g$, under a stopping rule `stop`, with cap $n$
and player $p$ to move (`true` for the maximizer), is the minimax value for $p$ of the tree the
rule builds. The name keeps the approximation visible at every use: this is the value of the built
tree, and the theorems in the next section say what has to hold on its frontier before it's also
the value of the underlying game. Derived here. -/
def heuristicValue (g : GameGraph κ α) (stop : StoppingRule κ) (n : ℕ) (p : Bool)
    (x : κ) : α :=
  minimax p (heuristicTree g stop n x)

/-- **One step of heuristic evaluation.** Let values lie in a bounded linear order. If the rule
doesn't stop at $x$ with cap $n + 1$ and $x$ has a successor, then the heuristic value of $x$ for
$p$ is `minimaxList p` of the trees built from its successors with cap $n$: the best of their
heuristic values with the other player to move. -/
theorem heuristicValue_succ_of_not_stop (g : GameGraph κ α) {stop : StoppingRule κ} (n : ℕ)
    (p : Bool) {x : κ} (hstop : stop (n + 1) x = false) (hsucc : g.successors x ≠ []) :
    heuristicValue g stop (n + 1) p x =
      minimaxList p ((g.successors x).map (heuristicTree g stop n)) := by
  simp [heuristicValue, heuristicTree_succ_of_not_stop g n hstop hsucc, minimax]

/-- **Never stopping gives the depth-limited graph value.** For every game graph, depth, player,
and position, the heuristic value under a rule that never stops is `graphValue g n p x`. This is
`heuristicTree_neverStop` read through `minimax`, so the transposition-table results about
`graphValue` and the results here are about the same uniform search. -/
theorem heuristicValue_neverStop (g : GameGraph κ α) (n : ℕ) (p : Bool) (x : κ) :
    heuristicValue g (fun _ _ => false) n p x = graphValue g n p x := by
  simp [heuristicValue, graphValue, heuristicTree_neverStop]

/-- **Fail-soft search of a built tree is correct for the heuristic value.** Let $a < b$ in a
bounded linear order. Searching `heuristicTree g stop n x` fail-soft for player $p$ with window
$[a, b]$ satisfies Fishburn's relation for `heuristicValue g stop n p x`: a result strictly inside
the window is that value, and a result outside bounds it on the appropriate side. Pruning doesn't
need to know how the leaves got their scores, which is exactly why this says nothing on its own
about the underlying game. -/
theorem alphaBetaSoft_heuristicTree_fishburn {g : GameGraph κ α} {stop : StoppingRule κ}
    {n : ℕ} {p : Bool} {a b : α} {x : κ} (hab : a < b) :
    Fishburn a b (heuristicValue g stop n p x)
      (alphaBetaSoft p a b (heuristicTree g stop n x)).ret :=
  alphaBetaSoft_fishburn p _ hab

/-- **Full-window fail-soft search returns the heuristic value.** For either player $p$, searching
a variable-depth tree with the window $[\bot, \top]$ returns `heuristicValue g stop n p x` exactly,
the degenerate bounded order included. -/
theorem alphaBetaSoft_heuristicTree_bot_top (g : GameGraph κ α) (stop : StoppingRule κ)
    (n : ℕ) (p : Bool) (x : κ) :
    (alphaBetaSoft p ⊥ ⊤ (heuristicTree g stop n x)).ret = heuristicValue g stop n p x :=
  alphaBetaSoft_bot_top p _

/-- **The principal variation ends at a frontier position worth the heuristic value.** Let values
lie in a bounded linear order. For either player $p$ to move, `principalVariation p` of a built
tree leads to a leaf, and that leaf is the score of a position $z$ on the frontier the rule built,
with some depth $m$ remaining and player $q$ to move there; moreover `g.score z` is the heuristic
value of the root. So the line optimal play follows in the approximation really does end where
expansion stopped, rather than at a terminal position the program never looked at. -/
theorem principalVariation_heuristicTree (g : GameGraph κ α) (stop : StoppingRule κ)
    (n : ℕ) (p : Bool) (x : κ) :
    ∃ m q z, HeuristicFrontier g stop n p x m q z ∧
      PathToLeaf (heuristicTree g stop n x)
        (principalVariation p (heuristicTree g stop n x)) (g.score z) ∧
      g.score z = heuristicValue g stop n p x := by
  have hpath := principalVariation_pathToLeaf p (heuristicTree_noEmptyNodes g stop n x)
  obtain ⟨m, q, z, hfrontier, hscore⟩ := exists_heuristicFrontier_of_pathToLeaf hpath
  exact ⟨m, q, z, hfrontier, hscore ▸ hpath, hscore.symm⟩

/-- **The move a heuristic search chooses, and what it's optimal for.** Let values lie in a
bounded linear order, and suppose the rule doesn't stop at $x$ with cap $n + 1$ and $x$ has a
successor. Then `bestMove p` of the built tree returns an index $i$ and the heuristic value of the
root, and the successor $y$ at index $i$ has that same heuristic value with the other player to
move and cap $n$. The statement doesn't restate which successor a tie chooses;
`exists_bestMoveList` is where that specification lives.

The statement is deliberately about heuristic values on both sides. It says the program plays the
best move of the tree it built, and it doesn't say that move is best in the underlying game; that
would need frontier exactness of the kind the next section assumes, for the root and for the
successors being compared. -/
theorem exists_bestMove_heuristicTree {g : GameGraph κ α} {stop : StoppingRule κ} {n : ℕ}
    {p : Bool} {x : κ} (hstop : stop (n + 1) x = false) (hsucc : g.successors x ≠ []) :
    ∃ i y, (g.successors x)[i]? = some y ∧
      (bestMove p (heuristicTree g stop (n + 1) x)).ret =
        some (i, heuristicValue g stop (n + 1) p x) ∧
      heuristicValue g stop n (!p) y = heuristicValue g stop (n + 1) p x := by
  have hmap : (g.successors x).map (heuristicTree g stop n) ≠ [] := by simp [hsucc]
  obtain ⟨i, m, hr, hspec⟩ := exists_bestMoveList (p := p) hmap
  have hvalue : m = heuristicValue g stop (n + 1) p x := by
    rw [heuristicValue_succ_of_not_stop g n p hstop hsucc]
    exact bestMoveList_snd hr
  have hbest : (bestMove p (heuristicTree g stop (n + 1) x)).ret = some (i, m) := by
    rw [heuristicTree_succ_of_not_stop g n hstop hsucc]
    exact hr
  cases p with
  | true =>
      obtain ⟨t, ht, hm, -, -, -⟩ := hspec
      rw [List.getElem?_map] at ht
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ht
      exact ⟨i, y, hy, hvalue ▸ hbest, by simpa [heuristicValue] using hm.symm.trans hvalue⟩
  | false =>
      obtain ⟨t, ht, hm, -, -, -⟩ := hspec
      rw [List.getElem?_map] at ht
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ht
      exact ⟨i, y, hy, hvalue ▸ hbest, by simpa [heuristicValue] using hm.symm.trans hvalue⟩

/-! ## Accuracy for the underlying game -/

/-- **A value function for the underlying game.** Let values lie in a bounded linear order. A
function $v$, taking the player to move and a position, is a value function for a game graph $g$
when it satisfies the Bellman equation at every position with successors: $v\ p\ x$ is the best,
for $p$, of the values of the successors of $x$ with the other player to move. Writing that best
value as `minimaxList` of one leaf per successor keeps one definition of "best" in the development
rather than introducing a fold beside it.

The equation alone doesn't pick out the value a caller intends, and it's worth saying so: a
constant function satisfies it on any graph, and a graph with cycles generally has many solutions
that disagree about infinite play. The theorems below are therefore conditional on a $v$ the caller
has already justified, and their frontier hypotheses are what tie that $v$ to the scores in the
tree. Nothing is said at terminal positions here either, since that's exactly where a frontier
hypothesis has to speak. Derived here. -/
def GameGraph.IsValue (g : GameGraph κ α) (v : Bool → κ → α) : Prop :=
  ∀ p x, g.successors x ≠ [] →
    v p x = minimaxList p ((g.successors x).map fun y => .leaf (v (!p) y))

private theorem minimaxList_map_le {f h : κ → GameTree α} {xs : List κ} (p : Bool)
    (hle : ∀ x ∈ xs, minimax (!p) (f x) ≤ minimax (!p) (h x)) :
    minimaxList p (xs.map f) ≤ minimaxList p (xs.map h) := by
  induction xs with
  | nil => cases p <;> simp [minimaxList]
  | cons x xs ih =>
      have hx := hle x (by simp)
      have hrest := ih fun y hy => hle y (by simp [hy])
      cases p <;> simp only [List.map_cons, minimaxList, Bool.not_true, Bool.not_false] at *
      · exact min_le_min hx hrest
      · exact max_le_max hx hrest

/-- **Scores that don't underestimate the frontier don't underestimate the root.** Let $v$ be a
value function for $g$ in a bounded linear order, and suppose that at every position $z$ on the
frontier built from $x$ with cap $n$ and player $p$ to move — with $q$ to move at $z$ itself — the
underlying value $v\ q\ z$ is at most the heuristic `g.score z`. Then $v\ p\ x$ is at most
`heuristicValue g stop n p x`.

The hypothesis is only about that frontier. The heuristic may be wrong in either direction at
positions expansion passed through, and at positions it never reached, without disturbing the
conclusion, since those scores don't occur in the tree. -/
theorem GameGraph.IsValue.le_heuristicValue {g : GameGraph κ α} {v : Bool → κ → α}
    (hv : g.IsValue v)
    {stop : StoppingRule κ} {n : ℕ} {p : Bool} {x : κ}
    (hfrontier : ∀ m q z, HeuristicFrontier g stop n p x m q z → v q z ≤ g.score z) :
    v p x ≤ heuristicValue g stop n p x := by
  induction n generalizing p x with
  | zero => exact hfrontier 0 p x (.horizon p x)
  | succ n ih =>
      by_cases hleaf : stop (n + 1) x = true ∨ g.successors x = []
      · have htree : heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
          simp [heuristicTree, hleaf]
        have h := hfrontier (n + 1) p x (.leaf hleaf)
        simpa [heuristicValue, htree, minimax] using h
      · have hstop : stop (n + 1) x = false := by
          cases h' : stop (n + 1) x with
          | false => rfl
          | true => exact absurd (Or.inl h') hleaf
        have hsucc : g.successors x ≠ [] := fun h' => hleaf (Or.inr h')
        rw [heuristicValue_succ_of_not_stop g n p hstop hsucc, hv p x hsucc]
        apply minimaxList_map_le
        intro y hy
        have h := ih (p := !p) (x := y) fun m q z hz =>
          hfrontier m q z (.step hstop hsucc hy hz)
        simpa [heuristicValue, minimax] using h

/-- **Scores that don't overestimate the frontier don't overestimate the root.** Dually, let $v$
be a value function for $g$ in a bounded linear order, and suppose the heuristic `g.score z` is at
most $v\ q\ z$ at every frontier position $z$ built from $x$, with $q$ to move there. Then
`heuristicValue g stop n p x` is at most $v\ p\ x$. With the previous theorem this brackets
the underlying value whenever a caller can bracket its own heuristic on the frontier, and neither
direction needs a metric on values. -/
theorem GameGraph.IsValue.heuristicValue_le {g : GameGraph κ α} {v : Bool → κ → α}
    (hv : g.IsValue v)
    {stop : StoppingRule κ} {n : ℕ} {p : Bool} {x : κ}
    (hfrontier : ∀ m q z, HeuristicFrontier g stop n p x m q z → g.score z ≤ v q z) :
    heuristicValue g stop n p x ≤ v p x := by
  induction n generalizing p x with
  | zero => exact hfrontier 0 p x (.horizon p x)
  | succ n ih =>
      by_cases hleaf : stop (n + 1) x = true ∨ g.successors x = []
      · have htree : heuristicTree g stop (n + 1) x = .leaf (g.score x) := by
          simp [heuristicTree, hleaf]
        have h := hfrontier (n + 1) p x (.leaf hleaf)
        simpa [heuristicValue, htree, minimax] using h
      · have hstop : stop (n + 1) x = false := by
          cases h' : stop (n + 1) x with
          | false => rfl
          | true => exact absurd (Or.inl h') hleaf
        have hsucc : g.successors x ≠ [] := fun h' => hleaf (Or.inr h')
        rw [heuristicValue_succ_of_not_stop g n p hstop hsucc, hv p x hsucc]
        apply minimaxList_map_le
        intro y hy
        have h := ih (p := !p) (x := y) fun m q z hz =>
          hfrontier m q z (.step hstop hsucc hy hz)
        simpa [heuristicValue, minimax] using h

/-- **An exact frontier gives the exact underlying value.** Let $v$ be a value function for $g$ in
a bounded linear order, and suppose `g.score z` equals $v\ q\ z$ at every position $z$ on the
frontier built from $x$ with cap $n$, where $q$ is the player to move at $z$. Then
`heuristicValue g stop n p x` is $v\ p\ x$.

This is the condition under which a heuristic search stops being an approximation, and it's worth
noticing how little it asks for. A cap deep enough that every line ends terminally satisfies it when
terminal scores are exact, but so does a shallow build whose heuristic happens to be exact where it
stopped, and a stopping rule chosen precisely because the heuristic can be trusted at quiet
positions is aiming at this hypothesis. No other accuracy claim is made anywhere in the file. -/
theorem heuristicValue_eq_of_frontier_eq {g : GameGraph κ α} {v : Bool → κ → α}
    (hv : g.IsValue v) {stop : StoppingRule κ} {n : ℕ} {p : Bool} {x : κ}
    (hfrontier : ∀ m q z, HeuristicFrontier g stop n p x m q z → g.score z = v q z) :
    heuristicValue g stop n p x = v p x :=
  le_antisymm
    (hv.heuristicValue_le fun m q z hz => le_of_eq (hfrontier m q z hz))
    (hv.le_heuristicValue fun m q z hz => le_of_eq (hfrontier m q z hz).symm)

/-- **A build that only stops at terminal positions is exact.** Let $v$ be a value function for $g$
in a bounded linear order, suppose the score of every terminal position is its value for either
player to move, and suppose every position on the frontier built from $x$ is terminal. Then the
heuristic value at $x$ is $v\ p\ x$. The last hypothesis covers a cap deep enough to finish every
line, with or without a stopping rule, and it's stated on the frontier rather than as a bound on
the cap because a graph needn't have a finite longest line for a particular build to finish. -/
theorem heuristicValue_eq_of_frontier_terminal {g : GameGraph κ α} {v : Bool → κ → α}
    (hv : g.IsValue v) {stop : StoppingRule κ} {n : ℕ} {p : Bool} {x : κ}
    (hterminal : ∀ q z, g.successors z = [] → g.score z = v q z)
    (hfrontier : ∀ m q z, HeuristicFrontier g stop n p x m q z → g.successors z = []) :
    heuristicValue g stop n p x = v p x :=
  heuristicValue_eq_of_frontier_eq hv fun m q z hz => hterminal q z (hfrontier m q z hz)

end Cslib.Algorithms.Lean.AlphaBeta
