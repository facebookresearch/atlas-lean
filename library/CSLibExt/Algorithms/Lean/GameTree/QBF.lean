/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.BestMove
public import CSLibExt.Complexity.KeyTheorems.TQBFDefs

/-!
# Quantified Boolean formulas as game trees

A quantifier prefix is already a game, once you say who wants what: the existential player chooses
values hoping the matrix comes out true, the universal player chooses values hoping it doesn't.
This file makes that reading literal for the prenex CNF formulas ATLAS already has. It doesn't
introduce a second QBF type. The input is exactly what `EvalQBF` in
`CSLibExt.Complexity.KeyTheorems.TQBFDefs` takes — a prefix of pairs `(e, v)`, with `e` true for
$\exists$ and false for $\forall$, a CNF matrix in the existing `Cslib.Logic.LegacyPL.CNF`
representation, and an assignment for whatever the prefix hasn't bound — and the main theorem is
that the minimax value of the tree built from them is true exactly when `EvalQBF` holds.

One detail needs care, and it's the reason the construction takes the player to move as an argument.
`GameTree` alternates players at every level, while a prefix is under no such obligation: two
existential quantifiers in a row, or a universal quantifier first, are perfectly ordinary. Rather
than restrict to alternating prefixes, `treeFrom` inserts a node with a single child whenever the
next quantifier doesn't belong to the player to move. A forced move changes the parity and nothing
else, so an arbitrary prefix works, including a repeated or shadowed variable, a variable the
matrix doesn't mention, and free variables read off the given assignment.

What follows from the value theorem is the usual equipment of this folder, applied to a formula
rather than restated for one:

* Fail-soft alpha-beta search of the tree decides the formula
  (`alphaBetaSoft_tree_eq_true_iff`), with pruning doing whatever it can do on a tree whose leaves
  are `false` and `true`.
* The formula holds exactly when the existential player has a strategy forcing a true leaf, and
  fails exactly when the universal player has a strategy forcing a false one. Those are threshold
  determinacy at this tree, and they're the form in which a caller who wants a witness strategy,
  rather than a yes or a no, would use the construction.
* The tree has no empty inner nodes and exactly $2^k$ leaves for a prefix of length $k$, forced
  moves included, since a node with one child doesn't multiply anything.

## What this isn't

It isn't a QBF solver in any competitive sense, and it isn't a port of the Archive of Formal
Proofs entry by Bergström and Weber, which prompted looking at the question. That entry has a
general QBF datatype (`ExpansionSolver.thy`), a prenex CNF representation with quantifier sets
(`PCNF.thy`), simplification of the matrix under an assignment and existential closure of free
variables (`SearchSolver.thy`, `matrix_assign` and `pcnf_existential_closure`), a QDIMACS
parser (`Parser.thy`), and expansion and search solvers proved correct against its own
semantics. ATLAS already
settled its representation in `TQBFDefs`, so copying that apparatus would have created a second,
incompatible account of the same formulas. Here the matrix is evaluated only at leaves, the tree is
exponential in the prefix by construction, and there's no unit propagation, no clause learning, and
no simplification when a variable is assigned.

Nor does anything here touch the complexity of TQBF. `tqbfDec` additionally decodes a bitstring and
asks that the prefix permute the variables below its length and that the matrix stay inside them;
the game reading needs none of those conditions, and an exponential tree is evidence about neither
direction of a PSPACE statement. The value of the file is the bridge itself: quantifier games and
game-tree search are the same construction in ATLAS, and now there's a theorem saying so.

## References

* [A. Bergström and T. Weber, *Verified QBF Solving* (Archive of Formal Proofs,
  `QBF_Solver_Verification`)][bergstromWeber2024qbf]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta.QBF

open Cslib.Algorithms.Lean Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

/-! ## Evaluating the matrix, and building the tree -/

/-- **The truth value of a CNF matrix under an assignment.** Every clause has to contain a literal
the assignment makes true, where a literal $(v, b)$ is true when the assignment sends $v$ to $b$.
This is the computable companion of the existing `CNF.Satisfies`, and
`cnfValue_eq_true_iff` says the two agree; a leaf needs a value, and a proposition isn't one. -/
def cnfValue (φ : CNF) (a : ℕ → Bool) : Bool :=
  φ.all fun clause => clause.any fun lit => a lit.1 == lit.2

/-- **The computed matrix value is the existing satisfaction relation.** For every CNF matrix
$\varphi$ and assignment $a$, `cnfValue φ a` is true exactly when `CNF.Satisfies a φ` holds. An
empty matrix is true and an empty clause makes the matrix false, as they should. -/
theorem cnfValue_eq_true_iff {φ : CNF} {a : ℕ → Bool} :
    cnfValue φ a = true ↔ CNF.Satisfies a φ := by
  simp [cnfValue, CNF.Satisfies, CNFClause.Satisfies, CNFLiteral.Satisfies]

/-- **The game tree of a quantifier prefix, with a named player to move.** Let $p$ be the player
to move, where `true` is the existential player, who maximizes. With no quantifiers left, the tree
is a leaf carrying the truth value of the matrix under the assignment in hand. For a quantifier
$(e, v)$ belonging to $p$, the tree is a node whose two children assign $v$ true and false, in that
order, which is the order `EvalQBF` itself uses. For a quantifier belonging to the other player,
the tree first gives $p$ a node with a single child — a forced move, since `GameTree` alternates
players whether the prefix does or not — and then lets the quantifier's own player choose.

The assignment is threaded through `Function.update`, exactly as in `EvalQBF`, so a variable
quantified twice is shadowed the same way in both, and a variable the prefix never mentions keeps
the value the caller supplied. Derived here. -/
def treeFrom (p : Bool) : List (Bool × ℕ) → CNF → (ℕ → Bool) → GameTree Bool
  | [], φ, a => .leaf (cnfValue φ a)
  | (e, v) :: rest, φ, a =>
      if e = p then
        .node [treeFrom (!p) rest φ (Function.update a v true),
          treeFrom (!p) rest φ (Function.update a v false)]
      else
        .node [.node [treeFrom p rest φ (Function.update a v true),
          treeFrom p rest φ (Function.update a v false)]]

/-- **The game tree of a quantified CNF formula.** This is `treeFrom` with the existential player to
move at the root, so a formula beginning with $\forall$ starts with a forced move and then hands the
choice to the universal player. The arguments are those of `EvalQBF`: a prefix, a CNF matrix, and
an assignment for the variables the prefix doesn't bind. No well-formedness condition is imposed,
because the game doesn't need one. Derived here. -/
def tree (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) : GameTree Bool :=
  treeFrom true pref φ a

/-- **A quantifier tree has no empty inner nodes**, for either player to move, every prefix, matrix,
and assignment. Every node either offers the two values of a variable or forces a single move, so
completed play always reaches a matrix leaf. -/
theorem treeFrom_noEmptyNodes (p : Bool) (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    (treeFrom p pref φ a).NoEmptyNodes := by
  induction pref generalizing p a with
  | nil => trivial
  | cons q rest ih =>
      obtain ⟨e, v⟩ := q
      by_cases h : e = p
      · simp only [treeFrom, h, ↓reduceIte]
        refine ⟨by simp, GameTree.noEmptyNodesList_iff.mpr ?_⟩
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> exact ih _ _
      · simp only [treeFrom, h, ↓reduceIte]
        refine ⟨by simp, GameTree.noEmptyNodesList_iff.mpr ?_⟩
        intro t ht
        simp only [List.mem_singleton] at ht
        rw [ht]
        refine ⟨by simp, GameTree.noEmptyNodesList_iff.mpr ?_⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> exact ih _ _

/-- **A quantifier tree for $k$ quantifiers has $2^k$ leaves.** Forced moves don't change the
count, since a node with one child passes its child's leaves through, so the parity repair costs
depth and nothing else. -/
theorem leaves_treeFrom (p : Bool) (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    leaves (treeFrom p pref φ a) = 2 ^ pref.length := by
  induction pref generalizing p a with
  | nil => rfl
  | cons q rest ih =>
      obtain ⟨e, v⟩ := q
      by_cases h : e = p <;>
        simp [treeFrom, h, leaves, leavesList, ih, pow_succ, Nat.mul_comm, Nat.two_mul]

/-! ## The value of the tree is the truth of the formula -/

private theorem minimax_node_pair_true (s t : GameTree Bool) :
    minimax true (.node [s, t]) = true ↔ minimax false s = true ∨ minimax false t = true := by
  cases hs : minimax false s <;> cases ht : minimax false t <;>
    simp [minimax, minimaxList, hs, ht]

private theorem minimax_node_pair_false (s t : GameTree Bool) :
    minimax false (.node [s, t]) = true ↔ minimax true s = true ∧ minimax true t = true := by
  cases hs : minimax true s <;> cases ht : minimax true t <;>
    simp [minimax, minimaxList, hs, ht]

private theorem minimax_node_singleton (p : Bool) (t : GameTree Bool) :
    minimax p (.node [t]) = minimax (!p) t := by
  cases p <;> cases h : minimax false t <;> simp [minimax, minimaxList, h]

/-- **The minimax value of a quantifier tree is the truth of the formula.** For either player $p$
to move, every prefix, CNF matrix, and assignment, `minimax p (treeFrom p pref φ a)` is true
exactly when `EvalQBF pref φ a` holds. The player argument has to match on both sides, and that's
the whole content of the forced moves: whatever parity the prefix arrives with, each quantifier is
chosen by the player it belongs to, the existential player maximizing truth and the universal
player minimizing it.

No condition on the prefix is needed. Repeated quantifiers, a quantifier over a variable absent
from the matrix, free variables, and an empty matrix or clause all come out as `EvalQBF` has them,
because the construction follows its recursion case by case. Derived here. -/
theorem minimax_treeFrom_eq_true_iff (p : Bool) (pref : List (Bool × ℕ)) (φ : CNF)
    (a : ℕ → Bool) :
    minimax p (treeFrom p pref φ a) = true ↔ EvalQBF pref φ a := by
  induction pref generalizing p a with
  | nil => simpa [treeFrom, minimax, EvalQBF] using cnfValue_eq_true_iff
  | cons q rest ih =>
      obtain ⟨e, v⟩ := q
      cases p with
      | false =>
          cases e with
          | false =>
              simp only [treeFrom, ↓reduceIte, EvalQBF, Bool.false_eq_true, Bool.not_false]
              rw [minimax_node_pair_false, ih, ih]
          | true =>
              have htree : treeFrom false ((true, v) :: rest) φ a =
                  .node [.node [treeFrom false rest φ (Function.update a v true),
                    treeFrom false rest φ (Function.update a v false)]] := rfl
              rw [htree, minimax_node_singleton]
              simp only [Bool.not_false, EvalQBF, ↓reduceIte]
              rw [minimax_node_pair_true, ih, ih]
      | true =>
          cases e with
          | true =>
              simp only [treeFrom, ↓reduceIte, EvalQBF, Bool.not_true]
              rw [minimax_node_pair_true, ih, ih]
          | false =>
              have htree : treeFrom true ((false, v) :: rest) φ a =
                  .node [.node [treeFrom true rest φ (Function.update a v true),
                    treeFrom true rest φ (Function.update a v false)]] := rfl
              rw [htree, minimax_node_singleton]
              simp only [Bool.not_true, EvalQBF, Bool.false_eq_true, ↓reduceIte]
              rw [minimax_node_pair_false, ih, ih]

/-- **The value of a quantified formula's tree decides the formula.** `minimax true (tree pref φ
a)` is true exactly when `EvalQBF pref φ a` holds, which is
`minimax_treeFrom_eq_true_iff` at the root convention a caller usually wants. -/
theorem minimax_tree_eq_true_iff (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    minimax true (tree pref φ a) = true ↔ EvalQBF pref φ a :=
  minimax_treeFrom_eq_true_iff true pref φ a

/-- **Fail-soft alpha-beta search decides a quantified CNF formula.** Searching the formula's tree
with the full window $[\bot, \top]$, which for truth values is $[\mathrm{false}, \mathrm{true}]$,
returns true exactly when `EvalQBF pref φ a` holds. Pruning is doing real work here — an existential
node that has seen a true child, and a universal node that has seen a false one, cut off — but
the theorem hands the search a tree with $2^k$ leaves, so it's a correctness statement rather
than a claim about solving formulas in practice. -/
theorem alphaBetaSoft_tree_eq_true_iff (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    (alphaBetaSoft true ⊥ ⊤ (tree pref φ a)).ret = true ↔ EvalQBF pref φ a := by
  rw [alphaBetaSoft_bot_top]
  exact minimax_tree_eq_true_iff pref φ a

/-! ## Strategies for the two players -/

/-- **A formula holds exactly when the existential player can force a true matrix.** There is a
maximizing strategy forcing a leaf worth `true` in the formula's tree exactly when
`EvalQBF pref φ a` holds. Strategies here see the history of choices as well as the subtree in front
of them, so this is the usual Skolem reading of a prefix rather than a weaker one, and the witness
when the formula holds is the strategy the search extracts. -/
theorem exists_maxForces_tree_iff (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    (∃ σ, MaxForces true (tree pref φ a) (fun x => x = true) σ) ↔ EvalQBF pref φ a := by
  simp only [tree]
  rw [← minimax_treeFrom_eq_true_iff true pref φ a]
  have h := exists_maxForces_ge_iff (p := true) (treeFrom_noEmptyNodes true pref φ a) true
  constructor
  · rintro ⟨σ, hσ, hforce⟩
    exact Bool.eq_true_of_true_le (h.mp ⟨σ, hσ, fun τ moves x hplay => by
      rw [hforce τ moves x hplay]⟩)
  · intro hvalue
    obtain ⟨σ, hσ, hforce⟩ := h.mpr (by rw [hvalue])
    exact ⟨σ, hσ, fun τ moves x hplay => Bool.eq_true_of_true_le (hforce τ moves x hplay)⟩

/-- **A formula fails exactly when the universal player can force a false matrix.** There is a
minimizing strategy forcing a leaf worth `false` exactly when `EvalQBF pref φ a` doesn't hold.
With `exists_maxForces_tree_iff` this is determinacy for quantifier games, obtained from the
game-tree theorem rather than proved again by induction on the prefix. -/
theorem exists_minForces_tree_iff (pref : List (Bool × ℕ)) (φ : CNF) (a : ℕ → Bool) :
    (∃ τ, MinForces true (tree pref φ a) (fun x => x = false) τ) ↔ ¬EvalQBF pref φ a := by
  simp only [tree]
  rw [← minimax_treeFrom_eq_true_iff true pref φ a]
  have h := exists_minForces_le_iff (p := true) (treeFrom_noEmptyNodes true pref φ a) false
  cases hvalue : minimax true (treeFrom true pref φ a) with
  | false =>
      simp only [Bool.false_eq_true, not_false_eq_true, iff_true]
      obtain ⟨τ, hτ, hforce⟩ := h.mpr (by rw [hvalue])
      exact ⟨τ, hτ, fun σ moves x hplay => by
        cases x with
        | false => rfl
        | true => exact absurd (hforce σ moves true hplay) (by decide)⟩
  | true =>
      simp only [not_true_eq_false, iff_false]
      rintro ⟨τ, hτ, hforce⟩
      have hle := h.mp ⟨τ, hτ, fun σ moves x hplay => by rw [hforce σ moves x hplay]⟩
      rw [hvalue] at hle
      exact absurd hle (by decide)

end Cslib.Algorithms.Lean.AlphaBeta.QBF
