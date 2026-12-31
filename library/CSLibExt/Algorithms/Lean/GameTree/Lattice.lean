/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Alpha_Beta_Pruning/Alpha_Beta_Lattice.thy` (Archive of Formal Proofs, entry
`Alpha-Beta Pruning`, https://www.isa-afp.org/entries/Alpha_Beta_Pruning.html):
Copyright (c) Tobias Nipkow. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.FailSoft
public import Mathlib.Data.Set.Basic

/-!
# Alpha-beta pruning over distributive lattices

Alpha-beta pruning doesn't need its values to be linearly ordered. Sets of possible
situations, tuples of heuristic components, and other distributive lattices all support the
same search, once the maximizer's maximum becomes a join and the minimizer's minimum a meet.
This file develops that search on the `GameTree` of
`CSLibExt.Algorithms.Lean.GameTree.AlphaBeta`, which carries no order of its own, and it keeps
the same `Bool` player (`true` for the maximizer) and the same `TimeM` cost of one unit per
leaf evaluated. Distributivity is asked for only where a proof uses it: the searches, their
scan bounds, and their cost bounds are stated for a lattice.

The linear-order correctness statement doesn't survive the move. Fishburn's three cases assume
that a result lies below `a`, above `b`, or strictly between them, and a lattice element need
do none of those things; worse, a result that reaches `b` needn't be a lower bound for the
value, because the search may have joined part of the window into it.
`latticeAlphaBeta_set_counterexample_cutoff` and
`latticeAlphaBeta_set_counterexample_incomparable` are the book's two examples, at `Set Bool`,
and `latticeAlphaBeta_not_fishburn_cases` states what the first of them rules out.

Correctness instead goes through `LatticeBounded a b v r`, which says that the result `r`
lies between the value `v` cut down to `b` and the value raised to `a`. The relation implies
that `r` and `v` agree after clamping to the window, and it's strictly stronger than that
agreement. Unlike Fishburn's relation it needs no assumption on the window at all, so every
bounded correctness theorem below covers incomparable and crossed windows beside ordinary ones. The
main results are:

* `latticeAlphaBeta_bounded` and `latticeAlphaBetaSoft_bounded`: fail-hard and fail-soft
  search are both `LatticeBounded` for the lattice value, with the list companions the
  induction needs. Clamped agreement (Theorem 27.7), exactness for a value in the window, and
  exactness at the full window follow from those.
* `latticeAlphaBeta_bounded_soft`: a fail-hard result is `LatticeBounded` for the
  corresponding fail-soft result, so fail-soft search is at least as precise. The Archive
  entry states this and leaves the proof unfinished.
* `latticeAlphaBetaClamped_eq`: when `a ≤ b`, Bird and Hughes's clamping search returns the
  value clamped to the window outright, rather than a result that merely agrees with it after
  clamping. That's the one search correctness theorem here that does ask something of the window.
* `latticeBounded_iff_fishburn`, `latticeValue_eq_minimax`, and the search equalities at the
  end: over a linear order this is the search already in the library, not a second copy of it.

This file covers the unnegated searches of §27.4, its exercises included. Negated search for
De Morgan algebras (§27.4.4 and Exercise 27.10) isn't here. Neither are the Archive entry's
delayed-test variants `ab_sup3` and `ab_sup4`, which the book doesn't present, nor any
representation of distributive lattices by sets; the set statements at the end are
specializations, not a representation theorem.

## Decidability

The public searches are classical and take no decidability instance, because the motivating
examples don't have one to give: there's no `DecidableLE (Set β)` for an arbitrary `β`, and
asking for one would make every set theorem carry an instance the mathematics never needed.
`latticeAlphaBeta`, `latticeAlphaBetaSoft`, and `latticeAlphaBetaClamped`, with their scans,
are therefore `noncomputable`. To unfold one in a proof, unfold the wrapper and its computable
form together, as in `simp only [latticeAlphaBeta, latticeAlphaBetaComputable]`.

Computation isn't given up, though. Each search first appears in a computable form —
`latticeAlphaBetaComputable` and its kin, taking `DecidableLE α`, or `DecidableEq α` for the
clamping search, whose cutoff test is an equality — and the classical search is that
definition at the classical instance. The agreement lemmas, such as
`latticeAlphaBeta_eq_computable`, say the two are equal whenever a caller has an instance,
since any two ways of deciding the same proposition agree. A caller at `Finset Bool` or
`Fin 3 × Fin 3` can therefore run the computable form and read every theorem here as a theorem
about what ran, cost included; the tests do exactly that. There's one theorem surface, not
one per form.

## Cost

A leaf evaluation costs one unit and everything else is free, as in the linear files. Each
search evaluates at most as many leaves as the tree has (`latticeAlphaBeta_time_le` and its
companions), with no assumption on the window. The leaf-count equality between fail-soft and
fail-hard search that `FailSoft` proves for `a < b` doesn't carry over, even with `a < b`: the
fail-hard search folds the window into its result, so it can reach a cutoff that the fail-soft
accumulator hasn't reached, and the tests run a two-leaf example where the two evaluate
different numbers of leaves.

## References

* [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant Approach*
  (Chapter 27, §27.4)][nipkow2025functional]
* [T. Nipkow, *Alpha-Beta Pruning* (Archive of Formal Proofs,
  `Alpha_Beta_Lattice.thy`)][nipkow2024alphabeta]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u

/-! ## The bounded relation -/

section Relation

variable {α : Type u} [Lattice α]

/-- **Boundedness in a window.** Let $a$, $b$, $v$ and $r$ lie in a lattice.
`LatticeBounded a b v r` says that $r$ approximates $v$ for the window $[a, b]$ in two
inequalities: $b \sqcap v \le r$, so $r$ accounts for everything of $v$ that lies below $b$,
and $r \le a \sqcup v$, so $r$ contains nothing beyond $v$ and the window's lower end. Over a
linear order with $a < b$ this is Fishburn's relation (`latticeBounded_iff_fishburn`), but
this form doesn't case on where $r$ sits, which is why it still means something when $r$ is
incomparable with both ends of the window. It presupposes nothing about $a$ and $b$, and it
needs only a lattice.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.8)][nipkow2025functional]. -/
def LatticeBounded (a b v r : α) : Prop :=
  b ⊓ v ≤ r ∧ r ≤ a ⊔ v

/-- The bounded relation is decidable whenever the lattice order is. -/
instance instDecidableLatticeBounded [DecidableLE α] (a b v r : α) :
    Decidable (LatticeBounded a b v r) := by
  unfold LatticeBounded; infer_instance

/-- **A value is bounded for itself.** For all $a$, $b$ and $v$ in a lattice,
`LatticeBounded a b v v` holds, with no assumption on the window. -/
theorem LatticeBounded.refl {a b v : α} : LatticeBounded a b v v :=
  ⟨inf_le_right, le_sup_right⟩

/-- **The bounded relation is transitive at a fixed window.** If $y$ is `LatticeBounded` for
$x$ and $z$ is `LatticeBounded` for $y$, both for the window $[a, b]$ in a lattice, then $z$
is `LatticeBounded` for $x$. Chaining approximations therefore can't lose the window, much
as `Fishburn.trans` records for a linear order. Derived here. -/
theorem LatticeBounded.trans {a b x y z : α} (h₁ : LatticeBounded a b x y)
    (h₂ : LatticeBounded a b y z) : LatticeBounded a b x z :=
  ⟨(le_inf inf_le_left h₁.1).trans h₂.1, h₂.2.trans (sup_le le_sup_left h₁.2)⟩

/-- **A bounded result for a value in the window is exact.** If $a \le v \le b$ in a lattice
and $r$ is `LatticeBounded` for $v$ and the window $[a, b]$, then $r = v$. The window may be a
single point, since the relation never asked for $a < b$ in the first place. -/
theorem LatticeBounded.eq_of_le_of_le {a b v r : α} (ha : a ≤ v) (hb : v ≤ b)
    (h : LatticeBounded a b v r) : r = v :=
  le_antisymm (by simpa [sup_eq_right.mpr ha] using h.2)
    (by simpa [inf_eq_right.mpr hb] using h.1)

/-- **A bounded result at the full window is the value.** Let values lie in a bounded lattice.
If `LatticeBounded ⊥ ⊤ v r` holds, then $r = v$. This is the step that turns each correctness
theorem below into exactness for the widest window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`,
`bounded_bot_top`)][nipkow2024alphabeta]. -/
theorem LatticeBounded.eq_of_bot_top [BoundedOrder α] {v r : α}
    (h : LatticeBounded ⊥ ⊤ v r) : r = v := by
  have h₁ := h.1
  have h₂ := h.2
  simp only [top_inf_eq] at h₁
  simp only [bot_sup_eq] at h₂
  exact le_antisymm h₂ h₁

end Relation

section RelationDistrib

variable {α : Type u} [DistribLattice α]

/-- **Boundedness implies clamped agreement.** If $r$ is `LatticeBounded` for $v$ and the
window $[a, b]$ in a distributive lattice, then clamping both to that window gives the same
element, $a \sqcup r \sqcap b = a \sqcup v \sqcap b$. Theorem 27.7 states correctness in this
clamped form, so proving the stronger relation first makes that theorem a corollary.
Distributivity enters here, and no assumption on the window does.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.8)][nipkow2025functional]. -/
theorem LatticeBounded.clamp_eq {a b v r : α} (h : LatticeBounded a b v r) :
    a ⊔ r ⊓ b = a ⊔ v ⊓ b := by
  apply le_antisymm
  · refine sup_le le_sup_left ((inf_le_inf h.2 le_rfl).trans ?_)
    rw [inf_sup_right]
    exact sup_le (inf_le_left.trans le_sup_left) le_sup_right
  · refine sup_le le_sup_left (le_sup_right.trans' ?_)
    exact le_inf ((by rw [inf_comm] : v ⊓ b = b ⊓ v).le.trans h.1) inf_le_right

/-- **Clamped agreement doesn't imply boundedness.** Even over the natural numbers, and even
with $0 < 1$, clamping can't tell the result $2$ from the value $1$ in the window $[0, 1]$,
although $2$ isn't `LatticeBounded` for $1$ there. The bounded relation is genuinely the
stronger statement, which is the counterexample Exercise 27.8 asks for.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.8)][nipkow2025functional]. -/
theorem clamp_eq_not_latticeBounded :
    (0 : ℕ) < 1 ∧ (0 : ℕ) ⊔ 2 ⊓ 1 = 0 ⊔ 1 ⊓ 1 ∧ ¬ LatticeBounded (0 : ℕ) 1 1 2 := by
  simp [LatticeBounded]

end RelationDistrib

/-! ## Evaluation -/

section Evaluation

variable {α : Type u} [Lattice α] [BoundedOrder α]

mutual
/-- **Lattice value of a game tree.** Let values lie in a bounded lattice. The lattice value
of a game tree with player $p$ to move is defined recursively: a leaf is worth the value it
carries; an inner node is worth, for the maximizer, the join of the values of its children
with the minimizer to move, and for the minimizer, the meet of the values of its children with
the maximizer to move. An inner node without children is worth $\bot$ to the maximizer and
$\top$ to the minimizer, which is where the bounds are needed. A join needn't be attained by
any child, so this value can be an element no single move achieves; the tests show a tree over
sets where that happens.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.2, Figure 27.5, `supinf` and `infsup`)][nipkow2025functional]. -/
def latticeValue : Bool → GameTree α → α
  | _, .leaf x => x
  | p, .node ts => latticeValueList p ts

/-- **Lattice value of a list of positions.** Let values lie in a bounded lattice. For a
player $p$ and a finite list of game trees, the value for $p$ combines their values with the
other player to move: for the maximizer, the join of these values, or $\bot$ if the list is
empty; for the minimizer, the meet, or $\top$ if the list is empty.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.2, Figure 27.5, `sups` and `infs`)][nipkow2025functional]. -/
def latticeValueList : Bool → List (GameTree α) → α
  | true, [] => ⊥
  | false, [] => ⊤
  | true, t :: ts => latticeValue false t ⊔ latticeValueList true ts
  | false, t :: ts => latticeValue true t ⊓ latticeValueList false ts
end

end Evaluation

/-!
The list proofs below all share a shape. Once the induction hypotheses are in hand, what's
left is a lattice calculation about one child's value, the remaining children's value, and
whether the search cut off. At a cutoff, everything hinges on the cutoff test itself: the
unexamined children contribute at most `b` once they're cut down to it, and the test says `b`
is already accounted for. Without a cutoff, the hypothesis for the tail supplies the missing
half, and distributivity glues the two halves together. Those calculations live beside the
search that needs them, as private lemmas.
-/

/-! ## Fail-hard search -/

section FailHard

variable {α : Type u} [Lattice α]

mutual
/-- **Fail-hard lattice alpha-beta pruning, computable form.** Let values lie in a lattice
with a decidable order and let $p$ be the player to move, `true` for the maximizer. The search
with window $[a, b]$ returns the value of a leaf at a cost of one unit, and on an inner node
runs the scan of its children for $p$ with that window. `latticeAlphaBeta` is this definition
at the classical instance and is the form the theorems are about;
`latticeAlphaBeta_eq_computable` relates the two. The definition needs neither distributivity
nor bounds.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.2, Figure 27.5, `ab_sup` and `ab_inf`)][nipkow2025functional]. -/
def latticeAlphaBetaComputable [DecidableLE α] : Bool → α → α → GameTree α → TimeM ℕ α
  | _, _, _, .leaf x => do
      TimeM.tick 1
      pure x
  | p, a, b, .node ts => latticeAlphaBetaListComputable p a b ts

/-- **Fail-hard scan of the children, computable form.** Given the player $p$ to move, values
$a$ and $b$ in a lattice with a decidable order, and a list of game trees, the scan runs the
search for the other player on the children in order, each time with the current window. The
maximizer replaces $a$ by $a \sqcup v$, where $v$ is the child's returned value, and stops as
soon as $b \le a$, returning the new $a$; if it never stops early it returns the final $a$
($a$ itself for an empty list). The minimizer replaces $b$ by $b \sqcap v$ and stops as soon
as $b \le a$. The cost is the total cost of the children evaluated.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.2, Figure 27.5, `ab_sups` and `ab_infs`)][nipkow2025functional]. -/
def latticeAlphaBetaListComputable [DecidableLE α] :
    Bool → α → α → List (GameTree α) → TimeM ℕ α
  | true, a, _, [] => pure a
  | false, _, b, [] => pure b
  | true, a, b, t :: ts => do
      let v ← latticeAlphaBetaComputable false a b t
      let a' := a ⊔ v
      if b ≤ a' then pure a' else latticeAlphaBetaListComputable true a' b ts
  | false, a, b, t :: ts => do
      let v ← latticeAlphaBetaComputable true a b t
      let b' := b ⊓ v
      if b' ≤ a then pure b' else latticeAlphaBetaListComputable false a b' ts
end

/-- **Fail-hard lattice alpha-beta pruning.** Let values lie in a lattice and let $p$ be the
player to move, `true` for the maximizer. Fail-hard search with window $[a, b]$ returns the
value of a leaf at a cost of one unit, and on an inner node runs `latticeAlphaBetaList` on its
children for $p$ with that window, so a node without moves returns an end of the window.

The cutoff tests are decided classically, which is what lets this search apply at `Set β` for
an arbitrary `β`. It won't evaluate; `latticeAlphaBetaComputable` is the same search for a
caller who has a decidable order, and `latticeAlphaBeta_eq_computable` says the two agree.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.2, Figure 27.5)][nipkow2025functional]. -/
noncomputable def latticeAlphaBeta (p : Bool) (a b : α) (t : GameTree α) : TimeM ℕ α :=
  @latticeAlphaBetaComputable α _ (Classical.decRel (· ≤ ·)) p a b t

/-- **Fail-hard scan of the children.** Given the player $p$ to move, values $a$ and $b$ in a
lattice, and a list of game trees, the scan searches the children in order for the other
player. The maximizer folds each child's value into $a$ by a join and stops as soon as $b$
lies below the result; the minimizer folds by a meet into $b$ and stops as soon as the result
lies below $a$. An exhausted scan returns the end of the window it was moving, and an empty
list returns that end at once. The tests are classical, as in `latticeAlphaBeta`.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.2, Figure 27.5)][nipkow2025functional]. -/
noncomputable def latticeAlphaBetaList (p : Bool) (a b : α) (ts : List (GameTree α)) :
    TimeM ℕ α :=
  @latticeAlphaBetaListComputable α _ (Classical.decRel (· ≤ ·)) p a b ts

/-- **The classical fail-hard search is the computable one.** Whenever the lattice order is
decidable, `latticeAlphaBeta p a b t = latticeAlphaBetaComputable p a b t`, cost included,
because any two ways of deciding the same proposition agree. Every theorem about the classical
search is therefore a theorem about a run of the computable one. -/
theorem latticeAlphaBeta_eq_computable [DecidableLE α] (p : Bool) (a b : α)
    (t : GameTree α) : latticeAlphaBeta p a b t = latticeAlphaBetaComputable p a b t := by
  unfold latticeAlphaBeta; congr 1; exact Subsingleton.elim _ _

/-- **The classical fail-hard scan is the computable one.** Whenever the lattice order is
decidable, `latticeAlphaBetaList p a b ts = latticeAlphaBetaListComputable p a b ts`, cost
included. -/
theorem latticeAlphaBetaList_eq_computable [DecidableLE α] (p : Bool) (a b : α)
    (ts : List (GameTree α)) :
    latticeAlphaBetaList p a b ts = latticeAlphaBetaListComputable p a b ts := by
  unfold latticeAlphaBetaList; congr 1; exact Subsingleton.elim _ _

/-- **Lower bound for the maximizer's scan.** Let values lie in a lattice. For all values $a$
and $b$ and every finite list of game trees, the value returned by the fail-hard scan with the
maximizer to move and window $[a, b]$ is at least $a$, with no assumption on the window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`,
`ab_sups_ge_a`)][nipkow2024alphabeta]. -/
theorem le_latticeAlphaBetaList_true (a b : α) :
    ∀ ts : List (GameTree α), a ≤ (latticeAlphaBetaList true a b ts).ret
  | [] => le_rfl
  | t :: ts => by
      have ih := le_latticeAlphaBetaList_true (a ⊔ (latticeAlphaBeta false a b t).ret) b ts
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, TimeM.ret_bind]
      split_ifs
      · exact le_sup_left
      · exact le_sup_left.trans ih

/-- **Upper bound for the minimizer's scan.** Let values lie in a lattice. For all values $a$
and $b$ and every finite list of game trees, the value returned by the fail-hard scan with the
minimizer to move and window $[a, b]$ is at most $b$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`,
`ab_infs_le_b`)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaList_false_le (a b : α) :
    ∀ ts : List (GameTree α), (latticeAlphaBetaList false a b ts).ret ≤ b
  | [] => le_rfl
  | t :: ts => by
      have ih := latticeAlphaBetaList_false_le a (b ⊓ (latticeAlphaBeta true a b t).ret) ts
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, TimeM.ret_bind]
      split_ifs
      · exact inf_le_left
      · exact ih.trans inf_le_left

mutual
/-- **Fail-hard search evaluates at most as many leaves as the tree has.** For either player
$p$, all values $a$ and $b$ in a lattice, and every game tree $t$, fail-hard search run on $t$
for $p$ with window $[a, b]$ evaluates at most `leaves t` leaves, each leaf evaluation costing
one unit. The bound needs no assumption on the window. Derived here, since the source has no
cost monad. -/
theorem latticeAlphaBeta_time_le : ∀ (p : Bool) (a b : α) (t : GameTree α),
    (latticeAlphaBeta p a b t).time ≤ leaves t
  | _, _, _, .leaf x => by simp [latticeAlphaBeta, latticeAlphaBetaComputable, leaves]
  | p, a, b, .node ts => by
      simp only [latticeAlphaBeta, latticeAlphaBetaComputable, leaves]
      exact latticeAlphaBetaList_time_le p a b ts

/-- **Cost of the fail-hard scan.** For either player $p$, all values $a$ and $b$ in a
lattice, and every list $ts$ of game trees, the fail-hard scan of $ts$ for $p$ with window
$[a, b]$ evaluates at most as many leaves as the trees in $ts$ have in total. Derived here. -/
theorem latticeAlphaBetaList_time_le : ∀ (p : Bool) (a b : α) (ts : List (GameTree α)),
    (latticeAlphaBetaList p a b ts).time ≤ leavesList ts
  | true, _, _, [] => by
      simp [latticeAlphaBetaList, latticeAlphaBetaListComputable, leavesList]
  | false, _, _, [] => by
      simp [latticeAlphaBetaList, latticeAlphaBetaListComputable, leavesList]
  | true, a, b, t :: ts => by
      have h₁ := latticeAlphaBeta_time_le false a b t
      have h₂ := latticeAlphaBetaList_time_le true (a ⊔ (latticeAlphaBeta false a b t).ret) b ts
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, leavesList,
        TimeM.time_bind]
      split_ifs
      · simp only [TimeM.time_pure]
        exact h₁.trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add h₁ h₂
  | false, a, b, t :: ts => by
      have h₁ := latticeAlphaBeta_time_le true a b t
      have h₂ := latticeAlphaBetaList_time_le false a (b ⊓ (latticeAlphaBeta true a b t).ret) ts
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, leavesList,
        TimeM.time_bind]
      split_ifs
      · simp only [TimeM.time_pure]
        exact h₁.trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add h₁ h₂
end

end FailHard

section FailHardCorrectness

variable {α : Type u} [DistribLattice α]

private theorem latticeBounded_sup_cut {a b v w r : α} (h : LatticeBounded a b v r)
    (hc : b ≤ a ⊔ r) : LatticeBounded a b (v ⊔ w) (a ⊔ r) :=
  ⟨by rw [inf_sup_left]
      exact sup_le (h.1.trans le_sup_right) (inf_le_left.trans hc),
   sup_le le_sup_left (h.2.trans (sup_le_sup le_rfl le_sup_left))⟩

private theorem latticeBounded_sup_rec {a b v w r s : α} (h : LatticeBounded a b v r)
    (ih : LatticeBounded (a ⊔ r) b w s) (hge : a ⊔ r ≤ s) :
    LatticeBounded a b (v ⊔ w) s :=
  ⟨by rw [inf_sup_left]
      exact sup_le (h.1.trans (le_sup_right.trans hge)) ih.1,
   ih.2.trans (sup_le
     (sup_le le_sup_left (h.2.trans (sup_le_sup le_rfl le_sup_left)))
     (le_sup_right.trans le_sup_right))⟩

private theorem latticeBounded_inf_cut {a b v w r : α} (h : LatticeBounded a b v r)
    (hc : b ⊓ r ≤ a) : LatticeBounded a b (v ⊓ w) (b ⊓ r) :=
  ⟨le_inf inf_le_left ((inf_le_inf le_rfl inf_le_left).trans h.1),
   hc.trans le_sup_left⟩

private theorem latticeBounded_inf_rec {a b v w r s : α} (h : LatticeBounded a b v r)
    (ih : LatticeBounded a (b ⊓ r) w s) (hle : s ≤ b ⊓ r) :
    LatticeBounded a b (v ⊓ w) s := by
  refine ⟨(le_inf (le_inf inf_le_left ((inf_le_inf le_rfl inf_le_left).trans h.1))
    (inf_le_right.trans inf_le_right)).trans ih.1, ?_⟩
  have h₁ : s ≤ (a ⊔ v) ⊓ (a ⊔ w) :=
    le_inf ((hle.trans inf_le_right).trans h.2) ih.2
  rwa [← sup_inf_left] at h₁

variable [BoundedOrder α]

mutual
/-- **Fail-hard lattice alpha-beta is correct.** Let $t$ be a game tree over a bounded
distributive lattice, $p$ the player to move, and $a$ and $b$ any two values. The result of
fail-hard search with window $[a, b]$ is `LatticeBounded` for the lattice value of $t$ and
that window: it's at least the value cut down to $b$ and at most the value raised to $a$.
There's no hypothesis relating $a$ and $b$, which is the point of the relation — the window
may be empty, crossed, or incomparable, and the statement still says exactly what the search
established.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.8)][nipkow2025functional]. -/
theorem latticeAlphaBeta_bounded : ∀ (p : Bool) (a b : α) (t : GameTree α),
    LatticeBounded a b (latticeValue p t) (latticeAlphaBeta p a b t).ret
  | _, _, _, .leaf x => by
      simp only [latticeAlphaBeta, latticeAlphaBetaComputable, latticeValue, TimeM.ret_bind,
        TimeM.ret_pure]
      exact LatticeBounded.refl
  | p, a, b, .node ts => by
      simp only [latticeAlphaBeta, latticeAlphaBetaComputable, latticeValue]
      exact latticeAlphaBetaList_bounded p a b ts

/-- **Correctness of the fail-hard scan.** Let $ts$ be a list of game trees over a bounded
distributive lattice, $p$ the player to move, and $a$ and $b$ any two values. The result of
the fail-hard scan of $ts$ for $p$ with window $[a, b]$ is `LatticeBounded` for
`latticeValueList p ts` and that window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `bounded_val_ab`, list
parts)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaList_bounded : ∀ (p : Bool) (a b : α) (ts : List (GameTree α)),
    LatticeBounded a b (latticeValueList p ts) (latticeAlphaBetaList p a b ts).ret
  | true, a, b, [] => by
      simp [latticeAlphaBetaList, latticeAlphaBetaListComputable, latticeValueList,
        LatticeBounded]
  | false, a, b, [] => by
      simp [latticeAlphaBetaList, latticeAlphaBetaListComputable, latticeValueList,
        LatticeBounded]
  | true, a, b, t :: ts => by
      have ht := latticeAlphaBeta_bounded false a b t
      have ih := latticeAlphaBetaList_bounded true (a ⊔ (latticeAlphaBeta false a b t).ret) b ts
      have hge := le_latticeAlphaBetaList_true (a ⊔ (latticeAlphaBeta false a b t).ret) b ts
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, latticeValueList,
        TimeM.ret_bind]
      split_ifs with hc
      · exact latticeBounded_sup_cut ht hc
      · exact latticeBounded_sup_rec ht ih hge
  | false, a, b, t :: ts => by
      have ht := latticeAlphaBeta_bounded true a b t
      have ih := latticeAlphaBetaList_bounded false a (b ⊓ (latticeAlphaBeta true a b t).ret) ts
      have hle := latticeAlphaBetaList_false_le a (b ⊓ (latticeAlphaBeta true a b t).ret) ts
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, latticeValueList,
        TimeM.ret_bind]
      split_ifs with hc
      · exact latticeBounded_inf_cut ht hc
      · exact latticeBounded_inf_rec ht ih hle
end

/-- **Fail-hard search agrees with the value after clamping (Theorem 27.7).** For either
player $p$, any window $[a, b]$, and every game tree $t$ over a bounded distributive lattice,
clamping the fail-hard result to the window gives the same element as clamping the lattice
value. The book proves this form directly and asks for the stronger relation in an exercise;
here it's a corollary of `latticeAlphaBeta_bounded`.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.3, Theorem 27.7)][nipkow2025functional]. -/
theorem latticeAlphaBeta_clamp_eq (p : Bool) (a b : α) (t : GameTree α) :
    a ⊔ (latticeAlphaBeta p a b t).ret ⊓ b = a ⊔ latticeValue p t ⊓ b :=
  (latticeAlphaBeta_bounded p a b t).clamp_eq

/-- **The fail-hard scan agrees with the value after clamping.** For either player $p$, any
window $[a, b]$, and every list $ts$ of game trees over a bounded distributive lattice,
clamping the scan's result to the window gives the same element as clamping
`latticeValueList p ts`.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.3, Theorem 27.7, list parts)][nipkow2025functional]. -/
theorem latticeAlphaBetaList_clamp_eq (p : Bool) (a b : α) (ts : List (GameTree α)) :
    a ⊔ (latticeAlphaBetaList p a b ts).ret ⊓ b = a ⊔ latticeValueList p ts ⊓ b :=
  (latticeAlphaBetaList_bounded p a b ts).clamp_eq

/-- **Fail-hard search is exact for a value in the window.** If the lattice value of $t$ for
$p$ lies between $a$ and $b$, then fail-hard search with window $[a, b]$ returns it exactly.
A single-point window is allowed, since the bounded relation never asked for $a < b$. -/
theorem latticeAlphaBeta_exact {p : Bool} {a b : α} {t : GameTree α}
    (ha : a ≤ latticeValue p t) (hb : latticeValue p t ≤ b) :
    (latticeAlphaBeta p a b t).ret = latticeValue p t :=
  (latticeAlphaBeta_bounded p a b t).eq_of_le_of_le ha hb

/-- **Fail-hard search at the full window returns the lattice value.** For either player $p$
and every game tree $t$ over a bounded distributive lattice,
`(latticeAlphaBeta p ⊥ ⊤ t).ret = latticeValue p t`. Unlike the linear case there's no
degenerate order to worry about, because the correctness theorem never assumed $a < b$.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.3, Corollary 27.8)][nipkow2025functional]. -/
theorem latticeAlphaBeta_bot_top (p : Bool) (t : GameTree α) :
    (latticeAlphaBeta p ⊥ ⊤ t).ret = latticeValue p t :=
  (latticeAlphaBeta_bounded p ⊥ ⊤ t).eq_of_bot_top

end FailHardCorrectness

/-! ## Why the linear specification doesn't carry over -/

/-- **A result that reaches the top of the window needn't bound the value.** Over `Set Bool`,
take $a = \{\mathrm{false}\}$, $b = \{\mathrm{false}, \mathrm{true}\}$, so that $a < b$, and
a tree whose only move leads to the leaf $\{\mathrm{true}\}$. The value is $\{\mathrm{true}\}$
and the search returns $b$ itself, because it joined $\{\mathrm{false}\}$ from the window with
$\{\mathrm{true}\}$ from the tree. Fishburn's third case would read a result at or above $b$
as a lower bound for the value, and Knuth and Moore's would conclude $b \le v$; neither
conclusion holds here.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.2.1)][nipkow2025functional]. -/
theorem latticeAlphaBeta_set_counterexample_cutoff :
    ({false} : Set Bool) < {false, true} ∧
      latticeValue true (.node [.leaf ({true} : Set Bool)]) = {true} ∧
      (latticeAlphaBeta true ({false} : Set Bool) {false, true}
        (.node [.leaf {true}])).ret = {false, true} ∧
      ({false, true} : Set Bool) ≤ (latticeAlphaBeta true ({false} : Set Bool) {false, true}
        (.node [.leaf {true}])).ret ∧
      ¬ (latticeAlphaBeta true ({false} : Set Bool) {false, true}
        (.node [.leaf {true}])).ret ≤ latticeValue true (.node [.leaf {true}]) ∧
      ¬ ({false, true} : Set Bool) ≤ latticeValue true (.node [.leaf {true}]) := by
  have hv : latticeValue true (.node [.leaf ({true} : Set Bool)]) = {true} := by
    simp [latticeValue, latticeValueList]
  have hr : (latticeAlphaBeta true ({false} : Set Bool) {false, true}
      (.node [.leaf {true}])).ret = {false, true} := by
    simp [latticeAlphaBeta, latticeAlphaBetaComputable, latticeAlphaBetaListComputable,
      Set.pair_comm false true]
  have hnot : ¬ ({false, true} : Set Bool) ≤ {true} := by
    intro h
    have := h (by simp : false ∈ ({false, true} : Set Bool))
    simp at this
  refine ⟨by rw [lt_iff_le_and_ne]; exact ⟨by simp, by simp [Set.ext_iff]⟩, hv, hr,
    by rw [hr], by rw [hr, hv]; exact hnot, by rw [hv]; exact hnot⟩

/-- **The three linear cases don't cover the possibilities.** Over `Set Bool`, with
$a = \emptyset$, $b = \{\mathrm{true}\}$, and a tree whose only move leads to
$\{\mathrm{false}\}$, both the value and the result are $\{\mathrm{false}\}$. That element is
strictly above $a$ and incomparable with $b$, so it satisfies none of the three alternatives
the linear specification cases on, and the specification says nothing at all about this
search. The bounded relation has no such gap, which is why this file is stated through it.

The book prints the search result as $\{\mathrm{true}\}$; that's a typo, since
$\{\mathrm{true}\}$ would satisfy the third case. The Archive entry has $\{\mathrm{false}\}$.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.2.1)][nipkow2025functional]. -/
theorem latticeAlphaBeta_set_counterexample_incomparable :
    latticeValue true (.node [.leaf ({false} : Set Bool)]) = {false} ∧
      (latticeAlphaBeta true (∅ : Set Bool) {true} (.node [.leaf {false}])).ret = {false} ∧
      ¬ (latticeAlphaBeta true (∅ : Set Bool) {true} (.node [.leaf {false}])).ret ≤ ∅ ∧
      ¬ ({true} : Set Bool) ≤
        (latticeAlphaBeta true (∅ : Set Bool) {true} (.node [.leaf {false}])).ret ∧
      ¬ ((∅ : Set Bool) < (latticeAlphaBeta true (∅ : Set Bool) {true}
          (.node [.leaf {false}])).ret ∧
        (latticeAlphaBeta true (∅ : Set Bool) {true} (.node [.leaf {false}])).ret <
          ({true} : Set Bool)) := by
  have hv : latticeValue true (.node [.leaf ({false} : Set Bool)]) = {false} := by
    simp [latticeValue, latticeValueList]
  have hr : (latticeAlphaBeta true (∅ : Set Bool) {true} (.node [.leaf {false}])).ret =
      {false} := by
    simp [latticeAlphaBeta, latticeAlphaBetaComputable, latticeAlphaBetaListComputable]
  have h₁ : ¬ ({false} : Set Bool) ≤ ∅ := by
    intro h
    have := h (by simp : false ∈ ({false} : Set Bool))
    simp at this
  have h₂ : ¬ ({true} : Set Bool) ≤ {false} := by
    intro h
    have := h (by simp : true ∈ ({true} : Set Bool))
    simp at this
  have h₃ : ¬ ({false} : Set Bool) < {true} := by
    intro h
    have := h.le (by simp : false ∈ ({false} : Set Bool))
    simp at this
  exact ⟨hv, hr, by rw [hr]; exact h₁, by rw [hr]; exact h₂,
    by rw [hr]; exact fun h => h₃ h.2⟩

/-- **Fishburn's three cases aren't a lattice correctness statement.** It's not the case that
for every window with $a < b$ and every tree over `Set Bool`, the fail-hard result is an upper
bound for the value when it lies at or below $a$, exact when it lies strictly inside, and a
lower bound when it lies at or above $b$. Those are the clauses of `Fishburn`, which is stated
for a linear order; the cutoff counterexample above breaks the third of them. -/
theorem latticeAlphaBeta_not_fishburn_cases :
    ¬ ∀ (a b : Set Bool) (t : GameTree (Set Bool)), a < b →
      ((latticeAlphaBeta true a b t).ret ≤ a →
          latticeValue true t ≤ (latticeAlphaBeta true a b t).ret) ∧
        (a < (latticeAlphaBeta true a b t).ret ∧ (latticeAlphaBeta true a b t).ret < b →
          (latticeAlphaBeta true a b t).ret = latticeValue true t) ∧
        (b ≤ (latticeAlphaBeta true a b t).ret →
          (latticeAlphaBeta true a b t).ret ≤ latticeValue true t) := by
  intro h
  obtain ⟨hab, -, -, hle, hnot, -⟩ := latticeAlphaBeta_set_counterexample_cutoff
  exact hnot ((h _ _ _ hab).2.2 hle)

/-! ## Fail-soft search -/

section FailSoft

variable {α : Type u} [Lattice α] [BoundedOrder α]

mutual
/-- **Fail-soft lattice alpha-beta pruning, computable form.** Let values lie in a bounded
lattice with a decidable order and let $p$ be the player to move. The search with window
$[a, b]$ returns the value of a leaf at a cost of one unit, and on an inner node runs the
fail-soft scan of its children, starting the accumulator at $\bot$ for the maximizer and at
$\top$ for the minimizer. `latticeAlphaBetaSoft` is this definition at the classical instance.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.9, `ab_sup'` and `ab_inf'`)][nipkow2025functional]. -/
def latticeAlphaBetaSoftComputable [DecidableLE α] :
    Bool → α → α → GameTree α → TimeM ℕ α
  | _, _, _, .leaf x => do
      TimeM.tick 1
      pure x
  | true, a, b, .node ts => latticeAlphaBetaSoftListComputable true a b ⊥ ts
  | false, a, b, .node ts => latticeAlphaBetaSoftListComputable false a b ⊤ ts

/-- **Fail-soft scan of the children, computable form.** Given the player $p$, a window
$[a, b]$, an accumulator $m$ holding the best value seen so far, and a list of game trees over
a bounded lattice with a decidable order, the scan searches the children in order for the
other player. The maximizer searches each child with window $[m \sqcup a, b]$, replaces $m$ by
$m \sqcup v$, and stops as soon as $b \le m$; the minimizer searches with $[a, m \sqcap b]$,
replaces $m$ by $m \sqcap v$, and stops as soon as $m \le a$. Either way it returns the
accumulator itself, $m$ for an empty list, rather than an end of the window.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.9, `ab_sups'` and
`ab_infs'`)][nipkow2025functional]. -/
def latticeAlphaBetaSoftListComputable [DecidableLE α] :
    Bool → α → α → α → List (GameTree α) → TimeM ℕ α
  | _, _, _, m, [] => pure m
  | true, a, b, m, t :: ts => do
      let v ← latticeAlphaBetaSoftComputable false (m ⊔ a) b t
      let m' := m ⊔ v
      if b ≤ m' then pure m' else latticeAlphaBetaSoftListComputable true a b m' ts
  | false, a, b, m, t :: ts => do
      let v ← latticeAlphaBetaSoftComputable true a (m ⊓ b) t
      let m' := m ⊓ v
      if m' ≤ a then pure m' else latticeAlphaBetaSoftListComputable false a b m' ts
end

/-- **Fail-soft lattice alpha-beta pruning.** Let values lie in a bounded lattice and let $p$
be the player to move, `true` for the maximizer. Fail-soft search with window $[a, b]$ keeps
the best value it has actually seen apart from the window, starting that accumulator at $\bot$
for the maximizer and at $\top$ for the minimizer, so a node without moves returns $\bot$ or
$\top$ where the fail-hard search can only report an end of the window. A leaf costs one unit.

The cutoff tests are classical, as in `latticeAlphaBeta`, so this search applies at `Set β`
and won't evaluate. `latticeAlphaBetaSoftComputable` runs when the order is decidable, and
`latticeAlphaBetaSoft_eq_computable` says the two agree.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.9)][nipkow2025functional]. -/
noncomputable def latticeAlphaBetaSoft (p : Bool) (a b : α) (t : GameTree α) : TimeM ℕ α :=
  @latticeAlphaBetaSoftComputable α _ _ (Classical.decRel (· ≤ ·)) p a b t

/-- **Fail-soft scan of the children.** Given the player $p$, a window $[a, b]$, an accumulator
$m$, and a list of game trees over a bounded lattice, the scan searches the children in order
for the other player, narrowing each child's window by what the accumulator already accounts
for. It returns the accumulator itself, $m$ for an empty list. The tests are classical, as in
`latticeAlphaBetaSoft`.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.9)][nipkow2025functional]. -/
noncomputable def latticeAlphaBetaSoftList (p : Bool) (a b m : α) (ts : List (GameTree α)) :
    TimeM ℕ α :=
  @latticeAlphaBetaSoftListComputable α _ _ (Classical.decRel (· ≤ ·)) p a b m ts

/-- **The classical fail-soft search is the computable one.** Whenever the lattice order is
decidable, `latticeAlphaBetaSoft p a b t = latticeAlphaBetaSoftComputable p a b t`, cost
included. -/
theorem latticeAlphaBetaSoft_eq_computable [DecidableLE α] (p : Bool) (a b : α)
    (t : GameTree α) :
    latticeAlphaBetaSoft p a b t = latticeAlphaBetaSoftComputable p a b t := by
  unfold latticeAlphaBetaSoft; congr 1; exact Subsingleton.elim _ _

/-- **The classical fail-soft scan is the computable one.** Whenever the lattice order is
decidable, the two scans are equal, cost included. -/
theorem latticeAlphaBetaSoftList_eq_computable [DecidableLE α] (p : Bool) (a b m : α)
    (ts : List (GameTree α)) :
    latticeAlphaBetaSoftList p a b m ts = latticeAlphaBetaSoftListComputable p a b m ts := by
  unfold latticeAlphaBetaSoftList; congr 1; exact Subsingleton.elim _ _

/-- **The maximizer's fail-soft scan never goes below its accumulator.** For all values $a$,
$b$ and $m$ in a bounded lattice and every list of game trees, the fail-soft scan for the
maximizer with window $[a, b]$ and accumulator $m$ returns at least $m$, with no assumption on
the window.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`,
`ab_sups'_ge_m`)][nipkow2024alphabeta]. -/
theorem le_latticeAlphaBetaSoftList_true (a b m : α) :
    ∀ ts : List (GameTree α), m ≤ (latticeAlphaBetaSoftList true a b m ts).ret
  | [] => le_rfl
  | t :: ts => by
      have ih := le_latticeAlphaBetaSoftList_true a b
        (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ts
      simp only [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, TimeM.ret_bind]
      split_ifs
      · exact le_sup_left
      · exact le_sup_left.trans ih

/-- **The minimizer's fail-soft scan never goes above its accumulator.** For all values $a$,
$b$ and $m$ in a bounded lattice and every list of game trees, the fail-soft scan for the
minimizer returns at most $m$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`,
`ab_infs'_le_m`)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaSoftList_false_le (a b m : α) :
    ∀ ts : List (GameTree α), (latticeAlphaBetaSoftList false a b m ts).ret ≤ m
  | [] => le_rfl
  | t :: ts => by
      have ih := latticeAlphaBetaSoftList_false_le a b
        (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ts
      simp only [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, TimeM.ret_bind]
      split_ifs
      · exact inf_le_left
      · exact ih.trans inf_le_left

mutual
/-- **Fail-soft search evaluates at most as many leaves as the tree has.** For either player
$p$, all values $a$ and $b$ in a bounded lattice, and every game tree $t$, fail-soft search
with window $[a, b]$ evaluates at most `leaves t` leaves, with no assumption on the window.
Derived here, since the source has no cost monad. -/
theorem latticeAlphaBetaSoft_time_le : ∀ (p : Bool) (a b : α) (t : GameTree α),
    (latticeAlphaBetaSoft p a b t).time ≤ leaves t
  | _, _, _, .leaf x => by
      simp [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, leaves]
  | true, a, b, .node ts => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, leaves]
      exact latticeAlphaBetaSoftList_time_le true a b ⊥ ts
  | false, a, b, .node ts => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, leaves]
      exact latticeAlphaBetaSoftList_time_le false a b ⊤ ts

/-- **Cost of the fail-soft scan.** For either player $p$, all values $a$, $b$ and $m$ in a
bounded lattice, and every list $ts$ of game trees, the fail-soft scan evaluates at most as
many leaves as the trees in $ts$ have in total. Derived here. -/
theorem latticeAlphaBetaSoftList_time_le :
    ∀ (p : Bool) (a b m : α) (ts : List (GameTree α)),
      (latticeAlphaBetaSoftList p a b m ts).time ≤ leavesList ts
  | _, _, _, _, [] => by
      simp [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, leavesList]
  | true, a, b, m, t :: ts => by
      have h₁ := latticeAlphaBetaSoft_time_le false (m ⊔ a) b t
      have h₂ := latticeAlphaBetaSoftList_time_le true a b
        (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ts
      simp only [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, leavesList,
        TimeM.time_bind]
      split_ifs
      · simp only [TimeM.time_pure]; exact h₁.trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add h₁ h₂
  | false, a, b, m, t :: ts => by
      have h₁ := latticeAlphaBetaSoft_time_le true a (m ⊓ b) t
      have h₂ := latticeAlphaBetaSoftList_time_le false a b
        (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ts
      simp only [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, leavesList,
        TimeM.time_bind]
      split_ifs
      · simp only [TimeM.time_pure]; exact h₁.trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add h₁ h₂
end

end FailSoft

section FailSoftCorrectness

variable {α : Type u} [DistribLattice α]

/-
Fail-soft search keeps the best value seen so far in `m`, separately from the window. The
calculations change less than the algorithm does: the cutoff test is now about `m ⊔ r`, and
the hypothesis for the tail talks about a window that the accumulator has narrowed.
-/

private theorem latticeBounded_soft_sup_cut {a b m v w r : α}
    (h : LatticeBounded (m ⊔ a) b v r) (hc : b ≤ m ⊔ r) :
    LatticeBounded (m ⊔ a) b (v ⊔ w) (m ⊔ r) :=
  ⟨by rw [inf_sup_left]
      exact sup_le (h.1.trans le_sup_right) (inf_le_left.trans hc),
   sup_le (le_sup_left.trans le_sup_left)
     (h.2.trans (sup_le_sup le_rfl le_sup_left))⟩

private theorem latticeBounded_soft_sup_rec {a b m v w r s : α}
    (h : LatticeBounded (m ⊔ a) b v r) (ih : LatticeBounded ((m ⊔ r) ⊔ a) b w s)
    (hge : m ⊔ r ≤ s) : LatticeBounded (m ⊔ a) b (v ⊔ w) s := by
  have hr : m ⊔ r ≤ (m ⊔ a) ⊔ (v ⊔ w) :=
    sup_le (le_sup_left.trans le_sup_left)
      (h.2.trans (sup_le_sup le_rfl le_sup_left))
  exact ⟨by rw [inf_sup_left]
            exact sup_le (h.1.trans (le_sup_right.trans hge)) ih.1,
         ih.2.trans (sup_le
           (sup_le hr (le_sup_right.trans le_sup_left))
           (le_sup_right.trans le_sup_right))⟩

private theorem latticeBounded_soft_inf_cut {a b m v w r : α}
    (h : LatticeBounded a (m ⊓ b) v r) (hc : m ⊓ r ≤ a) :
    LatticeBounded a (m ⊓ b) (v ⊓ w) (m ⊓ r) :=
  ⟨le_inf (inf_le_left.trans inf_le_left)
     ((inf_le_inf le_rfl inf_le_left).trans h.1),
   hc.trans le_sup_left⟩

private theorem latticeBounded_soft_inf_rec {a b m v w r s : α}
    (h : LatticeBounded a (m ⊓ b) v r) (ih : LatticeBounded a ((m ⊓ r) ⊓ b) w s)
    (hle : s ≤ m ⊓ r) : LatticeBounded a (m ⊓ b) (v ⊓ w) s := by
  refine ⟨(le_inf (le_inf (le_inf (inf_le_left.trans inf_le_left)
      ((inf_le_inf le_rfl inf_le_left).trans h.1)) (inf_le_left.trans inf_le_right))
    (inf_le_right.trans inf_le_right)).trans ih.1, ?_⟩
  have h₁ : s ≤ (a ⊔ v) ⊓ (a ⊔ w) :=
    le_inf ((hle.trans inf_le_right).trans h.2) ih.2
  rwa [← sup_inf_left] at h₁

variable [BoundedOrder α]

mutual
/-- **Fail-soft lattice alpha-beta is correct.** Let $t$ be a game tree over a bounded
distributive lattice, $p$ the player to move, and $a$ and $b$ any two values. The result of
fail-soft search with window $[a, b]$ is `LatticeBounded` for the lattice value of $t$ and
that window, again with no hypothesis relating $a$ and $b$. The tree statement looks exactly
like the fail-hard one; the extra precision lives in the list statements, where the accumulator
is visible, and in `latticeAlphaBeta_bounded_soft`.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.9)][nipkow2025functional]. -/
theorem latticeAlphaBetaSoft_bounded : ∀ (p : Bool) (a b : α) (t : GameTree α),
    LatticeBounded a b (latticeValue p t) (latticeAlphaBetaSoft p a b t).ret
  | _, _, _, .leaf x => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, latticeValue,
        TimeM.ret_bind, TimeM.ret_pure]
      exact LatticeBounded.refl
  | true, a, b, .node ts => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, latticeValue]
      have h := latticeAlphaBetaSoftList_true_bounded a b ⊥ ts
      simp only [bot_sup_eq] at h
      exact h
  | false, a, b, .node ts => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, latticeValue]
      have h := latticeAlphaBetaSoftList_false_bounded a b ⊤ ts
      simp only [top_inf_eq] at h
      exact h

/-- **Correctness of the maximizer's fail-soft scan.** Let $ts$ be a list of game trees over a
bounded distributive lattice, and let $a$, $b$ and $m$ be any values. The result of the
fail-soft scan for the maximizer, with window $[a, b]$ and accumulator $m$, is `LatticeBounded`
for `latticeValueList true ts` and the window $[m \sqcup a, b]$, in which the accumulator has
taken over part of the lower end's role.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `bounded_val_ab'`,
maximizing list part)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaSoftList_true_bounded : ∀ (a b m : α) (ts : List (GameTree α)),
    LatticeBounded (m ⊔ a) b (latticeValueList true ts)
      (latticeAlphaBetaSoftList true a b m ts).ret
  | a, b, m, [] => by
      simp [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, latticeValueList,
        LatticeBounded]
  | a, b, m, t :: ts => by
      have ht := latticeAlphaBetaSoft_bounded false (m ⊔ a) b t
      have ih := latticeAlphaBetaSoftList_true_bounded a b
        (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ts
      have hge := le_latticeAlphaBetaSoftList_true a b
        (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ts
      simp only [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, latticeValueList,
        TimeM.ret_bind]
      split_ifs with hc
      · exact latticeBounded_soft_sup_cut ht hc
      · exact latticeBounded_soft_sup_rec ht ih hge

/-- **Correctness of the minimizer's fail-soft scan.** Let $ts$ be a list of game trees over a
bounded distributive lattice, and let $a$, $b$ and $m$ be any values. The result of the
fail-soft scan for the minimizer is `LatticeBounded` for `latticeValueList false ts` and the
window $[a, m \sqcap b]$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `bounded_val_ab'`,
minimizing list part)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaSoftList_false_bounded : ∀ (a b m : α) (ts : List (GameTree α)),
    LatticeBounded a (m ⊓ b) (latticeValueList false ts)
      (latticeAlphaBetaSoftList false a b m ts).ret
  | a, b, m, [] => by
      simp [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, latticeValueList,
        LatticeBounded]
  | a, b, m, t :: ts => by
      have ht := latticeAlphaBetaSoft_bounded true a (m ⊓ b) t
      have ih := latticeAlphaBetaSoftList_false_bounded a b
        (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ts
      have hle := latticeAlphaBetaSoftList_false_le a b
        (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ts
      simp only [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable, latticeValueList,
        TimeM.ret_bind]
      split_ifs with hc
      · exact latticeBounded_soft_inf_cut ht hc
      · exact latticeBounded_soft_inf_rec ht ih hle
end

/-- **Fail-soft search agrees with the value after clamping.** For either player $p$, any
window $[a, b]$, and every game tree $t$ over a bounded distributive lattice, clamping the
fail-soft result to the window gives the same element as clamping the lattice value. This
needs no new induction, since `LatticeBounded.clamp_eq` does the work.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`,
`eq_mod_ab'_val`)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaSoft_clamp_eq (p : Bool) (a b : α) (t : GameTree α) :
    a ⊔ (latticeAlphaBetaSoft p a b t).ret ⊓ b = a ⊔ latticeValue p t ⊓ b :=
  (latticeAlphaBetaSoft_bounded p a b t).clamp_eq

/-- **Fail-soft search is exact for a value in the window.** If the lattice value of $t$ for
$p$ lies between $a$ and $b$, the fail-soft result for that window is the value itself. -/
theorem latticeAlphaBetaSoft_exact {p : Bool} {a b : α} {t : GameTree α}
    (ha : a ≤ latticeValue p t) (hb : latticeValue p t ≤ b) :
    (latticeAlphaBetaSoft p a b t).ret = latticeValue p t :=
  (latticeAlphaBetaSoft_bounded p a b t).eq_of_le_of_le ha hb

/-- **Fail-soft search at the full window returns the lattice value.** For either player $p$
and every game tree $t$ over a bounded distributive lattice,
`(latticeAlphaBetaSoft p ⊥ ⊤ t).ret = latticeValue p t`.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, the corollary to
`bounded_val_ab'`)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaSoft_bot_top (p : Bool) (t : GameTree α) :
    (latticeAlphaBetaSoft p ⊥ ⊤ t).ret = latticeValue p t :=
  (latticeAlphaBetaSoft_bounded p ⊥ ⊤ t).eq_of_bot_top

/-!
Comparing the two searches directly is the one genuinely awkward proof in this file, and the
Archive entry leaves it unfinished. The difficulty is easy to see after one child. The
fail-soft search has remembered `m ⊔ r` and keeps its original window, while the fail-hard
search has folded the child into its lower end and moved on with a window nobody chose at the
start, so an induction that only talks about matching windows has nothing to say about the
tail.

The fix is to let the fail-hard window be arbitrary, subject to an invariant. For a maximizing
list, its lower end `x` sits below the fail-soft search's effective lower end `m ⊔ a`, but
meeting both with `b` erases the difference, and its upper end `y` sits between `b` and
`x ⊔ b`. Those conditions say the windows differ only in parts that clamping can't see, and at
a child they turn into the dual conditions for a minimizing search, whose conditions turn back
in the same way.

Half of each list statement doesn't need any of this. Both searches are bounded for the true
value of the list, and one direction of the comparison follows from that alone; only the other
direction goes through the mutual induction.
-/

/-- The easy half for maximizing lists: both searches are bounded for the true value, and
`b ⊓ (m ⊔ a) ≤ x` covers the part of the fail-soft result that came from the window. -/
private theorem latticeAlphaBetaSoftList_true_bounded_lower (a b m x y : α)
    (ts : List (GameTree α)) (hbA : b ⊓ (m ⊔ a) ≤ x) (hby : b ≤ y) :
    b ⊓ (latticeAlphaBetaSoftList true a b m ts).ret ≤
      (latticeAlphaBetaList true x y ts).ret := by
  have hP := latticeAlphaBetaSoftList_true_bounded a b m ts
  have hQ := latticeAlphaBetaList_bounded true x y ts
  calc b ⊓ (latticeAlphaBetaSoftList true a b m ts).ret
      ≤ b ⊓ ((m ⊔ a) ⊔ latticeValueList true ts) := inf_le_inf le_rfl hP.2
    _ = b ⊓ (m ⊔ a) ⊔ b ⊓ latticeValueList true ts := inf_sup_left _ _ _
    _ ≤ (latticeAlphaBetaList true x y ts).ret :=
        sup_le (hbA.trans (le_latticeAlphaBetaList_true _ _ _))
          ((inf_le_inf hby le_rfl).trans hQ.1)

/-- The dual easy half. The fail-hard result stays below its upper end and below `a ⊔ v`, and
distributivity combines those into a bound in terms of what the fail-soft result captured. -/
private theorem latticeAlphaBetaSoftList_false_bounded_upper (a b m x y : α)
    (ts : List (GameTree α)) (hy : y ≤ a ⊔ m ⊓ b) (hx : x ≤ a) :
    (latticeAlphaBetaList false x y ts).ret ≤
      a ⊔ (latticeAlphaBetaSoftList false a b m ts).ret := by
  have hP := latticeAlphaBetaSoftList_false_bounded a b m ts
  have hQ := latticeAlphaBetaList_bounded false x y ts
  have h₁ : (latticeAlphaBetaList false x y ts).ret ≤
      (a ⊔ m ⊓ b) ⊓ (a ⊔ latticeValueList false ts) :=
    le_inf ((latticeAlphaBetaList_false_le _ _ _).trans hy)
      (hQ.2.trans (sup_le_sup hx le_rfl))
  rw [← sup_inf_left] at h₁
  exact h₁.trans (sup_le_sup le_rfl hP.1)

mutual
private theorem latticeAlphaBeta_bounded_soft_true_of :
    ∀ (a b x y : α) (t : GameTree α), x ≤ a → b ⊓ a ≤ x → b ≤ y → y ≤ x ⊔ b →
      LatticeBounded a b (latticeAlphaBetaSoft true a b t).ret
        (latticeAlphaBeta true x y t).ret
  | a, b, x, y, .leaf v, _, _, _, _ => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, latticeAlphaBeta,
        latticeAlphaBetaComputable, TimeM.ret_bind, TimeM.ret_pure]
      exact LatticeBounded.refl
  | a, b, x, y, .node ts, hx, hbA, hby, hy => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, latticeAlphaBeta,
        latticeAlphaBetaComputable]
      refine ⟨latticeAlphaBetaSoftList_true_bounded_lower a b ⊥ x y ts (by simpa using hbA) hby,
        latticeAlphaBetaList_true_le_soft_of a b ⊥ x y ts (by simpa using hx)
          (by simpa using hbA) hby hy⟩

private theorem latticeAlphaBeta_bounded_soft_false_of :
    ∀ (a b x y : α) (t : GameTree α), b ≤ y → y ≤ a ⊔ b → y ⊓ a ≤ x → x ≤ a →
      LatticeBounded a b (latticeAlphaBetaSoft false a b t).ret
        (latticeAlphaBeta false x y t).ret
  | a, b, x, y, .leaf v, _, _, _, _ => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, latticeAlphaBeta,
        latticeAlphaBetaComputable, TimeM.ret_bind, TimeM.ret_pure]
      exact LatticeBounded.refl
  | a, b, x, y, .node ts, hB, hy, hx, hxle => by
      simp only [latticeAlphaBetaSoft, latticeAlphaBetaSoftComputable, latticeAlphaBeta,
        latticeAlphaBetaComputable]
      refine ⟨latticeAlphaBetaSoftList_false_le_of a b ⊤ x y ts (by simpa using hB)
          (by simpa using hy) hx hxle,
        latticeAlphaBetaSoftList_false_bounded_upper a b ⊤ x y ts (by simpa using hy) hxle⟩

private theorem latticeAlphaBetaList_true_le_soft_of :
    ∀ (a b m x y : α) (ts : List (GameTree α)),
      x ≤ m ⊔ a → b ⊓ (m ⊔ a) ≤ x → b ≤ y → y ≤ x ⊔ b →
        (latticeAlphaBetaList true x y ts).ret ≤
          a ⊔ (latticeAlphaBetaSoftList true a b m ts).ret
  | a, b, m, x, y, [], hx, _, _, _ => by
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, latticeAlphaBetaSoftList,
        latticeAlphaBetaSoftListComputable, TimeM.ret_pure]
      exact hx.trans (by rw [sup_comm])
  | a, b, m, x, y, t :: ts, hx, hbA, hby, hy => by
      -- The invariant at this list gives the dual invariant at the child.
      have hyx : y ⊓ (m ⊔ a) ≤ x :=
        (inf_le_inf hy le_rfl).trans (by
          rw [inf_sup_right]; exact sup_le inf_le_left hbA)
      have ht := latticeAlphaBeta_bounded_soft_false_of (m ⊔ a) b x y t hby
        (hy.trans (sup_le_sup hx le_rfl)) hyx hx
      -- The child's result then restores the invariant for the tail.
      have hx' : x ⊔ (latticeAlphaBeta false x y t).ret ≤
          (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ⊔ a :=
        sup_le (hx.trans (sup_le_sup le_sup_left le_rfl))
          (ht.2.trans (by ac_rfl : (m ⊔ a) ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret =
            (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ⊔ a).le)
      have hbA' : b ⊓ ((m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ⊔ a) ≤
          x ⊔ (latticeAlphaBeta false x y t).ret := by
        rw [show (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ⊔ a =
              (m ⊔ a) ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret from by ac_rfl,
          inf_sup_left]
        exact sup_le (hbA.trans le_sup_left) (ht.1.trans le_sup_right)
      have hy' : y ≤ (x ⊔ (latticeAlphaBeta false x y t).ret) ⊔ b :=
        hy.trans (sup_le_sup le_sup_left le_rfl)
      have ih := latticeAlphaBetaList_true_le_soft_of a b _ _ y ts hx' hbA' hby hy'
      have hge := le_latticeAlphaBetaSoftList_true a b
        (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ts
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, latticeAlphaBetaSoftList,
        latticeAlphaBetaSoftListComputable, TimeM.ret_bind]
      split_ifs with hc hs hs
      · exact hx'.trans (sup_comm _ _).le
      · refine (hx'.trans (by rw [sup_comm] :
            (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ⊔ a ≤
              a ⊔ (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret))).trans ?_
        exact sup_le_sup le_rfl hge
      · -- If the fail-hard search hasn't cut off, the fail-soft one can't have either: its
        -- cutoff would put `b`, and then `y`, below the fail-hard lower end.
        exfalso
        apply hc
        have hle : b ≤ (m ⊔ (latticeAlphaBetaSoft false (m ⊔ a) b t).ret) ⊔ a :=
          hs.trans le_sup_left
        have hb : b ≤ x ⊔ (latticeAlphaBeta false x y t).ret := by
          rwa [inf_eq_left.mpr hle] at hbA'
        exact hy.trans (sup_le le_sup_left hb)
      · exact ih

private theorem latticeAlphaBetaSoftList_false_le_of :
    ∀ (a b m x y : α) (ts : List (GameTree α)),
      m ⊓ b ≤ y → y ≤ a ⊔ m ⊓ b → y ⊓ a ≤ x → x ≤ a →
        b ⊓ (latticeAlphaBetaSoftList false a b m ts).ret ≤
          (latticeAlphaBetaList false x y ts).ret
  | a, b, m, x, y, [], hB, _, _, _ => by
      simp only [latticeAlphaBetaList, latticeAlphaBetaListComputable, latticeAlphaBetaSoftList,
        latticeAlphaBetaSoftListComputable, TimeM.ret_pure, inf_comm b m]
      exact hB
  | a, b, m, x, y, t :: ts, hB, hy, hx, hxle => by
      have hyx : y ≤ x ⊔ m ⊓ b := by
        conv_lhs => rw [← inf_eq_left.mpr hy]
        rw [inf_sup_left]
        exact sup_le (hx.trans le_sup_left) (inf_le_right.trans le_sup_right)
      have ht := latticeAlphaBeta_bounded_soft_true_of a (m ⊓ b) x y t hxle
        ((inf_le_inf hB le_rfl).trans hx) hB hyx
      have hB' : (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ⊓ b ≤
          y ⊓ (latticeAlphaBeta true x y t).ret := by
        rw [show (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ⊓ b =
              (m ⊓ b) ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret from by ac_rfl]
        exact le_inf (inf_le_left.trans hB) ht.1
      have hy' : y ⊓ (latticeAlphaBeta true x y t).ret ≤
          a ⊔ (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ⊓ b := by
        have h₁ : y ⊓ (latticeAlphaBeta true x y t).ret ≤
            (a ⊔ m ⊓ b) ⊓ (a ⊔ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) :=
          le_inf (inf_le_left.trans hy) (inf_le_right.trans ht.2)
        rw [← sup_inf_left,
          show (m ⊓ b) ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret =
            (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ⊓ b from by ac_rfl] at h₁
        exact h₁
      have hx' : (y ⊓ (latticeAlphaBeta true x y t).ret) ⊓ a ≤ x :=
        (inf_le_inf inf_le_left le_rfl).trans hx
      have hB'' : b ⊓ (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ≤
          y ⊓ (latticeAlphaBeta true x y t).ret := by
        rwa [inf_comm b]
      have ih := latticeAlphaBetaSoftList_false_le_of a b _ x _ ts hB' hy' hx' hxle
      have hle := latticeAlphaBetaSoftList_false_le a b
        (m ⊓ (latticeAlphaBetaSoft true a (m ⊓ b) t).ret) ts
      simp only [latticeAlphaBetaSoftList, latticeAlphaBetaSoftListComputable,
        latticeAlphaBetaList, latticeAlphaBetaListComputable, TimeM.ret_bind]
      split_ifs with hs hc hc
      · exact hB''
      · exfalso
        apply hc
        have hya : y ⊓ (latticeAlphaBeta true x y t).ret ≤ a :=
          hy'.trans (sup_le le_rfl (inf_le_left.trans hs))
        rwa [inf_eq_left.mpr hya] at hx'
      · exact (inf_le_inf le_rfl hle).trans hB''
      · exact ih
end

/-- **Fail-soft search is at least as precise as fail-hard search.** For either player $p$,
any window $[a, b]$, and every game tree $t$ over a bounded distributive lattice, the fail-hard
result is `LatticeBounded` for the fail-soft result and that window. The fail-soft result can
therefore stand in for the value wherever the fail-hard statement asks for one, and
`LatticeBounded.trans` chains the two. The Archive entry states this as `bounded_ab'_ab` and
leaves the proof unfinished, so the proof here is the library's own; the drifted-window
invariant above is what it takes.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `bounded_ab'_ab`, stated
there without a proof)][nipkow2024alphabeta]. -/
theorem latticeAlphaBeta_bounded_soft (p : Bool) (a b : α) (t : GameTree α) :
    LatticeBounded a b (latticeAlphaBetaSoft p a b t).ret (latticeAlphaBeta p a b t).ret := by
  cases p
  · exact latticeAlphaBeta_bounded_soft_false_of a b a b t le_rfl le_sup_right inf_le_right le_rfl
  · exact latticeAlphaBeta_bounded_soft_true_of a b a b t le_rfl inf_le_right le_rfl le_sup_right

/-- **The maximizer's fail-hard scan is bounded for the fail-soft scan.** Let $a$, $b$ and $m$
be values in a bounded distributive lattice and $ts$ a list of game trees. The fail-hard scan
starting at $m \sqcup a$ is `LatticeBounded` for the fail-soft scan with accumulator $m$, for
the original window $[a, b]$. This is a list part of the statement the Archive entry leaves
without a proof, so the proof here is the library's own.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `bounded_ab'_ab`,
maximizing list part, stated there without a proof)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaList_true_bounded_soft (a b m : α) (ts : List (GameTree α)) :
    LatticeBounded a b (latticeAlphaBetaSoftList true a b m ts).ret
      (latticeAlphaBetaList true (m ⊔ a) b ts).ret :=
  ⟨latticeAlphaBetaSoftList_true_bounded_lower a b m _ _ ts inf_le_right le_rfl,
   latticeAlphaBetaList_true_le_soft_of a b m _ _ ts le_rfl inf_le_right le_rfl le_sup_right⟩

/-- **The minimizer's fail-hard scan is bounded for the fail-soft scan.** Let $a$, $b$ and $m$
be values in a bounded distributive lattice and $ts$ a list of game trees. The fail-hard scan
starting at $m \sqcap b$ is `LatticeBounded` for the fail-soft scan with accumulator $m$, for
the original window $[a, b]$. This is a list part of the statement the Archive entry leaves
without a proof, so the proof here is the library's own.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `bounded_ab'_ab`,
minimizing list part, stated there without a proof)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaList_false_bounded_soft (a b m : α) (ts : List (GameTree α)) :
    LatticeBounded a b (latticeAlphaBetaSoftList false a b m ts).ret
      (latticeAlphaBetaList false a (m ⊓ b) ts).ret :=
  ⟨latticeAlphaBetaSoftList_false_le_of a b m _ _ ts le_rfl le_sup_right inf_le_right le_rfl,
   latticeAlphaBetaSoftList_false_bounded_upper a b m _ _ ts le_sup_right le_rfl⟩

end FailSoftCorrectness

/-! ## The clamping search -/

section Clamped

variable {α : Type u} [Lattice α]

mutual
/-- **Clamping lattice alpha-beta pruning, computable form.** Let values lie in a lattice with
decidable equality and let $p$ be the player to move. Where the other searches return a leaf's
value untouched, this one clamps it to the window $[a, b]$ at once, at a cost of one unit, and
on an inner node it scans the children. The maximizer writes the clamp $a \sqcup x \sqcap b$
and the minimizer $(a \sqcup x) \sqcap b$; the two agree when $a \le b$, which is the case the
correctness theorem is about, and each direction of the proof wants its own form.
`latticeAlphaBetaClamped` is this definition at the classical instance.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.11, and the Chapter Notes on Bird and
Hughes)][nipkow2025functional]. -/
def latticeAlphaBetaClampedComputable [DecidableEq α] :
    Bool → α → α → GameTree α → TimeM ℕ α
  | true, a, b, .leaf x => do
      TimeM.tick 1
      pure (a ⊔ x ⊓ b)
  | false, a, b, .leaf x => do
      TimeM.tick 1
      pure ((a ⊔ x) ⊓ b)
  | p, a, b, .node ts => latticeAlphaBetaClampedListComputable p a b ts

/-- **Clamping scan of the children, computable form.** Given the player $p$, a window
$[a, b]$, and a list of game trees over a lattice with decidable equality, the scan
searches the children in order for the other player and takes each child's result as the new
end of the window outright; when $a \le b$, a clamped result already accounts for the old end.
The maximizer stops as soon as a child reaches $b$ exactly and returns $b$; the minimizer stops
as soon as a child reaches $a$. An empty list returns the end the player was moving. The cutoff
test is an equality, which is why this form asks for `DecidableEq α` where the others ask for a
decidable order.
Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `ab_sups2` and
`ab_infs2`)][nipkow2024alphabeta]. -/
def latticeAlphaBetaClampedListComputable [DecidableEq α] :
    Bool → α → α → List (GameTree α) → TimeM ℕ α
  | true, a, _, [] => pure a
  | false, _, b, [] => pure b
  | true, a, b, t :: ts => do
      let a' ← latticeAlphaBetaClampedComputable false a b t
      if a' = b then pure b else latticeAlphaBetaClampedListComputable true a' b ts
  | false, a, b, t :: ts => do
      let b' ← latticeAlphaBetaClampedComputable true a b t
      if a = b' then pure a else latticeAlphaBetaClampedListComputable false a b' ts
end

/-- **Clamping lattice alpha-beta pruning.** Let values lie in a lattice and let $p$ be the
player to move, `true` for the maximizer. This is the clamping search of Exercise 27.11, which
the Chapter Notes associate with Bird and Hughes and the Archive entry writes out as `ab_sup2`
and `ab_inf2`: it clamps at the leaves instead of letting the window do that work implicitly,
so when $a \le b$ every result lies in the window and the search returns the clamped value itself
(`latticeAlphaBetaClamped_eq`). The equality tests are classical, so it applies at `Set β`
with no decidability for `β`; `latticeAlphaBetaClampedComputable` runs when equality is
decidable.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.11, and the Chapter Notes on Bird and
Hughes)][nipkow2025functional]. -/
noncomputable def latticeAlphaBetaClamped (p : Bool) (a b : α) (t : GameTree α) : TimeM ℕ α :=
  @latticeAlphaBetaClampedComputable α _ (Classical.decEq α) p a b t

/-- **Clamping scan of the children.** Given the player $p$, a window $[a, b]$, and a list of
game trees over a lattice, the scan searches the children in order for the other player,
taking each clamped result as the new end of the window, and stops as soon as a child reaches
the far end exactly. The tests are classical, as in `latticeAlphaBetaClamped`.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `ab_sups2` and
`ab_infs2`)][nipkow2024alphabeta]. -/
noncomputable def latticeAlphaBetaClampedList (p : Bool) (a b : α) (ts : List (GameTree α)) :
    TimeM ℕ α :=
  @latticeAlphaBetaClampedListComputable α _ (Classical.decEq α) p a b ts

/-- **The classical clamping search is the computable one.** Whenever equality in the lattice
is decidable, the two searches are equal, cost included. -/
theorem latticeAlphaBetaClamped_eq_computable [DecidableEq α] (p : Bool) (a b : α)
    (t : GameTree α) :
    latticeAlphaBetaClamped p a b t = latticeAlphaBetaClampedComputable p a b t := by
  unfold latticeAlphaBetaClamped; congr 1; exact Subsingleton.elim _ _

/-- **The classical clamping scan is the computable one.** Whenever equality in the lattice is
decidable, the two scans are equal, cost included. -/
theorem latticeAlphaBetaClampedList_eq_computable [DecidableEq α] (p : Bool) (a b : α)
    (ts : List (GameTree α)) :
    latticeAlphaBetaClampedList p a b ts = latticeAlphaBetaClampedListComputable p a b ts := by
  unfold latticeAlphaBetaClampedList; congr 1; exact Subsingleton.elim _ _

mutual
/-- **The clamping search evaluates at most as many leaves as the tree has.** For either player
$p$, all values $a$ and $b$ in a lattice, and every game tree $t$, the clamping search with
window $[a, b]$ evaluates at most `leaves t` leaves. It needs no assumption on the window,
even though its correctness theorem does. Derived here. -/
theorem latticeAlphaBetaClamped_time_le : ∀ (p : Bool) (a b : α) (t : GameTree α),
    (latticeAlphaBetaClamped p a b t).time ≤ leaves t
  | true, _, _, .leaf x => by
      simp [latticeAlphaBetaClamped, latticeAlphaBetaClampedComputable, leaves]
  | false, _, _, .leaf x => by
      simp [latticeAlphaBetaClamped, latticeAlphaBetaClampedComputable, leaves]
  | p, a, b, .node ts => by
      cases p
      · simp only [latticeAlphaBetaClamped, latticeAlphaBetaClampedComputable, leaves]
        exact latticeAlphaBetaClampedList_time_le false a b ts
      · simp only [latticeAlphaBetaClamped, latticeAlphaBetaClampedComputable, leaves]
        exact latticeAlphaBetaClampedList_time_le true a b ts

/-- **Cost of the clamping scan.** For either player $p$, all values $a$ and $b$ in a lattice,
and every list $ts$ of game trees, the clamping scan evaluates at most as many leaves as the
trees in $ts$ have in total. Derived here. -/
theorem latticeAlphaBetaClampedList_time_le : ∀ (p : Bool) (a b : α) (ts : List (GameTree α)),
    (latticeAlphaBetaClampedList p a b ts).time ≤ leavesList ts
  | true, _, _, [] => by
      simp [latticeAlphaBetaClampedList, latticeAlphaBetaClampedListComputable, leavesList]
  | false, _, _, [] => by
      simp [latticeAlphaBetaClampedList, latticeAlphaBetaClampedListComputable, leavesList]
  | true, a, b, t :: ts => by
      have h₁ := latticeAlphaBetaClamped_time_le false a b t
      have h₂ := latticeAlphaBetaClampedList_time_le true
        (latticeAlphaBetaClamped false a b t).ret b ts
      simp only [latticeAlphaBetaClampedList, latticeAlphaBetaClampedListComputable, leavesList,
        TimeM.time_bind]
      split_ifs
      · simp only [TimeM.time_pure]; exact h₁.trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add h₁ h₂
  | false, a, b, t :: ts => by
      have h₁ := latticeAlphaBetaClamped_time_le true a b t
      have h₂ := latticeAlphaBetaClampedList_time_le false a
        (latticeAlphaBetaClamped true a b t).ret ts
      simp only [latticeAlphaBetaClampedList, latticeAlphaBetaClampedListComputable, leavesList,
        TimeM.time_bind]
      split_ifs
      · simp only [TimeM.time_pure]; exact h₁.trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add h₁ h₂
end

end Clamped

section ClampedCorrectness

variable {α : Type u} [DistribLattice α]

/-- When the window isn't empty, clamping `x` into it doesn't depend on where the parentheses
go. This is what lets the two players' leaf cases differ. -/
private theorem clamp_assoc {a b x : α} (h : a ≤ b) : a ⊔ x ⊓ b = (a ⊔ x) ⊓ b := by
  rw [sup_inf_left, sup_eq_right.mpr h]

/-- One step of the maximizing clamping scan. -/
private theorem clamp_sup_step {a b v w : α} (h : a ≤ b) :
    ((a ⊔ v) ⊓ b) ⊔ w ⊓ b = a ⊔ (v ⊔ w) ⊓ b := by
  simp [inf_sup_right, sup_assoc, inf_eq_left.mpr h]

/-- One step of the minimizing clamping scan. The two clamps share their lower end, which is
what lets the join with `a` factor out. -/
private theorem clamp_inf_step {a b v w : α} (h : a ≤ b) :
    (a ⊔ w) ⊓ (a ⊔ v ⊓ b) = (a ⊔ v ⊓ w) ⊓ b := by
  rw [← clamp_assoc h, ← sup_inf_left]
  congr 1
  ac_rfl

variable [BoundedOrder α]

mutual
private theorem latticeAlphaBetaClamped_true_eq : ∀ (a b : α) (t : GameTree α), a ≤ b →
    (latticeAlphaBetaClamped true a b t).ret = a ⊔ latticeValue true t ⊓ b
  | a, b, .leaf x, _ => by
      simp [latticeAlphaBetaClamped, latticeAlphaBetaClampedComputable, latticeValue]
  | a, b, .node ts, h => by
      simp only [latticeAlphaBetaClamped, latticeAlphaBetaClampedComputable, latticeValue]
      exact latticeAlphaBetaClampedList_true_eq a b ts h

private theorem latticeAlphaBetaClampedList_true_eq :
    ∀ (a b : α) (ts : List (GameTree α)), a ≤ b →
      (latticeAlphaBetaClampedList true a b ts).ret = a ⊔ latticeValueList true ts ⊓ b
  | a, b, [], _ => by
      simp [latticeAlphaBetaClampedList, latticeAlphaBetaClampedListComputable, latticeValueList]
  | a, b, t :: ts, h => by
      have ht := latticeAlphaBetaClamped_false_eq a b t h
      have ih := latticeAlphaBetaClampedList_true_eq
        (latticeAlphaBetaClamped false a b t).ret b ts (by rw [ht]; exact inf_le_right)
      simp only [latticeAlphaBetaClampedList, latticeAlphaBetaClampedListComputable,
        latticeValueList, TimeM.ret_bind]
      split_ifs with hc
      · have hc' : (a ⊔ latticeValue false t) ⊓ b = b := ht.symm.trans hc
        have hclamp : a ⊔ latticeValue false t ⊓ b = b := by
          rw [clamp_assoc h]; exact hc'
        refine le_antisymm ?_ (sup_le h inf_le_right)
        conv_lhs => rw [← hclamp]
        exact sup_le_sup le_rfl (inf_le_inf le_sup_left le_rfl)
      · calc _ = (latticeAlphaBetaClamped false a b t).ret ⊔ latticeValueList true ts ⊓ b := ih
          _ = a ⊔ (latticeValue false t ⊔ latticeValueList true ts) ⊓ b := by
              rw [ht]; exact clamp_sup_step h

private theorem latticeAlphaBetaClamped_false_eq : ∀ (a b : α) (t : GameTree α), a ≤ b →
    (latticeAlphaBetaClamped false a b t).ret = (a ⊔ latticeValue false t) ⊓ b
  | a, b, .leaf x, _ => by
      simp [latticeAlphaBetaClamped, latticeAlphaBetaClampedComputable, latticeValue]
  | a, b, .node ts, h => by
      simp only [latticeAlphaBetaClamped, latticeAlphaBetaClampedComputable, latticeValue]
      exact latticeAlphaBetaClampedList_false_eq a b ts h

private theorem latticeAlphaBetaClampedList_false_eq :
    ∀ (a b : α) (ts : List (GameTree α)), a ≤ b →
      (latticeAlphaBetaClampedList false a b ts).ret = (a ⊔ latticeValueList false ts) ⊓ b
  | a, b, [], _ => by
      simp [latticeAlphaBetaClampedList, latticeAlphaBetaClampedListComputable, latticeValueList]
  | a, b, t :: ts, h => by
      have ht := latticeAlphaBetaClamped_true_eq a b t h
      have ih := latticeAlphaBetaClampedList_false_eq a
        (latticeAlphaBetaClamped true a b t).ret ts (by rw [ht]; exact le_sup_left)
      simp only [latticeAlphaBetaClampedList, latticeAlphaBetaClampedListComputable,
        latticeValueList, TimeM.ret_bind]
      split_ifs with hc
      · have hc' : a = a ⊔ latticeValue true t ⊓ b := hc.trans ht
        simp only [TimeM.ret_pure]
        rw [← clamp_assoc h]
        symm
        rw [sup_eq_left]
        have hle : latticeValue true t ⊓ b ≤ a := by rw [hc']; exact le_sup_right
        exact (inf_le_inf inf_le_left le_rfl).trans hle
      · calc _ = (a ⊔ latticeValueList false ts) ⊓ (latticeAlphaBetaClamped true a b t).ret := ih
          _ = (a ⊔ latticeValue true t ⊓ latticeValueList false ts) ⊓ b := by
              rw [ht]; exact clamp_inf_step h
end

/-- **The clamping search returns the clamped value.** Let $a \le b$ in a bounded distributive
lattice, let $p$ be the player to move, and let $t$ be a game tree. Then
`(latticeAlphaBetaClamped p a b t).ret = a ⊔ latticeValue p t ⊓ b`: the search doesn't merely
agree with evaluation after clamping, it returns the clamped element outright, for both
players in the same parenthesization. The price is the hypothesis $a \le b$, which the
fail-hard and fail-soft theorems don't need.

Source: [T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach* (Chapter 27, §27.4.5, Exercise 27.11)][nipkow2025functional]. -/
theorem latticeAlphaBetaClamped_eq (p : Bool) {a b : α} (t : GameTree α) (h : a ≤ b) :
    (latticeAlphaBetaClamped p a b t).ret = a ⊔ latticeValue p t ⊓ b := by
  cases p
  · rw [latticeAlphaBetaClamped_false_eq a b t h, ← clamp_assoc h]
  · exact latticeAlphaBetaClamped_true_eq a b t h

/-- **The clamping scan returns the clamped value.** Let $a \le b$ in a bounded distributive
lattice, let $p$ be the player to move, and let $ts$ be a list of game trees. The scan returns
$a \sqcup$ `latticeValueList p ts` $\sqcap b$.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, `eq_mod_ab2_val`, list
parts)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaClampedList_eq (p : Bool) {a b : α} (ts : List (GameTree α))
    (h : a ≤ b) :
    (latticeAlphaBetaClampedList p a b ts).ret = a ⊔ latticeValueList p ts ⊓ b := by
  cases p
  · rw [latticeAlphaBetaClampedList_false_eq a b ts h, ← clamp_assoc h]
  · exact latticeAlphaBetaClampedList_true_eq a b ts h

/-- **A clamping result lies in its window.** When $a \le b$, the clamping search returns an
element between $a$ and $b$ for every player and every tree. Neither of the other searches
promises that: a fail-hard result can join its way past $b$, and a fail-soft result reports
what it saw. -/
theorem latticeAlphaBetaClamped_mem_window (p : Bool) {a b : α} (t : GameTree α) (h : a ≤ b) :
    a ≤ (latticeAlphaBetaClamped p a b t).ret ∧ (latticeAlphaBetaClamped p a b t).ret ≤ b := by
  rw [latticeAlphaBetaClamped_eq p t h]
  exact ⟨le_sup_left, sup_le h inf_le_right⟩

/-- **The clamping search is bounded for the value.** When $a \le b$, the clamping result is
`LatticeBounded` for the lattice value and the window $[a, b]$, as the other two searches are
without that hypothesis. It follows at once from `latticeAlphaBetaClamped_eq`, and it's here so
that a caller comparing the three searches doesn't have to redo that step. -/
theorem latticeAlphaBetaClamped_bounded (p : Bool) {a b : α} (t : GameTree α) (h : a ≤ b) :
    LatticeBounded a b (latticeValue p t) (latticeAlphaBetaClamped p a b t).ret := by
  rw [latticeAlphaBetaClamped_eq p t h]
  exact ⟨(inf_comm b _).le.trans le_sup_right, sup_le_sup le_rfl inf_le_left⟩

/-- **The clamping search at the full window returns the lattice value.** For either player
$p$ and every game tree $t$ over a bounded distributive lattice,
`(latticeAlphaBetaClamped p ⊥ ⊤ t).ret = latticeValue p t`.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`,
`ab_sup2_bot_top`)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaClamped_bot_top (p : Bool) (t : GameTree α) :
    (latticeAlphaBetaClamped p ⊥ ⊤ t).ret = latticeValue p t := by
  have h := latticeAlphaBetaClamped_eq p t (bot_le (a := (⊤ : α)))
  simpa using h

end ClampedCorrectness

/-! ## Over a linear order, this is the search already in the library -/

section Linear

variable {α : Type u} [LinearOrder α]

/-- **The bounded relation is Fishburn's relation when the order is linear.** For $a < b$ in a
linear order, `LatticeBounded a b v r` holds exactly when `Fishburn a b v r` does. The lattice
relation is therefore a generalization of the linear one rather than a rival to it: the three
cases are what the two inequalities say once every two elements are comparable. The hypothesis
$a < b$ is Fishburn's, not the lattice relation's.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`, the remark after
`eq_mod_if_bounded`)][nipkow2024alphabeta]. -/
theorem latticeBounded_iff_fishburn {a b v r : α} (h : a < b) :
    LatticeBounded a b v r ↔ Fishburn a b v r := by
  rw [fishburn_iff h]
  simp only [LatticeBounded, inf_comm b v, sup_comm a v]

mutual
/-- **Fail-hard lattice search over a linear order is `alphaBeta`.** For either player, every
window, and every tree over a linear order, the two searches are equal as `TimeM` values, so
they return the same value after evaluating the same leaves. A caller with a linear order
should use the linear names; this theorem is what says the lattice file didn't quietly define
a different algorithm. Derived here. -/
theorem latticeAlphaBeta_eq_alphaBeta : ∀ (p : Bool) (a b : α) (t : GameTree α),
    latticeAlphaBeta p a b t = alphaBeta p a b t
  | _, _, _, .leaf x => by
      simp [latticeAlphaBeta_eq_computable, latticeAlphaBetaComputable, alphaBeta]
  | p, a, b, .node ts => by
      simp only [latticeAlphaBeta_eq_computable, latticeAlphaBetaComputable, alphaBeta]
      rw [← latticeAlphaBetaList_eq_computable]
      exact latticeAlphaBetaList_eq_alphaBetaList p a b ts

/-- **The fail-hard lattice scan over a linear order is `alphaBetaList`.** The two scans are
equal as `TimeM` values for every player, window, and list of trees. Derived here. -/
theorem latticeAlphaBetaList_eq_alphaBetaList :
    ∀ (p : Bool) (a b : α) (ts : List (GameTree α)),
      latticeAlphaBetaList p a b ts = alphaBetaList p a b ts
  | true, _, _, [] => by
      simp [latticeAlphaBetaList_eq_computable, latticeAlphaBetaListComputable, alphaBetaList]
  | false, _, _, [] => by
      simp [latticeAlphaBetaList_eq_computable, latticeAlphaBetaListComputable, alphaBetaList]
  | true, a, b, t :: ts => by
      have ht := latticeAlphaBeta_eq_alphaBeta false a b t
      rw [latticeAlphaBeta_eq_computable] at ht
      simp only [latticeAlphaBetaList_eq_computable, latticeAlphaBetaListComputable, alphaBetaList,
        ht]
      congr 1
      funext v
      by_cases hc : b ≤ a ⊔ v
      · rw [ite_eq_left hc, ite_eq_left (show b ≤ max a v from hc)]
      · rw [ite_eq_right hc, ite_eq_right (show ¬ b ≤ max a v from hc),
          ← latticeAlphaBetaList_eq_computable]
        exact latticeAlphaBetaList_eq_alphaBetaList true (a ⊔ v) b ts
  | false, a, b, t :: ts => by
      have ht := latticeAlphaBeta_eq_alphaBeta true a b t
      rw [latticeAlphaBeta_eq_computable] at ht
      simp only [latticeAlphaBetaList_eq_computable, latticeAlphaBetaListComputable, alphaBetaList,
        ht]
      congr 1
      funext v
      by_cases hc : b ⊓ v ≤ a
      · rw [ite_eq_left hc, ite_eq_left (show min b v ≤ a from hc)]
      · rw [ite_eq_right hc, ite_eq_right (show ¬ min b v ≤ a from hc),
          ← latticeAlphaBetaList_eq_computable]
        exact latticeAlphaBetaList_eq_alphaBetaList false a (b ⊓ v) ts
end

variable [BoundedOrder α]

mutual
/-- **The lattice value over a linear order is the minimax value.** For either player and every
tree over a bounded linear order, `latticeValue p t = minimax p t`, since a join there is a
maximum and a meet is a minimum. Derived here. -/
theorem latticeValue_eq_minimax : ∀ (p : Bool) (t : GameTree α),
    latticeValue p t = minimax p t
  | _, .leaf _ => rfl
  | p, .node ts => latticeValueList_eq_minimaxList p ts

/-- **The lattice value of a list over a linear order is `minimaxList`.** The two agree for
either player and every list of trees. Derived here. -/
theorem latticeValueList_eq_minimaxList : ∀ (p : Bool) (ts : List (GameTree α)),
    latticeValueList p ts = minimaxList p ts
  | true, [] => rfl
  | false, [] => rfl
  | true, t :: ts => by
      simp only [latticeValueList, minimaxList, latticeValue_eq_minimax,
        latticeValueList_eq_minimaxList]
  | false, t :: ts => by
      simp only [latticeValueList, minimaxList, latticeValue_eq_minimax,
        latticeValueList_eq_minimaxList]
end

mutual
/-- **Fail-soft lattice search over a linear order is `alphaBetaSoft`.** The two searches are
equal as `TimeM` values for every player, window, and tree over a bounded linear order.
Derived here. -/
theorem latticeAlphaBetaSoft_eq_alphaBetaSoft : ∀ (p : Bool) (a b : α) (t : GameTree α),
    latticeAlphaBetaSoft p a b t = alphaBetaSoft p a b t
  | _, _, _, .leaf x => by
      simp [latticeAlphaBetaSoft_eq_computable, latticeAlphaBetaSoftComputable, alphaBetaSoft]
  | true, a, b, .node ts => by
      simp only [latticeAlphaBetaSoft_eq_computable, latticeAlphaBetaSoftComputable, alphaBetaSoft]
      rw [← latticeAlphaBetaSoftList_eq_computable]
      exact latticeAlphaBetaSoftList_eq_alphaBetaSoftList true a b ⊥ ts
  | false, a, b, .node ts => by
      simp only [latticeAlphaBetaSoft_eq_computable, latticeAlphaBetaSoftComputable, alphaBetaSoft]
      rw [← latticeAlphaBetaSoftList_eq_computable]
      exact latticeAlphaBetaSoftList_eq_alphaBetaSoftList false a b ⊤ ts

/-- **The fail-soft lattice scan over a linear order is `alphaBetaSoftList`.** The two scans
are equal as `TimeM` values for every player, window, accumulator, and list. Derived here. -/
theorem latticeAlphaBetaSoftList_eq_alphaBetaSoftList :
    ∀ (p : Bool) (a b m : α) (ts : List (GameTree α)),
      latticeAlphaBetaSoftList p a b m ts = alphaBetaSoftList p a b m ts
  | _, _, _, _, [] => by
      simp [latticeAlphaBetaSoftList_eq_computable, latticeAlphaBetaSoftListComputable,
        alphaBetaSoftList]
  | true, a, b, m, t :: ts => by
      have ht := latticeAlphaBetaSoft_eq_alphaBetaSoft false (m ⊔ a) b t
      rw [latticeAlphaBetaSoft_eq_computable] at ht
      simp only [latticeAlphaBetaSoftList_eq_computable, latticeAlphaBetaSoftListComputable,
        alphaBetaSoftList, ht]
      congr 1
      funext v
      by_cases hc : b ≤ m ⊔ v
      · rw [ite_eq_left hc, ite_eq_left (show b ≤ max m v from hc)]
      · rw [ite_eq_right hc, ite_eq_right (show ¬ b ≤ max m v from hc),
          ← latticeAlphaBetaSoftList_eq_computable]
        exact latticeAlphaBetaSoftList_eq_alphaBetaSoftList true a b (m ⊔ v) ts
  | false, a, b, m, t :: ts => by
      have ht := latticeAlphaBetaSoft_eq_alphaBetaSoft true a (m ⊓ b) t
      rw [latticeAlphaBetaSoft_eq_computable] at ht
      simp only [latticeAlphaBetaSoftList_eq_computable, latticeAlphaBetaSoftListComputable,
        alphaBetaSoftList, ht]
      congr 1
      funext v
      by_cases hc : m ⊓ v ≤ a
      · rw [ite_eq_left hc, ite_eq_left (show min m v ≤ a from hc)]
      · rw [ite_eq_right hc, ite_eq_right (show ¬ min m v ≤ a from hc),
          ← latticeAlphaBetaSoftList_eq_computable]
        exact latticeAlphaBetaSoftList_eq_alphaBetaSoftList false a b (m ⊓ v) ts
end

end Linear

/-! ## Sets

The set statements are worth spelling out even though they're immediate special cases, because
they're the reason the public searches are classical. `Set β` under union and intersection is
the example the book reasons with, and it has no decidable order or equality for an arbitrary
`β`. The Archive entry also proves a set version of the clamping result separately
(`ab_sup2_bounded_set`), where automation closes the cases; in Lean the lattice theorem
already does the work, and what the classical search adds is a statement that asks nothing of `β`.
-/

section Sets

variable {β : Type u}

/-- **Fail-hard search over sets is correct.** For either player, any two sets $a$ and $b$ of
elements of an arbitrary type, and every tree of sets, the fail-hard result is
`LatticeBounded` for the value and the window $[a, b]$. Read with union and intersection, it
says the result contains everything of the value that lies in $b$ and nothing beyond $a$
together with the value. -/
theorem latticeAlphaBeta_bounded_set (p : Bool) (a b : Set β) (t : GameTree (Set β)) :
    LatticeBounded a b (latticeValue p t) (latticeAlphaBeta p a b t).ret :=
  latticeAlphaBeta_bounded p a b t

/-- **Fail-soft search over sets is correct, and sharper.** The fail-soft result for a tree of
sets of an arbitrary type is `LatticeBounded` for the value, and the fail-hard result is
`LatticeBounded` for the fail-soft one, for every player and every window. -/
theorem latticeAlphaBetaSoft_bounded_set (p : Bool) (a b : Set β) (t : GameTree (Set β)) :
    LatticeBounded a b (latticeValue p t) (latticeAlphaBetaSoft p a b t).ret ∧
      LatticeBounded a b (latticeAlphaBetaSoft p a b t).ret (latticeAlphaBeta p a b t).ret :=
  ⟨latticeAlphaBetaSoft_bounded p a b t, latticeAlphaBeta_bounded_soft p a b t⟩

/-- **The clamping search over sets returns the clamped value.** When $a \le b$ as sets of an
arbitrary type, the clamping search returns $a \sqcup$ `latticeValue p t` $\sqcap b$, with no
decidable equality for the underlying type and none for its sets.

Source: [T. Nipkow, *Alpha-Beta Pruning* (`Alpha_Beta_Lattice.thy`,
`ab_sup2_bounded_set`)][nipkow2024alphabeta]. -/
theorem latticeAlphaBetaClamped_set (p : Bool) {a b : Set β} (t : GameTree (Set β))
    (h : a ≤ b) : (latticeAlphaBetaClamped p a b t).ret = a ⊔ latticeValue p t ⊓ b :=
  latticeAlphaBetaClamped_eq p t h

end Sets

end Cslib.Algorithms.Lean.AlphaBeta
