/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoasExcludedMinimum
public import Mathlib.Data.Nat.Log

/-!
# Recursion depth of recursive van Emde Boas trees

`ChargedRuns cost op t x a calls w` is `Runs op t x a calls` together with the total local work
`w` charged to the invocations of the whole run, the top-level invocation and every nested child
invocation, each invocation `(op, t, x)` at depth `d` being charged `cost d op t x`; with one unit
per invocation (`CountedRuns`), `w` is the number of invocations. A run at depth `d + 1` invokes
at most one run at depth `d`, whose universe has size $\sqrt{u_{d+1}} = u_d$, so a run at depth
`d` makes at most `d + 1` invocations, and $d = \log_2 \log_2 u_d$.

## Main definitions

* `ChargedRuns`: the runs of `Runs`, each with the total local work charged to its invocations.
* `CountedRuns`: the charged runs with one unit per invocation, that is, with the number of
  invocations.

## Main statements

* `runs_iff_exists_chargedRuns`: charging does not change which runs exist.
* `vanEmdeBoasRecursionDepth`: the cached minimum is correct on valid trees, and every legal
  strict successor, insertion or deletion query on a valid tree has a run; every such run is
  correct, records at most one immediate child invocation, makes at most
  $\log_2 \log_2 u + 1$ invocations in all, and charges at most $c\,(\log_2 \log_2 u + 1)$
  units when each invocation is charged at most $c$.

## References

* [E. D. Demaine, *Lecture 4: Divide and Conquer: van Emde Boas Trees*, 6.046J (pp. 4–5,
  SUCCESSOR, INSERT and DELETE)][demaine2015lecture4veb]
* [E. D. Demaine, *Lecture 11: Integer 1*, 6.851 scribe notes (Section 11.4 and Theorem 33,
  pp. 103–104)][demaine2012advancedds]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.VanEmdeBoas.ExcludedMinimum

open Cslib.Algorithms.Lean.RecursiveVanEmdeBoas (universeSize universeSize_eq_pow)

/-- **Charged runs of recursive van Emde Boas trees.** `ChargedRuns cost op t x a calls w` has one
rule for each rule of `Runs`, with the same premises and the same answer `a` and immediate child
invocations `calls`. Each invocation `(op, t, x)` of the run, the top-level one and every nested
child invocation, is charged `cost d op t x` units of local work, and `w` is the total charge: a
rule that records no child invocation charges `cost d op t x`, and a rule whose child run charges
`w'` charges `w' + cost d op t x`. Creating an empty cluster's singleton and clearing a singleton
cluster are local, as in `Runs`, and are part of the invocation's local work. -/
inductive ChargedRuns (cost : (d : Nat) → Operation → RecursiveVanEmdeBoas d → Key d → Nat) :
    {d : Nat} → Operation → RecursiveVanEmdeBoas d → Key d → Answer d → List Destination → Nat →
    Prop where
  | empty {d : Nat} (op : Operation) (x : Key d) :
      ChargedRuns cost op .empty x (emptyAnswer op x) [] (cost _ op .empty x)
  | leaf (op : Operation) (least greatest x : Fin 2) :
      ChargedRuns cost op (.leaf least greatest) x (leafAnswer op least greatest x) []
        (cost _ op (.leaf least greatest) x)
  | memberMin {d : Nat} (least greatest : Key (d + 1))
      (summary : RecursiveVanEmdeBoas d) (clusters : Key d → RecursiveVanEmdeBoas d) :
      ChargedRuns cost .member (.node least greatest summary clusters) least (.member true) []
        (cost _ .member (.node least greatest summary clusters) least)
  | memberCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d} {b : Bool}
      {calls : List Destination} {n : Nat}
      (different : x ≠ least)
      (child : ChargedRuns cost .member (clusters x.divNat) x.modNat (.member b) calls n) :
      ChargedRuns cost .member (.node least greatest summary clusters) x (.member b)
        [.cluster x.divNat.val] (n + cost _ .member (.node least greatest summary clusters) x)
  | insertEmptyCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary summary' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination} {n : Nat}
      (empty : clusters (max x least).divNat = .empty)
      (child : ChargedRuns cost .insert summary (max x least).divNat (.updated summary') calls n) :
      ChargedRuns cost .insert (.node least greatest summary clusters) x
        (.updated (.node (min x least) (max x greatest) summary'
          (Function.update clusters (max x least).divNat
            (RecursiveVanEmdeBoas.singletonTree (max x least).modNat))))
        [.summary] (n + cost _ .insert (.node least greatest summary clusters) x)
  | insertCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary cluster' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination} {n : Nat}
      (nonempty : clusters (max x least).divNat ≠ .empty)
      (child : ChargedRuns cost .insert (clusters (max x least).divNat) (max x least).modNat
        (.updated cluster') calls n) :
      ChargedRuns cost .insert (.node least greatest summary clusters) x
        (.updated (.node (min x least) (max x greatest) summary
          (Function.update clusters (max x least).divNat cluster')))
        [.cluster (max x least).divNat.val]
        (n + cost _ .insert (.node least greatest summary clusters) x)
  | deleteSingleton {d : Nat} (t : RecursiveVanEmdeBoas d) (x : Key d)
      (extrema : t.min? = some x ∧ t.max? = some x) :
      ChargedRuns cost .delete t x (.updated .empty) [] (cost _ .delete t x)
  | deleteSingletonCluster {d : Nat} {least greatest x y : Key (d + 1)}
      {summary summary' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination} {n : Nat}
      (multiple : least ≠ greatest) (promoted : deletionKey least summary clusters x = some y)
      (singletonCluster : (clusters y.divNat).min? = some y.modNat ∧
        (clusters y.divNat).max? = some y.modNat)
      (child : ChargedRuns cost .delete summary y.divNat (.updated summary') calls n) :
      ChargedRuns cost .delete (.node least greatest summary clusters) x
        (.updated (finishDelete least greatest x y summary'
          (Function.update clusters y.divNat .empty))) [.summary]
        (n + cost _ .delete (.node least greatest summary clusters) x)
  | deleteCluster {d : Nat} {least greatest x y : Key (d + 1)}
      {summary cluster' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination} {n : Nat}
      (multiple : least ≠ greatest) (promoted : deletionKey least summary clusters x = some y)
      (notSingleton : ¬ ((clusters y.divNat).min? = some y.modNat ∧
        (clusters y.divNat).max? = some y.modNat))
      (child : ChargedRuns cost .delete (clusters y.divNat) y.modNat (.updated cluster') calls n) :
      ChargedRuns cost .delete (.node least greatest summary clusters) x
        (.updated (finishDelete least greatest x y summary
          (Function.update clusters y.divNat cluster'))) [.cluster y.divNat.val]
        (n + cost _ .delete (.node least greatest summary clusters) x)
  | successorMin {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      (below : x < least) :
      ChargedRuns cost .successor (.node least greatest summary clusters) x
        (.successor (some least)) []
        (cost _ .successor (.node least greatest summary clusters) x)
  | successorCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {out : Option (Key d)} {calls : List Destination} {n : Nat}
      (above : least ≤ x) (larger : hasLarger (clusters x.divNat) x.modNat = true)
      (child : ChargedRuns cost .successor (clusters x.divNat) x.modNat (.successor out) calls n) :
      ChargedRuns cost .successor (.node least greatest summary clusters) x
        (.successor (out.map fun l => finProdFinEquiv (x.divNat, l))) [.cluster x.divNat.val]
        (n + cost _ .successor (.node least greatest summary clusters) x)
  | successorSummary {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {out : Option (Key d)} {calls : List Destination} {n : Nat}
      (above : least ≤ x) (noLarger : hasLarger (clusters x.divNat) x.modNat = false)
      (child : ChargedRuns cost .successor summary x.divNat (.successor out) calls n) :
      ChargedRuns cost .successor (.node least greatest summary clusters) x
        (.successor (out.bind fun h => (clusters h).min?.map fun l => finProdFinEquiv (h, l)))
        [.summary] (n + cost _ .successor (.node least greatest summary clusters) x)

/-- **Counted runs of recursive van Emde Boas trees.** `CountedRuns op t x a calls n` is the
charged run with every invocation charged one unit: `n` is the total number of invocations of the
run, the top-level one and every nested child invocation. -/
abbrev CountedRuns {d : Nat} (op : Operation) (t : RecursiveVanEmdeBoas d) (x : Key d)
    (a : Answer d) (calls : List Destination) (n : Nat) : Prop :=
  ChargedRuns (fun _ _ _ _ => 1) op t x a calls n

/-- **Charged runs are the runs of `Runs`.** For every charge `cost`, `Runs op t x a calls` holds
exactly when `ChargedRuns cost op t x a calls w` holds for some total charge `w`: charging changes
neither which queries run nor their answers and immediate child invocations. -/
theorem runs_iff_exists_chargedRuns
    (cost : (d : Nat) → Operation → RecursiveVanEmdeBoas d → Key d → Nat) {d : Nat}
    {op : Operation} {t : RecursiveVanEmdeBoas d} {x : Key d} {a : Answer d}
    {calls : List Destination} : Runs op t x a calls ↔ ∃ w, ChargedRuns cost op t x a calls w := by
  constructor
  · intro h
    induction h with
    | empty op x => exact ⟨_, .empty op x⟩
    | leaf op least greatest x => exact ⟨_, .leaf op least greatest x⟩
    | memberMin least greatest summary clusters =>
      exact ⟨_, .memberMin least greatest summary clusters⟩
    | memberCluster different _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .memberCluster different hw⟩
    | insertEmptyCluster empty _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .insertEmptyCluster empty hw⟩
    | insertCluster nonempty _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .insertCluster nonempty hw⟩
    | deleteSingleton t x extrema => exact ⟨_, .deleteSingleton t x extrema⟩
    | deleteSingletonCluster multiple promoted singletonCluster _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .deleteSingletonCluster multiple promoted singletonCluster hw⟩
    | deleteCluster multiple promoted notSingleton _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .deleteCluster multiple promoted notSingleton hw⟩
    | successorMin below => exact ⟨_, .successorMin below⟩
    | successorCluster above larger _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .successorCluster above larger hw⟩
    | successorSummary above noLarger _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .successorSummary above noLarger hw⟩
  · rintro ⟨w, h⟩
    induction h with
    | empty op x => exact .empty op x
    | leaf op least greatest x => exact .leaf op least greatest x
    | memberMin least greatest summary clusters => exact .memberMin least greatest summary clusters
    | memberCluster different _ ih => exact .memberCluster different ih
    | insertEmptyCluster empty _ ih => exact .insertEmptyCluster empty ih
    | insertCluster nonempty _ ih => exact .insertCluster nonempty ih
    | deleteSingleton t x extrema => exact .deleteSingleton t x extrema
    | deleteSingletonCluster multiple promoted singletonCluster _ ih =>
      exact .deleteSingletonCluster multiple promoted singletonCluster ih
    | deleteCluster multiple promoted notSingleton _ ih =>
      exact .deleteCluster multiple promoted notSingleton ih
    | successorMin below => exact .successorMin below
    | successorCluster above larger _ ih => exact .successorCluster above larger ih
    | successorSummary above noLarger _ ih => exact .successorSummary above noLarger ih

private theorem chargedRuns_le
    {cost : (d : Nat) → Operation → RecursiveVanEmdeBoas d → Key d → Nat} {c : Nat}
    (hc : ∀ (d : Nat) (op : Operation) (t : RecursiveVanEmdeBoas d) (x : Key d), cost d op t x ≤ c)
    {d : Nat} {op : Operation} {t : RecursiveVanEmdeBoas d} {x : Key d} {a : Answer d}
    {calls : List Destination} {w : Nat} (h : ChargedRuns cost op t x a calls w) :
    w ≤ c * (d + 1) := by
  induction h with
  | @empty d op x => have := hc d op .empty x; rw [Nat.mul_succ]; omega
  | leaf op least greatest x => have := hc 0 op (.leaf least greatest) x; rw [Nat.mul_succ]; omega
  | @memberMin d least greatest summary clusters =>
    have := hc (d + 1) .member (.node least greatest summary clusters) least
    rw [Nat.mul_succ]; omega
  | @deleteSingleton d t x extrema => have := hc d .delete t x; rw [Nat.mul_succ]; omega
  | @successorMin d least greatest x summary clusters below =>
    have := hc (d + 1) .successor (.node least greatest summary clusters) x
    rw [Nat.mul_succ]; omega
  | @memberCluster d least greatest x summary clusters _ _ _ _ _ ih =>
    have := hc (d + 1) .member (.node least greatest summary clusters) x
    rw [Nat.mul_succ]; omega
  | @insertEmptyCluster d least greatest x summary _ clusters _ _ _ _ ih =>
    have := hc (d + 1) .insert (.node least greatest summary clusters) x
    rw [Nat.mul_succ]; omega
  | @insertCluster d least greatest x summary _ clusters _ _ _ _ ih =>
    have := hc (d + 1) .insert (.node least greatest summary clusters) x
    rw [Nat.mul_succ]; omega
  | @deleteSingletonCluster d least greatest x y summary _ clusters _ _ _ _ _ _ ih =>
    have := hc (d + 1) .delete (.node least greatest summary clusters) x
    rw [Nat.mul_succ]; omega
  | @deleteCluster d least greatest x y summary _ clusters _ _ _ _ _ _ ih =>
    have := hc (d + 1) .delete (.node least greatest summary clusters) x
    rw [Nat.mul_succ]; omega
  | @successorCluster d least greatest x summary clusters _ _ _ _ _ _ ih =>
    have := hc (d + 1) .successor (.node least greatest summary clusters) x
    rw [Nat.mul_succ]; omega
  | @successorSummary d least greatest x summary clusters _ _ _ _ _ _ ih =>
    have := hc (d + 1) .successor (.node least greatest summary clusters) x
    rw [Nat.mul_succ]; omega

private theorem one_le_of_countedRuns {d : Nat} {op : Operation} {t : RecursiveVanEmdeBoas d}
    {x : Key d} {a : Answer d} {calls : List Destination} {n : Nat}
    (h : CountedRuns op t x a calls n) : 1 ≤ n := by
  cases h <;> omega

private theorem log_log_universeSize (d : Nat) : Nat.log 2 (Nat.log 2 (universeSize d)) = d := by
  rw [universeSize_eq_pow, Nat.log_pow Nat.one_lt_two, Nat.log_pow Nat.one_lt_two]

private theorem min?_correct {d : Nat} {t : RecursiveVanEmdeBoas d} (hv : t.Valid) :
    (∀ m, t.min? = some m ↔ m ∈ t.contents ∧ ∀ y ∈ t.contents, m ≤ y) ∧
      (t.min? = none ↔ t.contents = ∅) := by
  refine ⟨fun m => min?_eq_some_iff_contents hv, ?_⟩
  rw [contents_eq_empty_iff]
  cases t <;> simp [RecursiveVanEmdeBoas.min?]

/-- **Van Emde Boas operations use $O(\log \log u)$ recursive calls**, over the recursive van
Emde Boas trees `RecursiveVanEmdeBoas` with excluded minimum and their runs `Runs`. Fix a depth
`d`, with universe size $u = u_d = 2^{2^d}$ (`universeSize d`), so that $\log_2 \log_2 u = d$.

On a valid tree `t` representing a set `S`, the empty tree included, the cached minimum `t.min?`
is `some m` exactly when `m` is the least element of `S`, and it is `none` exactly when `S` is
empty; `min?` reads a cached field and does not recurse.

For strict successor at every key `x`, for insertion when $x \notin S$ and for deletion when
$x \in S$, the query has a counted run, and every counted run `CountedRuns op t x a calls n` of
such a query satisfies:
* its answer is correct: strict successor returns the least element of `S` strictly greater than
  `x`, or `none` if there is none; insertion and deletion return valid trees representing
  $S \cup \{x\}$ and $S \setminus \{x\}$;
* it records at most one immediate child invocation, into a cluster or the summary, counting
  trivial invocations;
* its total number `n` of invocations, the top-level one included, satisfies
  $1 \le n \le \log_2 \log_2 u + 1 = d + 1$.

Charge each invocation `(op', t', x')` at depth `d'` of a run `cost d' op' t' x'` units of local
work (`ChargedRuns`). If every invocation is charged at most `c` units, then such a query has a
charged run, and every charged run charges at most $c\,(\log_2 \log_2 u + 1)$ units in total:
measuring running time as the total local work charged, the operations take $O(\log \log u)$
time when each invocation does $O(1)$ local work.

In `ChargedRuns`, a run at depth $d + 1$ is charged for its own invocation plus the charge of at
most one child run at depth $d$, whose universe size $u_d$ is $\sqrt{u_{d+1}}$. Creating a
singleton in an empty cluster and clearing a singleton cluster are local updates, not invocations.

Sources:
- [E. D. Demaine, *Lecture 4: Divide and Conquer: van Emde Boas Trees*, 6.046J (pp. 4–5, the
  sections on storing the minimum and maximum and on keeping the minimum out of the clusters,
  with SUCCESSOR, INSERT and DELETE: the cached extrema, the excluded minimum, the recurrence
  $T(u) = T(\sqrt u) + O(1)$ and the bound $O(\log \log u)$ for successor, insertion and
  deletion)][demaine2015lecture4veb]
- [E. D. Demaine, *Lecture 11: Integer 1*, 6.851 scribe notes by S. Fingeret, S. Rao and
  P. Christiano (Section 11.3, p. 102: the problem, with insertion, deletion and successor
  queries; Section 11.4 and Theorem 33, pp. 103–104: the same structure, the recurrence
  $T(u) \le T(\sqrt u) + O(1)$ with one non-constant recursive call per operation, an insertion
  into an empty cluster and a deletion that empties a cluster taking constant time, and the bound
  $O(\log \log u)$ for successor, insertion and deletion; Theorem 33 also names predecessor,
  which is not stated here)][demaine2012advancedds]
- [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  3rd edition (Section 20.3: van Emde Boas trees) (not read; unverified)][cormen2009clrs3]

In both sources an insertion or a deletion can make a second, constant-time call into a cluster
(Lecture 4, INSERT lines 8–10 and DELETE lines 7–9; 6.851 scribe notes, pp. 103–104). The bound
of one counted invocation per level, counting trivial invocations, is the contract of the
local-update rules of `Runs`, and the explicit upper bound $d + 1$ on the number of invocations
is derived here; the statement bounds the number of invocations and does not give its exact
value. The sources keep the minimum as a stored field; the cached-minimum clause is derived
here. -/
theorem vanEmdeBoasRecursionDepth (d : Nat) :
    Nat.log 2 (Nat.log 2 (universeSize d)) = d ∧
    (∀ t : RecursiveVanEmdeBoas d, t.Valid →
      (∀ m, t.min? = some m ↔ m ∈ t.contents ∧ ∀ y ∈ t.contents, m ≤ y) ∧
        (t.min? = none ↔ t.contents = ∅)) ∧
    (∀ (t : RecursiveVanEmdeBoas d) (op : Operation) (x : Key d), op ≠ .member → t.Valid →
      Legal op t x →
      ((∃ (a : Answer d) (calls : List Destination) (n : Nat), CountedRuns op t x a calls n) ∧
        ∀ (a : Answer d) (calls : List Destination) (n : Nat), CountedRuns op t x a calls n →
          Correct op t x a ∧ calls.length ≤ 1 ∧ 1 ≤ n ∧
            n ≤ Nat.log 2 (Nat.log 2 (universeSize d)) + 1) ∧
      ∀ (cost : (d' : Nat) → Operation → RecursiveVanEmdeBoas d' → Key d' → Nat) (c : Nat),
        (∀ (d' : Nat) (op' : Operation) (t' : RecursiveVanEmdeBoas d') (x' : Key d'),
          cost d' op' t' x' ≤ c) →
        (∃ (a : Answer d) (calls : List Destination) (w : Nat), ChargedRuns cost op t x a calls w) ∧
        ∀ (a : Answer d) (calls : List Destination) (w : Nat), ChargedRuns cost op t x a calls w →
          w ≤ c * (Nat.log 2 (Nat.log 2 (universeSize d)) + 1)) := by
  refine ⟨log_log_universeSize d, fun t hv => min?_correct hv, fun t op x _ hv hl => ?_⟩
  obtain ⟨⟨a, calls, hrun⟩, hcor⟩ := recursiveTreeWithExcludedMinimum.2.2 d t op x hv hl
  rw [log_log_universeSize]
  refine ⟨⟨?_, fun a calls n h => ?_⟩,
    fun cost c hc => ⟨?_, fun a calls w h => chargedRuns_le hc h⟩⟩
  · obtain ⟨n, hn⟩ := (runs_iff_exists_chargedRuns _).1 hrun
    exact ⟨a, calls, n, hn⟩
  · obtain ⟨hc, hlen⟩ := hcor a calls ((runs_iff_exists_chargedRuns _).2 ⟨n, h⟩)
    refine ⟨hc, hlen, one_le_of_countedRuns h, ?_⟩
    have := chargedRuns_le (c := 1) (fun _ _ _ _ => le_rfl) h
    omega
  · obtain ⟨w, hw⟩ := (runs_iff_exists_chargedRuns cost).1 hrun
    exact ⟨a, calls, w, hw⟩

end Cslib.Algorithms.Lean.VanEmdeBoas.ExcludedMinimum
