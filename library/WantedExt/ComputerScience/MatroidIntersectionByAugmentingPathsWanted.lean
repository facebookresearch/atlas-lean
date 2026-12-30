/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Greedy.MatroidIntersection.Termination
public import CSLibExt.Crypto.Framework.Oracle
public import Mathlib.Data.List.Chain

/-!
# Matroid intersection by augmenting paths

The general algorithm can rebuild the exchange graph at every phase. For the faster bound
we count actual oracle calls, not full graph reconstructions. In particular, the program
must work for every pair of matroids on the given ground set without being told their ranks.
-/

namespace Matroid.Intersection

open Set Cslib.Crypto.Framework
open scoped symmDiff

open scoped Classical in
/-- Let two matroids have the same finite ground set of size `n`. In the exchange graph of a
common independent set `I`, a path joins an outside element addable in the first matroid to
one addable in the second. It may have zero arcs. An inside-to-outside arc allows exchange
in the first matroid, and an outside-to-inside arc allows exchange in the second. A path
without shortcuts is simple, has no forward arc skipping a vertex, has no later source and
no earlier sink. Toggling its vertices preserves common independence and adds one to the size.

Starting from the empty set, every such run terminates. When there is no joining path,
let `U` be the vertices that can reach a sink, including the sinks. The first rank of `U`
plus the second rank of its complement equals the size of `I` and bounds the size of every
common independent set, so `I` is maximum.

Write `r` for the larger ground rank. Rebuilding at every visited set, including the last,
uses `O(r² n)` independence queries: in each matroid test every outside addition and every
inside-outside exchange. There is a shortest-path implementation using `O(r^(3/2) n)`
queries. Its output records the successive sets after each toggle and the final `U`.
The query bit selects the first matroid when false and the second when true. We square the
second bound and use `max 1 r` in both bounds to allow the initial tests at rank zero.

Source: ATLAS roadmap, *Matroid intersection by augmenting paths*, Algorithm and Theorem,
items 1–3, and *Independence-query count of matroid intersection*, proof sketch. The former
credits [M. X. Goemans, *Matroid Intersection*, MIT 18.438 (Lecture 11, Definition 3,
proof of Theorem 4, §4 and Remark 1 on Cunningham's bound)][goemans2009matroidintersection]
(not read; unverified). -/
public theorem_wanted matroidIntersectionByAugmentingPaths :
    ∃ C : ℕ, ∀ (α : Type*) [Finite α],
      ∃ fast : OracleComp (Bool × Set α) Bool (List (Set α) × Set α),
        ∀ M N : Matroid α, M.E = univ → N.E = univ →
          let n := Nat.card α
          let r := max M.eRank.toNat N.eRank.toNat
          let advance := fun I J : Set α ↦
            ∃ k p, Joins M N I k p ∧ InjOn p (Iic k) ∧
              (∀ i, 0 < i → i ≤ k → p i ∉ addable M I) ∧
              (∀ i < k, p i ∉ addable N I) ∧
              (∀ i j, i + 1 < j → j ≤ k → ¬ Arc M N I (p i) (p j)) ∧
              J = I ∆ vertices k p
          let cost := fun I : Set α ↦ 2 * (n - I.ncard) * (1 + I.ncard)
          let oracle := fun q : Bool × Set α ↦
            decide (if q.1 then N.Indep q.2 else M.Indep q.2)
          let out := OracleComp.run oracle fast
          (∀ I, M.Indep I → N.Indep I →
            (∀ J, advance I J → M.Indep J ∧ N.Indep J ∧ J.ncard = I.ncard + 1) ∧
            (Terminal M N I ↔ ¬ ∃ J, advance I J) ∧
            (Terminal M N I →
              let U := canReachSink M N I
              let bound := M.eRk U + N.eRk Uᶜ
              I.encard = bound ∧ ∀ J, M.Indep J → N.Indep J →
                J.encard ≤ bound ∧ J.ncard ≤ I.ncard)) ∧
          Acc (fun J I ↦ advance I J) ∅ ∧
          (∀ L : List (Set α), (∅ :: L).IsChain advance →
            ((∅ :: L).map cost).sum ≤ C * (max 1 r) ^ 2 * n) ∧
          (∅ :: out.1).IsChain (Step M N) ∧
          (∃ I, (∅ :: out.1).getLast? = some I ∧ Terminal M N I ∧
            M.Indep I ∧ N.Indep I ∧ out.2 = canReachSink M N I) ∧
          (OracleComp.queries oracle fast).length ^ 2 ≤ C * (max 1 r) ^ 3 * n ^ 2

end Matroid.Intersection
