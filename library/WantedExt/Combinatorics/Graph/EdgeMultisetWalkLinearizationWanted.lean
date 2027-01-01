/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Graph.EdgeMultisetWalk

/-!
# Linear constraints for walks and trails in flow decompositions

The target concerns the linear form of the reachability and decomposition programs of
`MathlibExt.Combinatorics.Graph.EdgeMultisetWalk`, including the minimum number of walks or trails.
-/

namespace MathlibExt.Combinatorics.Graph.EdgeMultisetWalk

/-- **Edge multisets realizable as a single s-t walk or trail.** This target formalizes the
exact ILP claim attributed to Dias, Williams, Mumey and Tomescu. The label bounds and the choice
of one indicator per possible weight specify the encoding here, not a claim about their notation.

Let `N` be a directed flow network on `n` vertices with decidable equality, unique source `s`,
unique sink `t` and positive integer edge flows `f` conserved off `{s,t}`. Cycles are allowed,
and `s` and `t` need not be distinct.
For nonnegative integer edge counts `x` and fixed bound `B`, a slot requires at most one unit
out of `s` and conservation off `{s,t}`. Write `Y(v)` for the sum of incoming selectors `y`.
Require nonnegative integer labels `d` and binary selectors with `d(s) = 1`, `Y(v) ≤ 1` and
`d(v) ≤ n Y(v)` for `v ≠ s`. On each edge `(u,v)` require `y ≤ x ≤ B Y(v)` and
`d(u) + 1 + (n+1)y ≤ d(v) + n+1`. Only values on network edges matter.

The single-slot claim is that zero counts are feasible at bound zero and, for any multiset of
network edges, feasibility at its cardinality together with nonemptiness is equivalent both to
realizability as a nonempty `s`-`t` walk and to balance with reachability from `s` of all incident
vertices. Balance means incoming minus outgoing counts are `-1` at `s`, `1` at `t`, zero elsewhere.
For a set of edges the corresponding three conditions use a trail (no repeated edge) and, in
place of reachability, an outgoing edge from every strong component of the incident vertices
other than `{t}`.

Set `F = max 1 (∑ e, f e)` over network edges. Use `k` slots with bound `F`, restricting `x` to
binary counts for trails. In each slot choose one weight `j` from `1` through `F` by nonnegative
integer indicators `b` summing to one. Split each count `x e` into nonnegative integer parts
`r j e ≤ f e * b j`. For each edge require the sum of `j * r j e` over slots and weights to be
`f e`. The target equates feasibility for each natural `k`, including zero, with a decomposition
into at most `k` nonempty walks (respectively trails) from `s` to `t` whose positive integer
weights times traversal counts sum to `f` on each edge. The least feasible `k` should be exactly
the size of a minimum such decomposition, with neither minimum required to exist.

Source: [F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, *Minimum flow decomposition
in graphs with cycles using integer linear programming* (§2, Definitions 1–4; §3,
Lemmas 1–3)][dias2022minimum] (not read; unverified). -/
public theorem_wanted FlowNetwork.linearizedWalkTrail_iff {V : Type*} [Finite V] [DecidableEq V]
    (N : FlowNetwork V) :
    let n := Nat.card V
    let incoming (x : V × V → ℕ) (v : V) := ∑ e ∈ N.E with e.2 = v, x e
    let outgoing (x : V × V → ℕ) (v : V) := ∑ e ∈ N.E with e.1 = v, x e
    let slot (B : ℕ) (x : V × V → ℕ) :=
      outgoing x N.s ≤ 1 ∧ (∀ v, v ≠ N.s → v ≠ N.t → incoming x v = outgoing x v) ∧
      ∃ (d : V → ℕ) (y : V × V → ℕ), d N.s = 1 ∧
        (∀ v, v ≠ N.s → incoming y v ≤ 1 ∧ d v ≤ n * incoming y v) ∧
        ∀ e ∈ N.E, y e ≤ 1 ∧ y e ≤ x e ∧ x e ≤ B * incoming y e.2 ∧
          d e.1 + 1 + (n + 1) * y e ≤ d e.2 + (n + 1)
    let F := max 1 (∑ e ∈ N.E, N.f e)
    let feasible (trails : Bool) (k : ℕ) :=
      ∃ (x : Fin k → V × V → ℕ) (b : Fin k → Fin F → ℕ) (r : Fin k → Fin F → V × V → ℕ),
        (∀ i, slot F (x i) ∧ (trails = true → ∀ e ∈ N.E, x i e ≤ 1) ∧
          (∑ j, b i j) = 1 ∧ ∀ e ∈ N.E, x i e = ∑ j, r i j e ∧
            ∀ j, r i j e ≤ N.f e * b i j) ∧
        ∀ e ∈ N.E, (∑ i, ∑ j : Fin F, (j.val + 1) * r i j e) = N.f e
    slot 0 (fun _ => 0) ∧
    (∀ W : Multiset (V × V), (∀ e ∈ W, e ∈ N.E) →
      [IsWalkRealizable N.s N.t W, IsSTBalanced W N.s N.t ∧ AllReachableFrom W N.s,
        W ≠ 0 ∧ slot W.card W.count].TFAE) ∧
    (∀ T : Finset (V × V), T ⊆ N.E →
      [IsTrailRealizable N.s N.t T, IsSTBalanced T.val N.s N.t ∧ HasExitEdges T.val N.t,
        T.Nonempty ∧ slot T.card T.val.count].TFAE) ∧
    ∀ trails : Bool,
      let K := if trails then ElementKind.trail else ElementKind.walk
      (∀ k, feasible trails k ↔ N.HasDecomposition K k) ∧
      ∀ m, IsLeast {k | feasible trails k} m ↔ ∃ D, N.IsMinimumDecomposition K D ∧ D.length = m

end MathlibExt.Combinatorics.Graph.EdgeMultisetWalk
