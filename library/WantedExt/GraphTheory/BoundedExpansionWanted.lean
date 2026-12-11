/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MathlibExt.GraphTheory.BoundedExpansionWanted

def IsShallowTopologicalMinor (s : ℕ) {m n : ℕ}
    (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin m ↪ Fin n,
    ∃ paths : ∀ (u v : Fin m), u < v → H.Adj u v → G.Walk (f u) (f v),
      (∀ (u v : Fin m) (huv : u < v) (he : H.Adj u v),
        (paths u v huv he).IsPath ∧
        1 ≤ (paths u v huv he).length ∧ (paths u v huv he).length ≤ s + 1 ∧
        ∀ z ∈ (paths u v huv he).support.tail.dropLast, ∀ w : Fin m, z ≠ f w) ∧
      ∀ (u v x y : Fin m) (huv : u < v) (hxy : x < y)
        (he : H.Adj u v) (he' : H.Adj x y),
        (u ≠ x ∨ v ≠ y) →
          List.Disjoint (paths u v huv he).support.tail.dropLast
            (paths x y hxy he').support.tail.dropLast

open Classical in
noncomputable def shallowTopologicalAverageDegrees (s : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) : Finset ℝ :=
  (Finset.range (n + 1)).biUnion fun m =>
    ((Finset.univ : Finset (SimpleGraph (Fin m))).filter fun H =>
      0 < m ∧ IsShallowTopologicalMinor s H G).image fun H =>
        2 * (H.edgeSet.ncard : ℝ) / (m : ℝ)

open Classical in
public theorem shallowTopologicalAverageDegrees_nonempty (s : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (insert 0 (shallowTopologicalAverageDegrees s G)).Nonempty :=
  Finset.insert_nonempty _ _

open Classical in
noncomputable def shallowTopologicalDensity (s : ℕ) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℝ :=
  (insert 0 (shallowTopologicalAverageDegrees s G)).max'
    (shallowTopologicalAverageDegrees_nonempty s G)

/-- A class `C` of finite simple graphs has **bounded expansion** precisely when
`∀ s ≥ 1, ∃ Dₛ : ℝ, ∀ G ∈ C, shallowTopologicalDensity s G ≤ Dₛ`.
Finite graphs are represented on `Fin n`, and `C n` records the graphs of order `n`.
At depth `s : ℕ`, each edge of a shallow topological minor is replaced by a simple path
of length between `1` and `s + 1`; internal vertices avoid all branch vertices and are
disjoint between distinct edges. Only the orientation `u < v` is used for each edge.
The paths lie in `G`, with no inducedness requirement. The density is the maximum of
`2|E(H)|/|V(H)|` over nonempty such minors, with `0` included to give value `0` for an
empty graph. Injectivity bounds the minor's order by `n`, so the maximum is finite.
The real bound may depend on `s`, but is uniform over all orders and all graphs in `C`.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, §3.2,
Definition 3.1 and the preceding definition of the shallow topological density, in the
numbering of the full version (not read; unverified). -/
def_wanted boundedExpansion :
    {P : ((n : ℕ) → Set (SimpleGraph (Fin n))) → Prop //
      ∀ C, P C ↔ ∀ s : ℕ, 1 ≤ s → ∃ D : ℝ,
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n →
          shallowTopologicalDensity s G ≤ D}

end MathlibExt.GraphTheory.BoundedExpansionWanted
