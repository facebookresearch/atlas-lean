/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Graphs with a finite resolving set are locally finite

If a connected simple graph has a finite resolving set `W` (every two distinct vertices are
separated by their distance to some `w ∈ W`), then every vertex has finitely many neighbours: the
neighbours of `x` have distance vectors to `W` in a finite box around that of `x`, and the
distance vector map is injective.

## Main results

* `SimpleGraph.finite_neighborSet_of_resolving`
-/

@[expose] public section

open Finset Set

namespace SimpleGraph

/-- A connected graph with a finite resolving set `W` has finite neighbour sets. -/
theorem finite_neighborSet_of_resolving {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (W : Finset V)
    (hW : ∀ x y : V, x ≠ y → ∃ w ∈ W, G.dist x w ≠ G.dist y w)
    (x : V) : (G.neighborSet x).Finite := by
  let f : V → (↥W → ℕ) := fun v w => G.dist v ↑w
  have f_inj : Function.Injective f := by
    intro a b hab
    by_contra h
    obtain ⟨w, hw, hdist⟩ := hW a b h
    have : f a ⟨w, hw⟩ = f b ⟨w, hw⟩ := congr_fun hab ⟨w, hw⟩
    exact hdist this
  have hbound : ∀ v ∈ G.neighborSet x, ∀ w : ↥W, f v w ≤ f x w + 1 := by
    intro v hv w
    simp only [f]
    have hadj : G.Adj v x := ((G.mem_neighborSet x v).mp hv).symm
    have hdist_vx : G.dist v x = 1 := G.dist_eq_one_iff_adj.mpr hadj
    have htri := hconn.dist_triangle (G := G) (u := v) (v := x) (w := ↑w)
    linarith
  have hfin_image : (f '' (G.neighborSet x)).Finite := by
    apply Set.Finite.subset (Set.Finite.pi (fun w => Set.finite_Iic (f x w + 1)))
    intro g hg
    obtain ⟨v, hv, rfl⟩ := hg
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
    exact hbound v hv
  exact Set.Finite.of_finite_image hfin_image (f_inj.injOn)

end SimpleGraph
