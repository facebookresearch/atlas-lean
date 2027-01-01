/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.ColoringModular
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite-palette chromatic polynomials under vertex permutations

Weights of proper colorings are transported by precomposition with a vertex equivalence.
The vertex monomial is unchanged, so symmetric edge additions give a modular midpoint.
-/

namespace StanleyStembridge

open MvPolynomial SimpleGraph

/-- The proper-coloring sum on `G` with finite palette `K`, assigning the monomial given by
one variable per vertex and taking coefficients in `R`. -/
@[expose] public noncomputable def poly {V : Type*} [Fintype V] (K R : Type*) [Fintype K]
    [CommSemiring R] (G : SimpleGraph V) : MvPolynomial K R :=
  G.properColoringWeightSum (fun k : V → K => ∏ v, X (k v))

/-- Relabeling vertices of a graph preserves its finite-palette coloring polynomial. -/
public theorem poly_eq_of_relabel {V W : Type*} [Fintype V] [Fintype W] (K R : Type*)
    [Fintype K] [CommSemiring R] {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ i j, G.Adj i j ↔ H.Adj (e i) (e j)) : poly K R G = poly K R H := by
  classical
  unfold poly SimpleGraph.properColoringWeightSum
  refine Finset.sum_bij (fun k _ => k ∘ e.symm) ?_ ?_ ?_ ?_
  · intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
    exact (Finset.mem_filter.mp hk).2 _ _ ((he _ _).mpr (by simpa using huv))
  · intro k _ l _ h
    funext v
    simpa using congrFun h (e v)
  · intro k hk
    refine ⟨k ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩, ?_⟩
    · exact (Finset.mem_filter.mp hk).2 _ _ ((he u v).mp huv)
    · funext w; simp
  · intro k _
    exact (e.symm.prod_comp (fun v => (X (k v) : MvPolynomial K R))).symm

/-- Suppose `x` and `z` are adjacent, `y` is distinct from both, and the transposition swapping
`x` and `z` while fixing every other vertex preserves adjacency. Twice the coloring polynomial
with `xy` adjoined equals the sum of the original polynomial and the polynomial with both `xy`
and `zy` adjoined. -/
public theorem poly_modular_twin_edges {V : Type*} [Fintype V] [DecidableEq V] (K R : Type*)
    [Fintype K] [CommSemiring R] (G : SimpleGraph V) {x y z : V} (hxz : G.Adj x z)
    (hxy : x ≠ y) (hzy : z ≠ y)
    (hs : ∀ u v, G.Adj u v ↔ G.Adj (Equiv.swap x z u) (Equiv.swap x z v)) :
    poly K R (G ⊔ edge x y) + poly K R (G ⊔ edge x y) =
      poly K R ((G ⊔ edge x y) ⊔ edge z y) + poly K R G := by
  have hyv : Equiv.swap x z y = y := Equiv.swap_apply_of_ne_of_ne hxy.symm hzy.symm
  have hswap : poly K R (G ⊔ edge x y) = poly K R (G ⊔ edge z y) := by
    apply poly_eq_of_relabel K R (Equiv.swap x z)
    intro u v
    have hz (w : V) : Equiv.swap x z w = z ↔ w = x := by
      conv_lhs => rhs; rw [← Equiv.swap_apply_left x z]
      exact (Equiv.swap x z).injective.eq_iff
    have hy (w : V) : Equiv.swap x z w = y ↔ w = y := by
      conv_lhs => rhs; rw [← hyv]
      exact (Equiv.swap x z).injective.eq_iff
    simp only [sup_adj, edge_adj, ← hs, hy, hz, ne_eq, (Equiv.swap x z).injective.eq_iff]
  have hm := G.properColoringWeightSum_modular hxz hxy hzy
    (fun k : V → K => (∏ v, X (k v) : MvPolynomial K R))
  change poly K R G + poly K R ((G ⊔ edge x y) ⊔ edge z y) =
    poly K R (G ⊔ edge x y) + poly K R (G ⊔ edge z y) at hm
  rw [← hswap] at hm
  exact hm.symm.trans (add_comm ..)

end StanleyStembridge
