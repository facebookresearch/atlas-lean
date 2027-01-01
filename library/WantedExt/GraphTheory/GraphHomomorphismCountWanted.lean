/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Graph homomorphism count
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Graph.GraphMinor

@[expose] public section

namespace MetaMathlibExt

structure LoopFinGraph where
  V : Type*
  [fin : Finite V]
  Adj : V → V → Prop
  symm : ∀ u v, Adj u v → Adj v u

/-- **Graph homomorphism count.** For finite undirected graphs `K` and `G` without parallel
edges, in which a vertex may carry a loop, `homCount K G` is the number `hom(K, G)` of vertex
maps `f : K.V → G.V` such that `u ∼ v` in `K` implies `f u ∼ f v` in `G` for all vertices `u`
and `v`, where `u ∼ u` holds when `u` has a loop; each map counts once, and maps need not be
injective nor preserve nonadjacency. A looped vertex of `K` must map to a looped vertex of `G`,
so `homCount K G = Nat.card {f : K.V → G.V // ∀ u v, K.Adj u v → G.Adj (f u) (f v)}`.

Source: L. Mančinska and D. E. Roberson, "Quantum isomorphism is equivalent to equality of
homomorphism counts from planar graphs," FOCS 2020, pp. 661–672,
https://doi.org/10.1109/FOCS46700.2020.00067 (arXiv:1910.06958v2, §2.1, Definition 2.1). -/
def_wanted homCount (K G : LoopFinGraph) : {n : ℕ // n = Nat.card {f : K.V → G.V // ∀ u v,
  K.Adj u v → G.Adj (f u) (f v)}}

end MetaMathlibExt
