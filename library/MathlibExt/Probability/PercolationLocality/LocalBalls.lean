/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Rooted local convergence of transitive graphs -/

@[expose] public section

namespace MathlibExt.Probability.ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

/-- The induced subgraph on `{w | G.dist v w ≤ r}`. Mathlib's `SimpleGraph.dist` is `0` between
vertices in different components, so every vertex outside the component of `v` is in this set; for
connected `G` (as in `expanderLimitPercolationThreshold`) it is the closed ball `B_G(v, r)` of
radius `r` around `v` in the graph metric. -/
abbrev ball {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) :
    SimpleGraph {w : V // G.dist v w ≤ r} :=
  G.induce {w : V | G.dist v w ≤ r}

/-- Local convergence of graphs, in the form Hutchcroft gives for transitive graphs (Ann. Probab. 48
(2020), 1352-1371, Section 1, before Conjecture 1.1): for every `r` there is `N` such that for all
`n ≥ N`, every vertex `vₙ` of `Gₙ` and every
vertex `v` of `G`, the ball of radius `r` around `vₙ` in `Gₙ` is isomorphic to the ball of radius
`r` around `v` in `G` by an isomorphism sending `vₙ` to `v`. These are the balls of `ball`, so
for disconnected graphs they also contain the vertices outside the component of their centre.
Hutchcroft takes `r ≥ 1`; the case `r = 0` is trivial for connected graphs. -/
def ConvergesLocally {V : ℕ → Type*} (Gs : ∀ n, SimpleGraph (V n)) {W : Type*}
    (G : SimpleGraph W) : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (vn : V n) (v : W),
    ∃ e : ball (Gs n) vn r ≃g ball G v r, (e ⟨vn, by simp⟩ : W) = v

end MathlibExt.Probability.ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
