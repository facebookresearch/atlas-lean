/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.IntegerOptimum

/-!
# The generalized triangle on five-uniform families

A cyclic Steiner system supplies the lower bound. For the upper bound, first compare families
of large minimum degree with blow-ups. Stability puts them near a design, transversal sampling
bounds their size, and the integer comparison transfers the bound to the fixed cyclic design.
Deleting low-degree vertices rules out exceptions for all sufficiently large orders.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

open FiveTriangle

/--
**Norin–Yepremyan theorem for $\mathcal{T}_5$.** There exist a Steiner system $D$ of type
$S(4, 5, 11)$ on $\{0, \dots, 10\}$ and an $n_0 \in \mathbb{N}$ such that for every $n \ge n_0$,
the Turán number $\mathrm{ex}(n, \mathcal{T}_5)$ of the generalized triangle $\mathcal{T}_5$ (the
book $B_{5,2}$) equals the largest number of edges of a $5$-uniform blow-up of $D$ along a map
$\{0, \dots, n-1\} \to \{0, \dots, 10\}$.

Norin and Yepremyan proved more: for all large $n$, every extremal $\mathcal{T}_5$-free
$5$-uniform hypergraph on $n$ vertices is a blow-up of $S(4, 5, 11)$ (the Frankl–Füredi
construction).

Source: AimPL: Hypergraph Turán problem,
Problem 2.1 (Frankl-Füredi), http://aimpl.org/hypergraphturan/2/; resolution: S. Norin and L.
Yepremyan, Turán number of generalized triangles, J. Combin. Theory Ser. A 146 (2017), 312-343,
arXiv:1501.01913, Theorem 1.1: there is n0 such that for all n ≥ n0, ex(n, 𝒯_r) = ex(n, Σ_r) for r =
5, 6, and the extremal graphs are blow-ups of the unique (11, 5, 4) and (12, 6, 5) Steiner systems;
the blow-ups are the Frankl-Füredi lower-bound constructions named in the AimPL problem,
https://doi.org/10.1016/j.jcta.2016.09.003.
-/
public theorem generalizedTriangleFiveTuranNumber_holds : generalizedTriangleFiveTuranNumber := by
  obtain ⟨D, hd⟩ := design_exists
  have hu : ∀ m ≥ 10 ^ 2101, ∀ G : Finset (Finset (Fin m)), SetFamily.IsUniform G 5 →
      ¬ ContainsGeneralizedTriangle 5 G → High G → G.card ≤ maxBlowUpSize D 5 m := by
    intro m hm G hg hf hh
    by_contra! he
    obtain ⟨E, hE, φ, hp, hl⟩ := compare hm hg hf hh (cleanup D hd hm hg hf he.le)
    exact he.not_ge (hl.trans (balance hd hE φ hp))
  obtain ⟨n₀, hn⟩ := eventual_upper hd hu
  exact ⟨D, hd, n₀, fun n h => le_antisymm (hn n h) (lower hd n)⟩

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
