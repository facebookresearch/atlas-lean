/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Basic
public import MathlibExt.GroupTheory.LeftInvariantMean

@[expose] public section

universe u

namespace MathlibExt.GroupTheory.DayFixedPointWanted

/-- **Day's fixed-point theorem for amenable groups.** A discrete group $G$ admits a
left-invariant mean if and only if every continuous affine action of $G$ on a nonempty compact
convex subset of a locally convex Hausdorff real topological vector space has a global fixed
point.

More precisely, for a group $G$ (discrete, in the sense that the mean is defined on bounded
functions on the discrete copy of $G$), `Nonempty (LeftInvariantMean G)` holds if and only if,
for every real locally convex Hausdorff topological vector space $E$ in the same universe as $G$,
every nonempty compact convex $K \subseteq E$, and every action of $G$ on $K$ by continuous
affine transformations — a `MulAction` of $G$ on $K$ where each $g$ acts by a map $K \to K$
continuous for the subspace topology (`hact_cont`, stated through the coercion to $E$) and
preserving convex combinations within $K$ (`hact_affine`) — there is $x \in K$ with
$g \cdot x = x$ for all $g \in G$. The same-universe convention lets Day's proof apply the
fixed-point property to the weak-star dual of the bounded functions on $G$.

Sources: Mahlon M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5
(1961), 585–590, DOI 10.1215/ijm/1255631582, Theorem 1; Alan L. T. Paterson, *Amenability*,
Mathematical Surveys and Monographs, vol. 29, American Mathematical Society (1988),
DOI 10.1090/surv/029, Chapter 2, Theorem 2.24. -/
public theorem_wanted day_fixedPoint (G : Type u) [Group G] :
    Nonempty (MetaMathlibExt.LeftInvariantMean G) ↔
      ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [ContinuousAdd E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (K : Set E) (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
        (hK_convex : Convex ℝ K) [MulAction G K]
        (hact_cont : ∀ g : G, Continuous (fun x : K ↦ ((g • x).val : E)))
        (hact_affine : ∀ (g : G) (x y : K) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
          (hmem : t • x.val + (1 - t) • y.val ∈ K),
          (g • ⟨t • x.val + (1 - t) • y.val, hmem⟩ : K).val =
            t • (g • x : K).val + (1 - t) • (g • y : K).val),
        ∃ x : K, ∀ g : G, g • x = x

end MathlibExt.GroupTheory.DayFixedPointWanted
