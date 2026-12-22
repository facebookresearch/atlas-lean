/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ContinuousInclusion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection

/-!
# Equilibrium in an abstract economy

The continuous inclusion predicate takes a vector space as its domain. The profile space
need not be one, so we pull the correspondence back along coordinatewise nearest-point
projection. This is a continuous retraction by `lipschitzWith_convexProjection` and
`convexProjection_eq_self_of_mem`. A relative witness pulls back along the projection, and
an ambient witness restricts along the inclusion: in either direction the open neighborhood
and the closed graph of the convex hull pull back by continuous maps.
-/

@[expose] public section

open MathlibExt.Economics.ContinuousInclusionWanted
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

namespace WantedExt.Economics

/-- In a finite economy each agent `i` has a nonempty compact convex action set `X i` in a
Euclidean space. At each action profile `x`, the constraint set `A i x` and the preferred set
`P i x` lie in `X i`. The constraints are upper hemicontinuous with nonempty closed convex
values. Write `ψ i x` for their intersection with the preferred set. Wherever `ψ i x` is
nonempty, `ψ i` has the continuous inclusion property at `x` relative to the profile space
(expressed by projecting ambient profiles onto the action sets). At every profile, agent
`i`'s action lies outside the convex hull of `ψ i x`.

Then some profile gives every agent a feasible action and leaves every `ψ i x` empty.

Source: [W. He and N. C. Yannelis, *Existence of Walrasian equilibria with discontinuous,
non-ordered, interdependent and price-dependent preferences* (Economic Theory 61, 2016,
§2, Definition 1, pp. 498–499; §3.1, Theorem 1 and the discussion before Corollary 1,
pp. 499–501)][he2016walrasian], specialized to finite agent sets, Euclidean action spaces
and closed constraint values. -/
theorem_wanted exists_equilibrium_of_continuousInclusion {I : Type*} [Finite I] (d : I → ℕ)
    (X : ∀ i, Set (EuclideanSpace ℝ (Fin (d i))))
    (A P : ∀ i, (∀ j, ↥(X j)) → Set (EuclideanSpace ℝ (Fin (d i))))
    (hX : ∀ i, (X i).Nonempty ∧ IsCompact (X i) ∧ Convex ℝ (X i))
    (hAP : ∀ i x, A i x ⊆ X i ∧ P i x ⊆ X i)
    (hA : ∀ i x, (A i x).Nonempty ∧ Convex ℝ (A i x) ∧ IsClosed (A i x))
    (hUpper : ∀ i, UpperHemicontinuous (A i))
    (hIncl :
      let project (y : ∀ j, EuclideanSpace ℝ (Fin (d j))) (j : I) : ↥(X j) :=
        ⟨convexProjection (X j) (y j),
          convexProjection_mem (hX j).1 (hX j).2.1.isComplete (hX j).2.2 (y j)⟩
      ∀ i x, (A i x ∩ P i x).Nonempty →
        (continuousInclusionProperty (fun y => A i (project y) ∩ P i (project y))).1.2
          (fun j => (x j).val))
    (hExcl : ∀ i (x : ∀ j, ↥(X j)), (x i).val ∉ convexHull ℝ (A i x ∩ P i x)) :
    ∃ x : ∀ j, ↥(X j), ∀ i, (x i).val ∈ A i x ∧ A i x ∩ P i x = ∅

end WantedExt.Economics
