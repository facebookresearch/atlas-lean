/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.UniversalCover
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import MathlibExt.Topology.Covering.Spanier

/-!
# Realizing subgroups of the fundamental group by covering spaces

For a path-connected, locally path-connected and semilocally simply connected base, construct a
path-connected based covering whose image subgroup is the prescribed subgroup. Every subgroup of
the fundamental group of such a base satisfies the open-cover condition
(`OpenCoverSubgroup.admits_of_semilocal`), so `OpenCoverSubgroup.realized_iff` realizes it. The
covering space consists of the endpoint paths modulo prefix loops in the subgroup; this works for
arbitrary subgroups, not just normal ones.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Proposition 1.36 and its proof, pp. 66–67. Page numbers here are those of that edition.
-/

open Function FundamentalGroup

public section

universe u

namespace UniversalCover

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X]

/-- **Every subgroup of the fundamental group is realized by a covering space.** Let $X$ be
path-connected, locally path-connected and semilocally simply connected, and fix $x\in X$.
For any subgroup $H\leq\pi_1(X,x)$ there are a path-connected space $E$, a surjective covering
map $p:E\to X$, and a point $e$ over $x$ such that the image of
$p_*:\pi_1(E,e)\to\pi_1(X,x)$ is $H$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=75),
online edition, §1.3, Proposition 1.36 and its proof, pp. 66–67. -/
theorem exists_coveringMap_range_eq (x : X) (H : Subgroup (FundamentalGroup X x)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : PathConnectedSpace E) (p : C(E, X)) (e : E)
      (he : p e = x), IsCoveringMap p ∧ Surjective p ∧ (mapOfEq p he).range = H := by
  obtain ⟨E, _, _, p, hp, e, hs, hr⟩ :=
    (OpenCoverSubgroup.realized_iff H).mpr (OpenCoverSubgroup.admits_of_semilocal H)
  exact ⟨E, _, inferInstance, ⟨p, hp.continuous⟩, e, e.property, hp, hs, hr⟩

end UniversalCover
