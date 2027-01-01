/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Connected.Basic
public import MathlibExt.Geometry.ProperCrossingConflictGraph

public section

namespace WantedExt.Geometry.CrossingFamilyUnboundedRegionsWanted

open scoped EuclideanGeometry
open MathlibExt.Geometry.ProperCrossingConflictGraphWanted

/-- **A crossing family puts an endpoint in each unbounded region.** Let $P$ be a finite
set of points in the Euclidean plane with no three collinear. Suppose $p \ge 1$ segments
join distinct points of $P$ and each pair of segments crosses in their interiors.
Their endpoint set $E$ has cardinality $2p$. There are $p$ pairwise nonparallel lines
such that every unbounded connected component $R$ of the complement of their union
satisfies $|R \cap E| = 1$. This counts only endpoints of the chosen segments.

Source: P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, “Partitions of complete
geometric graphs into plane trees,” *Computational Geometry* 34 (2006), 116–125,
Lemma 14 (arrangement step). -/
theorem_wanted exists_lines_unique_endpoint_in_unbounded_regions
    {p : ℕ} (hp : 1 ≤ p) (P : Finset ℝ²)
    (hP : EuclideanGeometry.NonTrilinear (↑P : Set ℝ²))
    (s : Fin p → {e : Sym2 ℝ² //
      ∃ a b, a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ e = Sym2.mk a b})
    (hcross : Pairwise fun i j => (properCrossingConflictGraph P hP).1.Adj (s i) (s j)) :
    let E : Set ℝ² := {y | ∃ i : Fin p, y ∈ (s i).val}
    E.ncard = 2 * p ∧
      ∃ L : Fin p → AffineSubspace ℝ ℝ²,
        (∀ i, Module.finrank ℝ (L i).direction = 1) ∧
        (Pairwise fun i j => (L i).direction ≠ (L j).direction) ∧
        let U : Set ℝ² := (⋃ i : Fin p, (L i : Set ℝ²))ᶜ
        ∀ x ∈ U,
          let R := connectedComponentIn U x
          ¬ Bornology.IsBounded R → ∃! y : ℝ², y ∈ R ∧ y ∈ E

end WantedExt.Geometry.CrossingFamilyUnboundedRegionsWanted
