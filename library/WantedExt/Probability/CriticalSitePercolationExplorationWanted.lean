/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.CriticalSitePercolation

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant

namespace MathlibExt.Probability.CriticalSitePercolationExplorationWanted

/-- Critical triangular-lattice site percolation and its exploration interface.
The sites embedded by `sitePoint 1` are `ℤ + exp(iπ/3)ℤ`; their dual faces are `hexagon`.
Under `criticalLaw`, site (equivalently face) colors are independent, with each color having
probability `1/2`. The law is invariant under exchanging the colors. In a hexagonal Jordan
domain, a black crossing between opposite arcs is complementary to a white crossing between
the other two arcs. For every coloring and two distinct admissible boundary tips, Dobrushin
boundary conditions determine a unique simple path from the first mark to the second,
keeping black faces on the right and white faces on the left.

The standard discrete-domain conditions are explicit: positive mesh, finitely many nonempty
faces, simple connectivity, an entire simple counterclockwise boundary cycle, distinct marked
tips incident to one interior face, and prescribed exterior colors along the two arcs. The tip
condition supplies the discrete endpoint admissibility omitted by the terse formulation.
Prescribing exterior sides edge by edge covers boundary contacts without requiring one exterior
face to have conflicting colors.
Four cyclically ordered distinct admissible tips specify the complementary crossing arcs;
this excludes an arc junction lying between two differently colored interior faces.

Source: S. Smirnov, *Critical percolation in the plane: conformal invariance, Cardy's formula,
scaling limits*, C. R. Acad. Sci. Paris Sér. I Math. 333 (2001), 239–244,
https://doi.org/10.1016/S0764-4442(01)01991-7.

Source: W. Werner, *Lectures on two-dimensional critical percolation*, IAS/Park City Math. Ser. 16,
AMS (2009), §1.2, https://doi.org/10.1090/pcms/016. -/
public theorem_wanted criticalSitePercolation_exploration :
    iIndepFun (fun s ω => ω s) criticalLaw ∧
    (∀ (s : Site) (b : Bool), criticalLaw {ω | ω s = b} = (1 / 2 : ℝ≥0∞)) ∧
    Measure.map swapColors criticalLaw = criticalLaw ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (F : Finset Site) (n : ℕ)
      (c : Fin (n + 3) → HoneycombVertex), ValidDomain δ F n c →
      (∀ i j k : Fin (n + 3), 0 < i.val → i.val < j.val → j.val < k.val →
        AdmissibleMark F (c 0) → AdmissibleMark F (c i) →
        AdmissibleMark F (c j) → AdmissibleMark F (c k) →
        ∀ ω : StatMech.ConfigSpace Site,
          Crossing δ F n c 0 i.val j.val k.val true ω ↔
          ¬ Crossing δ F n c i.val j.val k.val (n + 3) false ω) ∧
      (∀ k : Fin (n + 3), k ≠ 0 → AdmissibleMark F (c 0) →
        AdmissibleMark F (c k) → ∀ ω : StatMech.ConfigSpace Site,
        ∃! γ : List HoneycombVertex, IsExploration δ F n c k ω γ))

end MathlibExt.Probability.CriticalSitePercolationExplorationWanted
