/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitWinds

/-!
# Tests for `MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitWinds`

* `wwc2_leftRegion_nonempty` on the unit-cell face loop; the origin lies inside it.
* `wwc2_unitCell_primalLoop_isCycle`.
* `wwc2_originInside_of_mem_cluster`: with a full turn and no pinched face, one enclosed site of the
  cluster is enough for `acc_ExitDartWinds`.
* `wwc2_originReachesEnclosed_unitCell_false`: the reaches-enclosed property fails for the
  unit-cell loop.
* Not covered: the `p_c(ℤ²) < 1` statements need their hypotheses for every configuration.
-/

@[expose] public section

open StatMech StatMech.Lattice
open StatMech.Percolation (origin)

namespace MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.ExitOrbitWinds

example : (mpl_orbitLoop unitCell ucBase).IsCycle := wwc2_unitCell_primalLoop_isCycle

example : (jec_leftRegion (mpl_orbitLoop unitCell ucBase)).Nonempty :=
  wwc2_leftRegion_nonempty _ wwc2_unitCell_primalLoop_isCycle

example : origin 2 ∈ jec_leftRegion (mpl_orbitLoop unitCell ucBase) :=
  wwc2_unitCell_originInside

example (ω : ConfigSpace (Sym2 (Site 2))) (hfin : (cluster 2 ω (origin 2)).Finite)
    (hturn : TurningIsFullRevolution (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin))
    (hnp : OrbitFaceNoPinch (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin))
    {z₀ : Site 2} (hz₀ : z₀ ∈ cluster 2 ω (origin 2))
    (hinside : z₀ ∈
      jec_leftRegion (mpl_orbitLoop (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin))) :
    acc_ExitDartWinds ω hfin :=
  wwc2_exitDartWinds_of_turning_originInside hfin hturn hnp
    (wwc2_originInside_of_mem_cluster hfin hz₀ hinside)

example : ¬ ∀ z₀ : Site 2,
    z₀ ∈ jec_leftRegion (mpl_orbitLoop unitCell ucBase) →
    ∃ p : (hypercubicLattice 2).Walk (origin 2) z₀,
      ∀ w ∈ p.support, w ∉ (mpl_orbitLoop unitCell ucBase).support :=
  wwc2_originReachesEnclosed_unitCell_false

end MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.ExitOrbitWinds
