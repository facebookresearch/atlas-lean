/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitFillsWinding

/-!
# The reverse boundary-edge inclusion for a winding region

For a boundary orbit of a finite set `K`, `OrbitWindingRevMatch` always holds: every boundary edge
of the winding region is a boundary edge of `K`, because the orbit loop crosses it. The winding
region lies in `K` if every site outside `K` is joined to a site weakly left of the loop by a path
that crosses no boundary edge of `K`. The file also shows why such a path must be allowed to meet
the vertices of the loop, and compares the boundary edges of `K` and of the inside of an arbitrary
closed walk.

## Main results

* `StatMech.Lattice.owr_revMatch`: `OrbitWindingRevMatch` holds for every boundary orbit.
* `StatMech.Lattice.owr_leftRegion_subset_of_exterior`: under the exterior condition above, the
  winding region lies in `K`.
* `StatMech.Lattice.owr_exists_not_exteriorHyp`: for finite nonempty `K` and the leftward dart out
  of a leftmost site of `K`, some site outside `K` is not joined to the left of the loop by any path
  avoiding the vertices of the loop.
* `StatMech.Lattice.owr_revMatch_of_inclusions`: if `K` equals the inside of a closed walk, every
  boundary edge of the inside is a boundary edge of `K`.
-/

@[expose] public section

open Set SimpleGraph Function

namespace StatMech

namespace Lattice

open StatMech.Percolation (origin)

variable {ω : ConfigSpace (Sym2 (Site 2))}

/-- For every boundary orbit of a finite set `K`, each boundary edge of the winding region is a
boundary edge of `K`: the orbit loop crosses only boundary edges of `K`, and it crosses every
boundary edge of its winding region. -/
theorem owr_revMatch (K : Set (Site 2)) (hK : K.Finite) (e : Dart) (he : IsBoundaryDart K e) :
    OrbitWindingRevMatch K hK e he :=
  fun _ _ hadj hbd => jec_bdEdge_of_leftRegion_bdEdge K (dartOrbitFaceLoop K hK e he) hadj hbd

/-- If every site outside `K` is joined to a site weakly left of the orbit loop of `e` by a lattice
path that crosses no boundary edge of `K` (and so stays outside `K`), then sites outside `K` have
even ray count, so the winding region lies in `K`. -/
theorem owr_leftRegion_subset_of_exterior (K : Set (Site 2)) (hK : K.Finite) (e : Dart)
    (he : IsBoundaryDart K e)
    (hExt : ∀ z, z ∉ K → ∃ z0 : Site 2, (latticeMinusBarrier K).Reachable z z0 ∧
      ∀ q ∈ (olb_orbitLoop K hK e he).support, z0 0 ≤ q 0) :
    jec_leftRegion (olb_orbitLoop K hK e he) ⊆ K := by
  intro z hz
  rw [jec_mem_leftRegion] at hz
  by_contra hzK
  exact hz (oee_outsideHalf_of_exteriorEq K hK e he hExt z hzK)

/-- For every finite nonempty `K` there is a boundary dart `e` such that some site outside `K` is
not joined to a site weakly left of the orbit loop of `e` by any lattice path avoiding the vertices
of the loop. Take `c ∈ K` with least first coordinate and `e` the dart from `c` to `c - (1,0)`: the
face label `dartFace e = c - (1,1)` lies outside `K` and on the orbit loop of `e`, so every path
from it meets the loop. This is why `owr_leftRegion_subset_of_exterior` only asks that the path
cross no boundary edge of `K`. -/
theorem owr_exists_not_exteriorHyp (K : Set (Site 2)) (hK : K.Finite) (hne : K.Nonempty) :
    ∃ (e : Dart) (he : IsBoundaryDart K e),
      ¬ ∀ z, z ∉ K → ∃ z0 : Site 2, ∃ p : (hypercubicLattice 2).Walk z z0,
        (∀ w ∈ p.support, w ∉ (olb_orbitLoop K hK e he).support) ∧
        (∀ q ∈ (olb_orbitLoop K hK e he).support, z0 0 ≤ q 0) := by
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image K (fun z : Site 2 => z 0) hK hne
  have hnot : ∀ z : Site 2, z 0 < c 0 → z ∉ K := fun z hz hzK =>
    absurd (hmin z hzK) (not_le.mpr hz)
  have hg : unitWt (![-1, 0] : Site 2) = 1 := by simp only [unitWt, Fin.sum_univ_two]; decide
  have he : IsBoundaryDart K (mkDart c ![-1, 0] hg) :=
    ⟨by rw [mkDart_tail]; exact hc, hnot _ (by simp)⟩
  refine ⟨mkDart c ![-1, 0] hg, he, fun hExt => ?_⟩
  have hface : dartFace (mkDart c ![-1, 0] hg) 0 = c 0 - 1 := by
    rw [dartFace_of_dir_left _ (mkDart_dir _ _ _)]; simp
  obtain ⟨z0, p, hp, -⟩ := hExt (dartFace (mkDart c ![-1, 0] hg))
    (hnot _ (by rw [hface]; omega))
  exact hp _ p.start_mem_support (olb_orbitLoop K hK _ he).start_mem_support

/-- Let `L` be the inside (odd ray count) of a closed walk `Vc`. If `L ⊆ K` and no lattice edge
joins a site of `L` to a site of `K` outside `L`, every boundary edge of `L` is a boundary edge of
`K`. -/
theorem owr_revMatch_of_subset_and_noCross (K : Set (Site 2)) {a : Site 2}
    (Vc : (hypercubicLattice 2).Walk a a)
    (hsub : jec_leftRegion Vc ⊆ K)
    (hnoCross : ∀ x y : Site 2, (hypercubicLattice 2).Adj x y →
      x ∈ jec_leftRegion Vc → y ∈ K → y ∈ jec_leftRegion Vc) :
    ∀ x y : Site 2, (hypercubicLattice 2).Adj x y →
      bdEdge (jec_leftRegion Vc) s(x, y) → bdEdge K s(x, y) := by
  intro x y hadj hbd
  rw [bdEdge_mk] at hbd ⊢
  by_cases hxL : x ∈ jec_leftRegion Vc
  · have hyL : y ∉ jec_leftRegion Vc := hbd.mp hxL
    have hxK : x ∈ K := hsub hxL
    exact ⟨fun _ hyK => hyL (hnoCross x y hadj hxL hyK), fun _ => hxK⟩
  · have hyL : y ∈ jec_leftRegion Vc := by
      by_contra hyL; exact hxL (hbd.mpr hyL)
    have hyK : y ∈ K := hsub hyL
    have hxK : x ∉ K := fun hxK => hxL (hnoCross y x hadj.symm hyL hxK)
    exact ⟨fun hxK' => absurd hxK' hxK, fun hyK' => absurd hyK hyK'⟩

/-- If `K` lies inside the closed walk `Vc`, no lattice edge joins the inside of `Vc` to a site of
`K` outside it. -/
theorem owr_noCross_of_interior (K : Set (Site 2)) {a : Site 2}
    (Vc : (hypercubicLattice 2).Walk a a) (hKsub : K ⊆ jec_leftRegion Vc) :
    ∀ x y : Site 2, (hypercubicLattice 2).Adj x y →
      x ∈ jec_leftRegion Vc → y ∈ K → y ∈ jec_leftRegion Vc :=
  fun _ _ _ _ hyK => hKsub hyK

/-- If `K` equals the inside of the closed walk `Vc`, every boundary edge of the inside is a
boundary edge of `K`. -/
theorem owr_revMatch_of_inclusions (K : Set (Site 2)) {a : Site 2}
    (Vc : (hypercubicLattice 2).Walk a a)
    (hsub : jec_leftRegion Vc ⊆ K) (hKsub : K ⊆ jec_leftRegion Vc) :
    ∀ x y : Site 2, (hypercubicLattice 2).Adj x y →
      bdEdge (jec_leftRegion Vc) s(x, y) → bdEdge K s(x, y) :=
  owr_revMatch_of_subset_and_noCross K Vc hsub (owr_noCross_of_interior K Vc hKsub)

end Lattice

end StatMech
