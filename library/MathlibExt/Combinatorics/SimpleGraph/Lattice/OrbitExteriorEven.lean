/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitLoopBridge

/-!
# Sites outside a boundary orbit loop have even ray count

The parity of the ray count of a closed walk is constant along lattice paths avoiding it, and it is
even at sites left of the whole walk. Hence a site joined to such a far site by a path avoiding the
face loop of a boundary orbit is outside the loop.

The face loop of a boundary orbit of `K` crosses only boundary edges of `K`, so the parity is also
constant along lattice paths that cross no boundary edge of `K`. If every site outside `K` is joined
to a far site by such a path, the complement of `K` lies outside the loop. Here the path may meet
the vertices of the loop: a vertex stands for the unit face whose lower left corner it is, and some
sites outside `K` are such corners.

## Main results

* `StatMech.Lattice.oee_rayParity_const_along_walk`: ray parity is constant along paths avoiding the
  loop.
* `StatMech.Lattice.oee_farLeft_even`: sites left of the loop have even ray count.
* `StatMech.Lattice.oee_exterior_even`: sites joined to a far-left site avoiding the loop have even
  ray count.
* `StatMech.Lattice.oee_outsideHalf_of_exteriorEq`: if every site outside `K` is joined to a site
  left of the loop by a path crossing no boundary edge of `K`, all sites outside `K` have even ray
  count.
-/

@[expose] public section

open Set SimpleGraph

namespace StatMech

namespace Lattice

theorem oee_rayParity_const_along_walk {a : Site 2} (Vc : (hypercubicLattice 2).Walk a a)
    {x y : Site 2} (p : (hypercubicLattice 2).Walk x y)
    (hp : ∀ z ∈ p.support, z ∉ Vc.support) :
    (Even (jec_rayCount x Vc) ↔ Even (jec_rayCount y Vc)) := by
  induction p with
  | nil => exact Iff.rfl
  | @cons u v w hadj q ih =>
    have hu : u ∉ Vc.support := hp u (by simp)
    have hv : v ∉ Vc.support := hp v (by simp [SimpleGraph.Walk.support_cons])
    have htail : ∀ z ∈ q.support, z ∉ Vc.support := by
      intro z hz
      exact hp z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
    exact (jec_localConstancy Vc hadj hu hv).trans (ih htail)

theorem oee_rayCount_eq_zero_of_farLeft (K : Set (Site 2)) (hK : K.Finite) (e : Dart)
    (he : IsBoundaryDart K e) (z : Site 2)
    (hfar : ∀ p ∈ (olb_orbitLoop K hK e he).support, z 0 ≤ p 0) :
    jec_rayCount z (olb_orbitLoop K hK e he) = 0 :=
  jec_rayCount_eq_zero_of_right z (olb_orbitLoop K hK e he) hfar

theorem oee_farLeft_even (K : Set (Site 2)) (hK : K.Finite) (e : Dart)
    (he : IsBoundaryDart K e) (z : Site 2)
    (hfar : ∀ p ∈ (olb_orbitLoop K hK e he).support, z 0 ≤ p 0) :
    Even (jec_rayCount z (olb_orbitLoop K hK e he)) := by
  rw [oee_rayCount_eq_zero_of_farLeft K hK e he z hfar]
  exact Nat.even_iff.mpr rfl

theorem oee_exterior_even (K : Set (Site 2)) (hK : K.Finite) (e : Dart)
    (he : IsBoundaryDart K e) {z z0 : Site 2}
    (p : (hypercubicLattice 2).Walk z z0)
    (hp : ∀ w ∈ p.support, w ∉ (olb_orbitLoop K hK e he).support)
    (hfar : ∀ q ∈ (olb_orbitLoop K hK e he).support, z0 0 ≤ q 0) :
    Even (jec_rayCount z (olb_orbitLoop K hK e he)) := by
  have hbase : Even (jec_rayCount z0 (olb_orbitLoop K hK e he)) :=
    oee_farLeft_even K hK e he z0 hfar
  have hconst := oee_rayParity_const_along_walk (olb_orbitLoop K hK e he) p hp
  exact hconst.mpr hbase

theorem oee_outsideHalf_of_exteriorEq (K : Set (Site 2)) (hK : K.Finite) (e : Dart)
    (he : IsBoundaryDart K e)
    (hExt : ∀ z, z ∉ K → ∃ z0 : Site 2, (latticeMinusBarrier K).Reachable z z0 ∧
      ∀ q ∈ (olb_orbitLoop K hK e he).support, z0 0 ≤ q 0) :
    ∀ z, z ∉ K → Even (jec_rayCount z (olb_orbitLoop K hK e he)) := by
  intro z hz
  obtain ⟨z0, hreach, hfar⟩ := hExt z hz
  exact (jec_even_rayCount_iff_of_reachable K (dartOrbitFaceLoop K hK e he) hreach).mpr
    (oee_farLeft_even K hK e he z0 hfar)

end Lattice

end StatMech
