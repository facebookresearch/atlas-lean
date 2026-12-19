/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.OrbitEncloses
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber

/-!
# The face walk of a simple boundary orbit is a cycle

If a sequence of vertices is periodic with period `p ≥ 3` and injective on one period, the closed
walk through it has no repeated edges or vertices. Applied to the faces along a boundary orbit, a
pinch-free orbit gives a cycle of the face-boundary graph. For the exit orbit of a finite origin
cluster, this cycle passes through the left exit face when both exit darts share the orbit, which
gives `CycleHasLeftFace`.

## Main definitions

* `StatMech.Lattice.exitBaseSub hfin`: the exit dart as a boundary dart.
* `StatMech.Lattice.exitMinFaceLoop hfin`: the face loop of one period of the exit orbit, based at
  the upper exit face.
* `StatMech.Lattice.OrbitFaceSimple ω hfin`: the exit orbit has period at least three and distinct
  faces.

## Main results

* `StatMech.Lattice.polygon_edges_nodup`: a periodic sequence injective on one period of length at
  least three has distinct consecutive pairs.
* `StatMech.Lattice.orbitFaceWalk_isCycle`: a pinch-free orbit gives a cycle of faces.
* `StatMech.Lattice.cycleHasLeftFace_of_orbitFaceSimple`: a simple exit orbit containing both exit
  darts gives `CycleHasLeftFace`.
* `StatMech.Lattice.pc_lt_one_of_orbitFaceSimple`: `p_c(ℤ²) < 1`, assuming every finite origin
  cluster has a simple exit orbit containing both exit darts.
-/

@[expose] public section

open Finset Set SimpleGraph Function List

namespace StatMech

namespace Lattice

open StatMech.Percolation (origin)

variable {ω : ConfigSpace (Sym2 (Site 2))}

/-- If `g` is periodic with period `p > 0` (`g k = g (k % p)` for all `k`) and injective on
`Set.Iio p`, then `g a = g b` implies `a % p = b % p`. -/
private theorem mod_eq_mod_of_periodic_injOn {V : Type*} {g : ℕ → V} {p : ℕ} (hp : 0 < p)
    (hper : ∀ k, g k = g (k % p)) (hinj : Set.InjOn g (Set.Iio p)) {a b : ℕ}
    (h : g a = g b) : a % p = b % p := by
  rw [hper a, hper b] at h
  exact hinj (Set.mem_Iio.mpr (Nat.mod_lt _ hp)) (Set.mem_Iio.mpr (Nat.mod_lt _ hp)) h

theorem polygon_edges_nodup {V : Type*} (g : ℕ → V) (p : ℕ) (hp : 3 ≤ p)
    (hper : ∀ k, g k = g (k % p)) (hinj : Set.InjOn g (Set.Iio p)) :
    ((List.range p).map (fun k => s(g k, g (k + 1)))).Nodup := by
  apply List.Nodup.map_on
  · intro i hi j hj h
    rw [List.mem_range] at hi hj
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h1
    · have e1 : i ≡ j + 1 [MOD p] := mod_eq_mod_of_periodic_injOn (by omega) hper hinj h1
      have e2 : i + 1 ≡ j [MOD p] := mod_eq_mod_of_periodic_injOn (by omega) hper hinj h2
      have hcycle : i + 2 ≡ i [MOD p] := (e2.add_right 1).trans e1.symm
      have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) (Nat.add_modEq_left_iff.mp hcycle)
      omega
  · exact List.nodup_range

theorem polygon_support_tail_nodup {V : Type*} (g : ℕ → V) (p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ k, g k = g (k % p)) (hinj : Set.InjOn g (Set.Iio p)) :
    (((List.range (p + 1)).map g).tail).Nodup := by
  rw [← List.map_tail]
  have htail : (List.range (p + 1)).tail = List.range' 1 p := by
    rw [List.range_succ_eq_map, List.tail_cons, List.range'_eq_map_range]
    congr 1; funext a; omega
  rw [htail]
  apply List.Nodup.map_on
  · intro a ha b hb h
    rw [List.mem_range'] at ha hb
    have key : a % p = b % p := mod_eq_mod_of_periodic_injOn (by omega) hper hinj h
    exact Nat.mod_injOn_Ico 1 p (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) key
  · exact List.nodup_range'

theorem orbitFaceWalk_edges (K : Set (Site 2)) (e : Dart) (he : IsBoundaryDart K e) (n : ℕ) :
    (dartOrbitFaceWalk K e he n).edges
      = (List.range n).map
        (fun k => s(dartFace ((dartNext K)^[k] e), dartFace ((dartNext K)^[k + 1] e))) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [dartOrbitFaceWalk, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_concat, ih,
      List.range_succ, List.map_append]
    simp only [List.concat_eq_append, List.map_cons, List.map_nil]
    rw [Function.iterate_succ_apply']

theorem orbitFaceWalk_isCycle (K : Set (Site 2)) (e : Dart) (he : IsBoundaryDart K e) (p : ℕ)
    (hp : 3 ≤ p) (hcl : (dartNext K)^[p] e = e)
    (hinj : Set.InjOn (fun k => dartFace ((dartNext K)^[k] e)) (Set.Iio p)) :
    ((dartOrbitFaceWalk K e he p).copy rfl (by rw [hcl])).IsCycle := by
  set g : ℕ → Site 2 := fun k => dartFace ((dartNext K)^[k] e) with hg
  have hper : ∀ k, g k = g (k % p) := by
    intro k
    change dartFace ((dartNext K)^[k] e) = dartFace ((dartNext K)^[k % p] e)
    rw [(Function.IsPeriodicPt.iterate_mod_apply hcl k).symm]
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_copy, orbitFaceWalk_edges]
    have hrw : (fun k => s(dartFace ((dartNext K)^[k] e), dartFace ((dartNext K)^[k + 1] e)))
        = (fun k => s(g k, g (k + 1))) := rfl
    rw [hrw]
    exact polygon_edges_nodup g p hp hper hinj
  · intro hnil
    have hlen : ((dartOrbitFaceWalk K e he p).copy rfl (by rw [hcl])).length = 0 := by
      rw [hnil]; rfl
    rw [Walk.length_copy, dartOrbitFaceWalk_length] at hlen
    omega
  · rw [Walk.support_copy, dartOrbitFaceWalk_support]
    have hrw : (fun k => dartFace ((dartNext K)^[k] e)) = g := rfl
    rw [hrw]
    exact polygon_support_tail_nodup g p (by omega) hper hinj

/-- The exit dart of a finite origin cluster, as an element of the subtype of boundary darts. -/
noncomputable def exitBaseSub (hfin : (cluster 2 ω (origin 2)).Finite) :
    {d : Dart // IsBoundaryDart (cluster 2 ω (origin 2)) d} :=
  ⟨exitDart (ω := ω) hfin, exitDart_isBoundaryDart (ω := ω) hfin⟩

theorem exit_period_closure (hfin : (cluster 2 ω (origin 2)).Finite) :
    (dartNext (cluster 2 ω (origin 2)))^[dartOrbitPeriod (cluster 2 ω (origin 2))
      (exitBaseSub (ω := ω) hfin)] (exitDart (ω := ω) hfin) = exitDart (ω := ω) hfin :=
  orbit_iterate_period_eq (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin)

/-- The closed walk of faces along one period of the exit orbit, based at the upper exit face. -/
noncomputable def exitMinFaceLoop (hfin : (cluster 2 ω (origin 2)).Finite) :
    (faceBoundaryGraph (cluster 2 ω (origin 2))).Walk
      (exitFaceUp (ω := ω) hfin) (exitFaceUp (ω := ω) hfin) :=
  ((dartOrbitFaceWalk (cluster 2 ω (origin 2)) (exitDart (ω := ω) hfin)
    (exitDart_isBoundaryDart (ω := ω) hfin)
    (dartOrbitPeriod (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin))).copy
      rfl (by rw [exit_period_closure (ω := ω) hfin])).copy
      (dartFace_exitDart (ω := ω) hfin) (dartFace_exitDart (ω := ω) hfin)

theorem exitMinFaceLoop_support (hfin : (cluster 2 ω (origin 2)).Finite) :
    (exitMinFaceLoop (ω := ω) hfin).support
      = (List.range (dartOrbitPeriod (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin) + 1)).map
        (fun k => dartFace ((dartNext (cluster 2 ω (origin 2)))^[k] (exitDart (ω := ω) hfin))) := by
  rw [exitMinFaceLoop, Walk.support_copy, Walk.support_copy, dartOrbitFaceWalk_support]

theorem exitMinFaceLoop_mem_leftFace (hfin : (cluster 2 ω (origin 2)).Finite)
    (h : ExitDartsSameOrbit ω hfin) :
    leftExitFaceDown (ω := ω) hfin ∈ (exitMinFaceLoop (ω := ω) hfin).support := by
  obtain ⟨n, hn⟩ := h
  have hcl := exit_period_closure (ω := ω) hfin
  have hppos : 0 < dartOrbitPeriod (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin) :=
    dartOrbitPeriod_pos (cluster 2 ω (origin 2)) hfin (exitBaseSub (ω := ω) hfin)
  have hface : dartFace ((dartNext (cluster 2 ω (origin 2)))^[n] (exitDart (ω := ω) hfin))
      = leftExitFaceDown (ω := ω) hfin := by rw [hn]; exact dartFace_leftExitDart (ω := ω) hfin
  have hmod := (Function.IsPeriodicPt.iterate_mod_apply (f := dartNext (cluster 2 ω (origin 2)))
    (x := exitDart (ω := ω) hfin) hcl n).symm
  rw [exitMinFaceLoop_support, List.mem_map]
  refine ⟨n % dartOrbitPeriod (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin),
    List.mem_range.mpr (by have := Nat.mod_lt n hppos; omega), ?_⟩
  rw [← hmod, hface]

/-- The exit orbit has period at least three and visits distinct faces during one period. -/
def OrbitFaceSimple (ω : ConfigSpace (Sym2 (Site 2)))
    (hfin : (cluster 2 ω (origin 2)).Finite) : Prop :=
  3 ≤ dartOrbitPeriod (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin) ∧
    Set.InjOn (fun k => dartFace ((dartNext (cluster 2 ω (origin 2)))^[k] (exitDart (ω := ω) hfin)))
      (Set.Iio (dartOrbitPeriod (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin)))

theorem exitMinFaceLoop_isCycle (hfin : (cluster 2 ω (origin 2)).Finite)
    (h : OrbitFaceSimple ω hfin) : (exitMinFaceLoop (ω := ω) hfin).IsCycle := by
  obtain ⟨hp, hinj⟩ := h
  rw [exitMinFaceLoop, Walk.isCycle_copy]
  exact orbitFaceWalk_isCycle (cluster 2 ω (origin 2)) (exitDart (ω := ω) hfin)
    (exitDart_isBoundaryDart (ω := ω) hfin)
    (dartOrbitPeriod (cluster 2 ω (origin 2)) (exitBaseSub (ω := ω) hfin)) hp
    (exit_period_closure (ω := ω) hfin) hinj

theorem cycleHasLeftFace_of_orbitFaceSimple (hfin : (cluster 2 ω (origin 2)).Finite)
    (hsimple : OrbitFaceSimple ω hfin) (hsame : ExitDartsSameOrbit ω hfin) :
    CycleHasLeftFace ω hfin :=
  ⟨exitMinFaceLoop (ω := ω) hfin, exitMinFaceLoop_isCycle (ω := ω) hfin hsimple,
    leftExitFaceDown (ω := ω) hfin, exitMinFaceLoop_mem_leftFace (ω := ω) hfin hsame,
    leftExitFaceDown_coord0_nonpos (ω := ω) hfin⟩

theorem pcAnchoredEnclosure_of_orbitFaceSimple
    (h : ∀ (ω : ConfigSpace (Sym2 (Site 2))) (hfin : (cluster 2 ω (origin 2)).Finite),
        OrbitFaceSimple ω hfin ∧ ExitDartsSameOrbit ω hfin) :
    StatMech.Percolation.PcAnchoredEnclosure :=
  pcAnchoredEnclosure_of_cycleHasLeftFace
    (fun ω hfin => cycleHasLeftFace_of_orbitFaceSimple (ω := ω) hfin (h ω hfin).1 (h ω hfin).2)

/-- `p_c(ℤ²) < 1`, under the hypothesis that for every configuration with a finite origin cluster
the exit orbit is simple (`OrbitFaceSimple`) and contains the left exit dart. The hypothesis
is not proved here. -/
theorem pc_lt_one_of_orbitFaceSimple
    (h : ∀ (ω : ConfigSpace (Sym2 (Site 2))) (hfin : (cluster 2 ω (origin 2)).Finite),
        OrbitFaceSimple ω hfin ∧ ExitDartsSameOrbit ω hfin) :
    (StatMech.Percolation.pc 2 : ℝ) < 1 := by
  have := StatMech.Percolation.pc_lt_one_of_enclosure (pcAnchoredEnclosure_of_orbitFaceSimple h)
  exact_mod_cast this

end Lattice

end StatMech
