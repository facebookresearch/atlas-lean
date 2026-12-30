/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitAnchoredCycle
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.ExitOrbitWinds
public import Mathlib.Tactic

/-!
# Tests for `MathlibExt.Combinatorics.SimpleGraph.Lattice.ContourAnchor`

A configuration with a finite origin cluster that fails every condition on the exit contour. Its
cluster `K` consists of `(0, 0), …, (4, 0)` and the eight sites around `(5, 0)`. The first gap on
the axis is the hole `(5, 0)`, and the contour at the exit edge only goes around this hole.

* The exit index is `4`, and every dual cycle through the upper exit face stays on the four faces
  around the hole.
* `AnchoredCycleExists`, `CycleHasLeftFace` and `EnclosingContourLinksExits` fail.
* `ExitDartsSameOrbit` fails, and with it `CanonicalOrbitCycle`.
* `acc_ExitDartWinds` fails.
* The exit orbit does not at once make a full turn, have no pinched face and enclose the origin, and
  no dual cycle through the upper exit face crosses the left exit edge.
-/

@[expose] public section

open StatMech StatMech.Lattice SimpleGraph
open StatMech.Percolation (origin)

namespace MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.ContourAnchor

/-- The sites `(0, 0), …, (4, 0)` and the eight sites around `(5, 0)`. -/
def K : Finset (Site 2) :=
  {![0, 0], ![1, 0], ![2, 0], ![3, 0], ![4, 0], ![4, 1], ![5, 1], ![6, 1], ![6, 0], ![6, -1],
    ![5, -1], ![4, -1]}

/-- An edge is open when both its endpoints lie in `K`. -/
noncomputable def ω₁ : ConfigSpace (Sym2 (Site 2)) := by
  classical exact fun e => decide (∀ x ∈ e, x ∈ K)

theorem origin_eq : origin 2 = (![0, 0] : Site 2) := by funext i; fin_cases i <;> rfl

theorem step {a b c d : ℤ} (h : ![a, b] ∈ cluster 2 ω₁ (origin 2))
    (hadj : (a - c).natAbs + (b - d).natAbs = 1 := by decide)
    (hx : ![a, b] ∈ K := by decide) (hy : ![c, d] ∈ K := by decide) :
    ![c, d] ∈ cluster 2 ω₁ (origin 2) := by
  refine Reachable.trans h (Adj.reachable (G := openSubgraph 2 ω₁) ⟨?_, ?_⟩)
  · rw [hypercubicLattice_adj, Fin.sum_univ_two]; exact hadj
  · simp only [ω₁, decide_eq_true_eq]
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy

theorem cluster_eq : cluster 2 ω₁ (origin 2) = (K : Set (Site 2)) := by
  apply Set.Subset.antisymm
  · rintro y ⟨w⟩
    have hsub : ∀ {x y : Site 2}, (openSubgraph 2 ω₁).Walk x y → x ∈ K → y ∈ K := by
      intro x y w
      induction w with
      | nil => exact id
      | cons h _ ih =>
        have h2 := h.2
        simp only [ω₁, decide_eq_true_eq] at h2
        exact fun _ => ih (h2 _ (Sym2.mem_mk_right _ _))
    exact hsub w (by rw [origin_eq]; decide)
  · have h0 : (![0, 0] : Site 2) ∈ cluster 2 ω₁ (origin 2) := by
      rw [← origin_eq]; exact self_mem_cluster _ _
    have h4 : (![4, 0] : Site 2) ∈ cluster 2 ω₁ (origin 2) :=
      step (step (step (step h0 (c := 1) (d := 0)) (c := 2) (d := 0)) (c := 3) (d := 0))
    have h5 : (![4, 1] : Site 2) ∈ cluster 2 ω₁ (origin 2) := step h4
    have h6 : (![5, 1] : Site 2) ∈ cluster 2 ω₁ (origin 2) := step h5
    have h7 : (![6, 1] : Site 2) ∈ cluster 2 ω₁ (origin 2) := step h6
    have h8 : (![6, 0] : Site 2) ∈ cluster 2 ω₁ (origin 2) := step h7
    have h9 : (![6, -1] : Site 2) ∈ cluster 2 ω₁ (origin 2) := step h8
    have h10 : (![5, -1] : Site 2) ∈ cluster 2 ω₁ (origin 2) := step h9
    have h11 : (![4, -1] : Site 2) ∈ cluster 2 ω₁ (origin 2) := step h10
    intro y hy
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact step h0 | exact step (step h0 (c := 1) (d := 0)) |
        exact step (step (step h0 (c := 1) (d := 0)) (c := 2) (d := 0))

theorem hfin : (cluster 2 ω₁ (origin 2)).Finite := by rw [cluster_eq]; exact K.finite_toSet

theorem exitIndex_eq : exitIndex hfin = 4 := by
  classical
  unfold exitIndex
  rw [Nat.find_eq_iff]
  unfold exitPred
  rw [cluster_eq]
  refine ⟨by rw [Finset.mem_coe]; decide, fun j hj => ?_⟩
  rw [Finset.mem_coe, not_not]
  interval_cases j <;> decide

/-- The four faces around the hole. -/
def S : Finset (Site 2) := {![4, 0], ![5, 0], ![5, -1], ![4, -1]}

theorem start_mem : exitFaceUp hfin ∈ S := by unfold exitFaceUp; rw [exitIndex_eq]; decide

/-- `S` is closed under adjacency in the face-boundary graph of the cluster. -/
theorem S_closed {f g : Site 2} (hf : f ∈ S) (h : (faceBoundaryGraph (K : Set (Site 2))).Adj f g) :
    g ∈ S := by
  obtain ⟨hadj, hbd⟩ := h
  obtain ⟨c, d, rfl⟩ : ∃ c d : ℤ, g = ![c, d] := ⟨g 0, g 1, by ext i; fin_cases i <;> rfl⟩
  have key : ∀ a b : ℤ, f = ![a, b] → (c = a + 1 ∧ d = b) ∨ (c = a - 1 ∧ d = b) ∨
      (c = a ∧ d = b + 1) ∨ (c = a ∧ d = b - 1) := by
    rintro a b rfl
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hadj
    omega
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    rcases key _ _ rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [sharedPrimalEdge_right, sharedPrimalEdge_left, sharedPrimalEdge_top,
      sharedPrimalEdge_bottom, bdEdge_mk, Finset.mem_coe] at hbd <;>
    revert hbd <;> decide

theorem support_subset {x y : Site 2}
    (w : (faceBoundaryGraph (cluster 2 ω₁ (origin 2))).Walk x y) (hx : x ∈ S) :
    ∀ z ∈ w.support, z ∈ S := by
  induction w with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
  | cons h _ ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih (S_closed hx (by rw [← cluster_eq]; exact h)) z hz

theorem S_right {z : Site 2} (hz : z ∈ S) : 4 ≤ z 0 := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> decide

theorem not_anchoredCycleExists : ¬ AnchoredCycleExists ω₁ hfin := by
  classical
  rintro ⟨c, hc, hlen⟩
  rw [exitIndex_eq] at hlen
  have hsub : c.support.tail.toFinset ⊆ S := fun z hz =>
    support_subset c start_mem z (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
    show S.card = 4 by decide] at hcard
  omega

example : ¬ CycleHasLeftFace ω₁ hfin :=
  fun h => not_anchoredCycleExists (anchoredCycleExists_of_leftFace hfin h)

example : ¬ EnclosingContourLinksExits ω₁ hfin :=
  fun h => not_anchoredCycleExists (anchoredCycleExists_of_enclosingContourLinksExits hfin h)

example : ¬ acc_ExitDartWinds ω₁ hfin :=
  fun h => not_anchoredCycleExists (acc_anchoredCycleExists_of_exitDartWinds hfin h)

example : ¬ (TurningIsFullRevolution (cluster 2 ω₁ (origin 2)) (exitBaseSub hfin) ∧
    OrbitFaceNoPinch (cluster 2 ω₁ (origin 2)) (exitBaseSub hfin) ∧ wwc2_OriginInside ω₁ hfin) :=
  fun h => not_anchoredCycleExists
    (wwc2_anchoredCycleExists_of_turning_originInside hfin h.1 h.2.1 h.2.2)

example : ¬ ∃ c : (faceBoundaryGraph (cluster 2 ω₁ (origin 2))).Walk (exitFaceUp hfin)
    (exitFaceUp hfin), c.IsCycle ∧
      s(leftExitFaceUp (ω := ω₁) hfin, leftExitFaceDown (ω := ω₁) hfin) ∈ c.edges :=
  fun ⟨c, hc, h⟩ => not_anchoredCycleExists (anchoredCycleExists_of_leftFace hfin
    (cycleHasLeftFace_of_exitFaceUp_cycle_through_leftEdge hfin c hc h))

/-- Every dart in the orbit of the exit dart points into the hole `(5, 0)`. -/
theorem orbit_head (n : ℕ) :
    ((dartNext (cluster 2 ω₁ (origin 2)))^[n] (exitDart hfin)).head = ![5, 0] := by
  induction n with
  | zero =>
    change axisSite (exitIndex hfin + 1) = _
    rw [exitIndex_eq]; funext i; fin_cases i <;> rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set e := (dartNext (cluster 2 ω₁ (origin 2)))^[n] (exitDart hfin)
    refine (dartNext_front_head _ e ?_).1.trans ih
    rw [cluster_eq, ih, Finset.mem_coe]
    have hu := unitWt_neg_rot90Fun_dir e
    obtain ⟨a, b, hr⟩ : ∃ a b : ℤ, -rot90Fun e.dir = ![a, b] :=
      ⟨_, _, by ext i; fin_cases i <;> rfl⟩
    rw [hr] at hu ⊢
    rw [unitWt, Fin.sum_univ_two] at hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu
    have hab : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem not_exitDartsSameOrbit : ¬ ExitDartsSameOrbit ω₁ hfin := by
  rintro ⟨n, hn⟩
  have h := orbit_head n
  rw [hn] at h
  have h0 : -((leftExitIndex (ω := ω₁) hfin + 1 : ℕ) : ℤ) = 5 := congrFun h 0
  omega

example : ¬ CanonicalOrbitCycle ω₁ hfin := fun h => not_exitDartsSameOrbit h.2

end MathlibExtTest.StatMech.Combinatorics.SimpleGraph.Lattice.ContourAnchor
