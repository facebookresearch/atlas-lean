/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.LineArrangement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Line arrangement tests

The empty arrangement has exactly one face. A single vertical line is an entire edge and bounds
an open half-plane face. Crossing axes have just the origin as a vertex, and removing that vertex
leaves an open ray on either side of it along each axis. The axes are simple; a parallel pair and
three lines through the origin are not.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Set

local notation "Plane" => ℝ × ℝ

private def lineAt (p v : Plane) (hv : v ≠ 0) : AffineLine :=
  ⟨AffineSubspace.mk' p (Submodule.span ℝ {v}),
    AffineSubspace.mk'_nonempty _ _,
    by rw [AffineSubspace.direction_mk', finrank_span_singleton hv]⟩

private def vertical (c : ℝ) : AffineLine :=
  lineAt (c, 0) (0, 1) (by simp)

private def horizontal : AffineLine :=
  lineAt 0 (1, 0) (by simp)

private def diagonal : AffineLine :=
  lineAt 0 (1, 1) (by simp)

private theorem mem_lineAt (p v q : Plane) (hv : v ≠ 0) :
    q ∈ (lineAt p v hv).val ↔ ∃ a : ℝ, a • v = q - p := by
  change q ∈ AffineSubspace.mk' p (Submodule.span ℝ {v}) ↔ _
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]

private theorem direction_lineAt (p v : Plane) (hv : v ≠ 0) :
    (lineAt p v hv).val.direction = Submodule.span ℝ {v} :=
  AffineSubspace.direction_mk' _ _

private theorem mem_vertical (c : ℝ) (p : Plane) : p ∈ (vertical c).val ↔ p.1 = c := by
  rw [vertical, mem_lineAt]
  constructor
  · rintro ⟨a, ha⟩
    have hx : a * 0 = p.1 - c := congrArg Prod.fst ha
    simpa [sub_eq_zero] using hx.symm
  · intro hx
    refine ⟨p.2, Prod.ext ?_ ?_⟩
    · change p.2 * 0 = p.1 - c
      simp [hx]
    · change p.2 * 1 = p.2 - 0
      simp

private theorem mem_horizontal (p : Plane) : p ∈ horizontal.val ↔ p.2 = 0 := by
  rw [horizontal, mem_lineAt, sub_zero]
  constructor
  · rintro ⟨a, ha⟩
    have hy : a * 0 = p.2 := congrArg Prod.snd ha
    simpa using hy.symm
  · intro hy
    refine ⟨p.1, Prod.ext ?_ ?_⟩
    · change p.1 * 1 = p.1
      simp
    · change p.1 * 0 = p.2
      simp [hy]

private theorem mem_diagonal (p : Plane) : p ∈ diagonal.val ↔ p.1 = p.2 := by
  rw [diagonal, mem_lineAt, sub_zero]
  constructor
  · rintro ⟨a, ha⟩
    have hx : a * 1 = p.1 := congrArg Prod.fst ha
    have hy : a * 1 = p.2 := congrArg Prod.snd ha
    exact hx.symm.trans hy
  · intro h
    refine ⟨p.1, Prod.ext ?_ ?_⟩
    · change p.1 * 1 = p.1
      simp
    · change p.1 * 1 = p.2
      simpa using h

private theorem axes_ne : vertical 0 ≠ horizontal := by
  intro h
  have hv := (mem_vertical 0 (0, 1)).2 rfl
  rw [h, mem_horizontal] at hv
  norm_num at hv

private theorem vertical_ne_diagonal : vertical 0 ≠ diagonal := by
  intro h
  have hv := (mem_vertical 0 (0, 1)).2 rfl
  rw [h, mem_diagonal] at hv
  norm_num at hv

private theorem horizontal_ne_diagonal : horizontal ≠ diagonal := by
  intro h
  have hh := (mem_horizontal (1, 0)).2 rfl
  rw [h, mem_diagonal] at hh
  norm_num at hh

private theorem vertical_zero_ne_one : vertical 0 ≠ vertical 1 := by
  intro h
  have hv := (mem_vertical 0 0).2 rfl
  rw [h, mem_vertical] at hv
  norm_num at hv

private def emptyArrangement : LineArrangement := ⟨∅⟩
private def single : LineArrangement := ⟨{vertical 0}⟩
private noncomputable def axes : LineArrangement := by classical exact ⟨{vertical 0, horizontal}⟩
private noncomputable def parallelPair : LineArrangement := by
  classical exact ⟨{vertical 0, vertical 1}⟩
private noncomputable def concurrent : LineArrangement := by
  classical exact ⟨{vertical 0, horizontal, diagonal}⟩

example : emptyArrangement.vertices = ∅ := by
  ext p
  simp [LineArrangement.mem_vertices_iff, emptyArrangement]

example : emptyArrangement.edges = ∅ := by
  ext e
  simp [LineArrangement.mem_edges_iff, emptyArrangement]

example : emptyArrangement.faces = {univ} := by
  ext f
  simp only [emptyArrangement, LineArrangement.mem_faces_iff, Finset.notMem_empty, iUnion_false,
    iUnion_empty, compl_empty, mem_univ, true_and, mem_singleton_iff]
  simp_rw [isPreconnected_univ.connectedComponentIn (mem_univ _)]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

example : emptyArrangement.IsSimple where
  noParallel := by simp [emptyArrangement, Set.Pairwise]
  noTriple := by simp [emptyArrangement]

private theorem single_vertices : single.vertices = ∅ := by
  ext p
  simp [LineArrangement.mem_vertices_iff, single]

example : single.IsSimple where
  noParallel := by simp [single, Set.Pairwise]
  noTriple := by
    intro ℓ m n hℓ hm _ hne
    have hl : ℓ = vertical 0 := Finset.mem_singleton.mp hℓ
    have hk : m = vertical 0 := Finset.mem_singleton.mp hm
    exact (hne (hl.trans hk.symm)).elim

example : single.edges = {((vertical 0).val : Set Plane)} := by
  have hv : ((vertical 0).val : Set Plane) = {0} ×ˢ (univ : Set ℝ) := by
    ext p
    simp [mem_vertical]
  have hc : IsPreconnected ((vertical 0).val : Set Plane) := by
    rw [hv]
    exact isPreconnected_singleton.prod isPreconnected_univ
  ext e
  rw [single.mem_edges_iff, single_vertices]
  simp only [single, Finset.mem_singleton, exists_eq_left, sdiff_empty, mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hc.connectedComponentIn hp
  · rintro rfl
    have hp : (0 : Plane) ∈ (vertical 0).val := (mem_vertical 0 0).2 rfl
    exact ⟨0, hp, hc.connectedComponentIn hp⟩

private theorem component_stays_positive {s : Set Plane} {coord : Plane → ℝ} {p : Plane}
    (hcoord : Continuous coord) (hnz : ∀ q ∈ s, coord q ≠ 0) (hp : p ∈ s) (hpos : 0 < coord p) :
    connectedComponentIn s p ⊆ coord ⁻¹' Ioi 0 := by
  intro q hq
  change 0 < coord q
  by_contra! hq'
  have hzero : (0 : ℝ) ∈ coord '' connectedComponentIn s p :=
    isPreconnected_connectedComponentIn.intermediate_value hq (mem_connectedComponentIn hp)
      hcoord.continuousOn ⟨hq', hpos.le⟩
  obtain ⟨z, hz, h⟩ := hzero
  exact hnz z (connectedComponentIn_subset s p hz) h

-- The entire positive half-plane is a face, not just a subset of one.
example : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ single.faces := by
  have hs : (⋃ ℓ ∈ single.lines, (ℓ.val : Set Plane))ᶜ = {p | p.1 ≠ 0} := by
    ext p
    simp [single, mem_vertical]
  rw [single.mem_faces_iff, hs]
  have hp : (1, 0) ∈ ({p : Plane | p.1 ≠ 0} : Set Plane) := by norm_num
  refine ⟨(1, 0), hp, subset_antisymm ?_ ?_⟩
  · have h := component_stays_positive continuous_fst (fun _ h => h) hp (by norm_num)
    simpa only [Set.preimage, Set.mem_Ioi, Set.prod_univ] using h
  · apply (isPreconnected_Ioi.prod isPreconnected_univ).subset_connectedComponentIn
    · norm_num
    · intro p hp'
      exact ne_of_gt hp'.1

private theorem vertices_pair [DecidableEq AffineLine] {ℓ m : AffineLine} (hne : ℓ ≠ m) :
    (LineArrangement.mk {ℓ, m}).vertices = (ℓ.val : Set Plane) ∩ m.val := by
  ext p
  simp only [LineArrangement.mem_vertices_iff, Finset.mem_insert, Finset.mem_singleton, mem_inter_iff]
  constructor
  · rintro ⟨l, rfl | rfl, k, rfl | rfl, hlk, hp, hq⟩
    · exact (hlk rfl).elim
    · exact ⟨hp, hq⟩
    · exact ⟨hq, hp⟩
    · exact (hlk rfl).elim
  · rintro ⟨hp, hq⟩
    exact ⟨ℓ, Or.inl rfl, m, Or.inr rfl, hne, hp, hq⟩

private theorem axes_vertices : axes.vertices = {0} := by
  classical
  rw [axes, vertices_pair axes_ne]
  ext p
  simp [mem_vertical, mem_horizontal, Prod.ext_iff]

example : axes.IsSimple := by
  have hnp : ¬ (vertical 0).val.Parallel horizontal.val := by
    intro h
    have hv : (0, 1) ∈ (vertical 0).val.direction := by
      rw [vertical, direction_lineAt]
      exact Submodule.mem_span_singleton_self _
    rw [h.direction_eq, horizontal, direction_lineAt, Submodule.mem_span_singleton] at hv
    obtain ⟨a, ha⟩ := hv
    have hy : a * 0 = 1 := congrArg Prod.snd ha
    norm_num at hy
  constructor
  · intro ℓ hℓ m hm hne hp
    simp only [Finset.mem_coe, axes, Finset.mem_insert, Finset.mem_singleton] at hℓ hm
    rcases hℓ with rfl | rfl <;> rcases hm with rfl | rfl
    · exact hne rfl
    · exact hnp hp
    · exact hnp hp.symm
    · exact hne rfl
  · intro ℓ m n hℓ hm hn hℓm hℓn hmn
    simp only [axes, Finset.mem_insert, Finset.mem_singleton] at hℓ hm hn
    rcases hℓ with rfl | rfl <;> rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
      first | exact (hℓm rfl).elim | exact (hℓn rfl).elim | exact (hmn rfl).elim

-- The upper vertical ray stops at the origin, which is a vertex rather than part of an edge.
example : ({0} : Set ℝ) ×ˢ Ioi 0 ∈ axes.edges := by
  have hs : ((vertical 0).val : Set Plane) \ axes.vertices = ({0} : Set ℝ) ×ˢ {y | y ≠ 0} := by
    rw [axes_vertices]
    ext p
    simp [mem_vertical, Prod.ext_iff, and_congr_right_iff]
    exact Or.inl
  apply axes.mem_edges_iff.mpr
  refine ⟨vertical 0, by simp [axes], (0, 1), ?_, ?_⟩
  · rw [hs]
    norm_num
  · rw [hs]
    have hp : ((0, 1) : Plane) ∈ ({0} : Set ℝ) ×ˢ {y | y ≠ 0} := by norm_num
    have hpos := component_stays_positive (s := ({0} : Set ℝ) ×ˢ {y | y ≠ 0})
      continuous_snd (fun _ h => h.2) hp (by norm_num)
    refine subset_antisymm (fun q hq => ?_) ?_
    · exact ⟨(connectedComponentIn_subset _ _ hq).1, hpos hq⟩
    · apply (isPreconnected_singleton.prod isPreconnected_Ioi).subset_connectedComponentIn
      · norm_num
      · intro p hp'
        exact ⟨hp'.1, ne_of_gt hp'.2⟩

example : parallelPair.vertices = ∅ := by
  classical
  rw [parallelPair, vertices_pair vertical_zero_ne_one]
  ext p
  simp only [mem_inter_iff, AffineSubspace.mem_coe, mem_vertical, mem_empty_iff_false, iff_false]
  rintro ⟨h0, h1⟩
  have : (0 : ℝ) = 1 := h0.symm.trans h1
  norm_num at this

example : ¬ parallelPair.IsSimple := by
  intro h
  apply h.noParallel (by simp [parallelPair]) (by simp [parallelPair]) vertical_zero_ne_one
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨by simp [vertical, direction_lineAt], ?_⟩
  have h0 := (AffineSubspace.nonempty_iff_ne_bot _).mp (vertical 0).property.1
  have h1 := (AffineSubspace.nonempty_iff_ne_bot _).mp (vertical 1).property.1
  simp [h0, h1]

example : (0 : Plane) ∈ concurrent.vertices := by
  exact concurrent.mem_vertices_iff.mpr
    ⟨vertical 0, by simp [concurrent], horizontal, by simp [concurrent], axes_ne,
      (mem_vertical 0 0).2 rfl, (mem_horizontal 0).2 rfl⟩

example : ¬ concurrent.IsSimple := by
  intro h
  exact h.noTriple (by simp [concurrent]) (by simp [concurrent]) (by simp [concurrent])
    axes_ne vertical_ne_diagonal horizontal_ne_diagonal
    ⟨0, (mem_vertical 0 0).2 rfl, (mem_horizontal 0).2 rfl, (mem_diagonal 0).2 rfl⟩

-- A client uses the membership API to show any certified edge avoids all vertices.
example (A : LineArrangement) {e : Set Plane} (he : e ∈ A.edges) : Disjoint e A.vertices := by
  obtain ⟨ℓ, _, p, _, rfl⟩ := A.mem_edges_iff.mp he
  exact disjoint_sdiff_left.mono_left (connectedComponentIn_subset ((ℓ.val : Set Plane) \ A.vertices) p)

end Cslib.Algorithms.Lean.Geometry
