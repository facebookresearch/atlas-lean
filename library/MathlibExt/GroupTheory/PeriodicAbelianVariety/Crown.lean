/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Capped
import Mathlib.Tactic.Linarith

/-! # Movers at positive height in the quotient graph -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Capped

open Metric Mesh Mesh.Node QuotientGroup Subgroup

variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X]
  {M : Mesh X (Line G X)} [Preserves G M] {δ B : ℝ} {ν : G → ℕ} {N : ℕ}
  (C : Capped M ν δ B)

private theorem line_mem {x : M.Node} {g : G} {i : Line G X} (hx : tag x = some i)
    (hg : mv g x < C.data.ht (C.data.π x)) : g ∈ i.carrier := by
  rw [C.data.lift_ht] at hg
  exact (i.smul_eq C.rig g).mp (index_fixed hx hg)

/-- For a labelling in a capped quotient, a nonidentity element moving a vertex by less than
its height has infinite order upstairs and its image satisfies the labelled power relation. -/
public theorem labelled (lab : Labelling ν N) (x : M.Node) (g : G)
    (hg : mv g x < C.data.ht (C.data.π x)) (hn : g ≠ 1) :
    ¬ IsOfFinOrder g ∧ mk' C.K g ^ ν g = 1 := by
  have h : 0 < level x := by rw [← C.data.lift_ht]; exact lt_of_le_of_lt (mv_nonneg g x) hg
  obtain ⟨i, hi⟩ := (tag_iff x).mp h
  have hmem := C.line_mem hi hg
  exact ⟨i.long_mem hmem hn, by rw [i.label lab hmem hn]; exact C.relation i hmem⟩

/-- Nonidentity torsion in the acting group cannot be a high short mover. -/
public theorem freed : FreeTop G C.data.π C.data.ht B := by
  intro g x hf hn hx
  by_contra! h
  have hg := lt_of_le_of_lt h hx
  have h₀ : 0 < level x := by rw [← C.data.lift_ht]; exact lt_of_le_of_lt (mv_nonneg g x) hg
  obtain ⟨i, hi⟩ := (tag_iff x).mp h₀
  exact i.long_mem (C.line_mem hi hg) hn hf

private theorem common_top (y : C.data.Y) (hy : 0 < C.data.ht y) :
    ∃ i, ∀ a : G ⧸ C.K, mv a y < C.data.ht y → a • C.data.π (peak i) = C.data.π (peak i) := by
  obtain ⟨x, rfl⟩ := C.data.onto y
  rw [C.data.lift_ht] at hy
  obtain ⟨i, hi⟩ := (tag_iff x).mp hy
  refine ⟨i, fun a ha => ?_⟩
  obtain ⟨g, rfl, he⟩ := C.data.projection.representative x a
  have hg : mv g x < C.data.ht (C.data.π x) := he.trans_lt ha
  rw [← C.data.projection.equivariant, smul_peak, (i.smul_eq C.rig g).mpr (C.line_mem hi hg)]

/-- A quotient element moving a vertex by less than its height has finite order. -/
public theorem torsion (y : C.data.Y) (a : G ⧸ C.K) (ha : mv a y < C.data.ht y) :
    IsOfFinOrder a := by
  obtain ⟨i, hi⟩ := C.common_top y (lt_of_le_of_lt (mv_nonneg a y) ha)
  obtain ⟨g, hg, rfl⟩ := C.fixed_above i (hi a ha)
  exact C.finite_image i hg

/-- Two quotient elements moving the same vertex by less than its height commute. -/
public theorem commute (y : C.data.Y) (a b : G ⧸ C.K) (ha : mv a y < C.data.ht y)
    (hb : mv b y < C.data.ht y) : Commute a b := by
  obtain ⟨i, hi⟩ := C.common_top y (lt_of_le_of_lt (mv_nonneg a y) ha)
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (C.in_image i (hi a ha))
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (C.in_image i (hi b hb))
  rw [← hm, ← hn]
  exact ((Commute.refl _).zpow_left m).zpow_right n

private theorem lift_peak (x : M.Node) (i : Line G X) (e : C.data.π x = C.data.π (peak i)) :
    ∃ j, x = peak j := by
  obtain ⟨g, _, rfl⟩ := C.data.projection.fibre _ _ e.symm
  exact ⟨g • i, smul_peak g i⟩

private theorem low_cut (i j : Line G X) (hne : C.data.π (peak i) ≠ C.data.π (peak j)) :
    ∃ x, dist (C.data.π (peak i)) x + dist x (C.data.π (peak j)) =
      dist (C.data.π (peak i)) (C.data.π (peak j)) ∧ C.data.ht x = 0 := by
  obtain ⟨z, hz, he⟩ := C.data.projection.lift (peak i) (C.data.π (peak j))
  obtain ⟨k, rfl⟩ := C.lift_peak z j hz
  have h : i ≠ k := fun e => hne (by rwa [e])
  obtain ⟨u, hu, h₀⟩ := cross_ground (a := peak (M := M) i) (b := peak k) (by simpa [tag] using h)
  rw [← hz] at he ⊢
  exact ⟨C.data.π u, C.data.projection.image_cut he hu, (C.data.lift_ht u).trans h₀⟩

/-- Peak data for the prime torsion induction. -/
public theorem peaks : Peaks (G ⧸ C.K) C.data.ht δ B C.tops := by
  have hδ := C.hyp.nonneg
  constructor
  · rintro a _ ⟨i, rfl⟩
    obtain ⟨g, rfl⟩ := mk'_surjective C.K a
    exact ⟨g • i, by rw [← C.data.projection.equivariant, smul_peak]⟩
  · rintro _ ⟨i, rfl⟩
    rw [C.data.lift_ht, peak_level]; exact C.deep
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ h
    obtain ⟨x, e, hx⟩ := C.low_cut i j h
    exact ⟨x, e, by linarith⟩
  · intro y hy
    obtain ⟨i, hi⟩ := C.common_top y (by linarith)
    exact ⟨_, ⟨i, rfl⟩, fun a ha => hi a (ha.trans_lt hy)⟩
  · rintro a _ ⟨i, rfl⟩ hn he
    rw [C.size i hn he]; exact C.labels _
  · rintro a b _ ⟨i, rfl⟩ hn ha hb
    exact C.cyclic i hn ha hb

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Capped
