/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PetalWalk
public import MathlibExt.GraphTheory.RamseyInducedSizes.GraphSwitchSpan
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Geometry of the inner switching walk

A path through two groups of disjoint petals yields a path of vertex sets. Sums of petal degrees
are additive on these unions. This provides both the common-remainder bound for switches and the
balance statistic for an entire augmentation.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Degree sum of the union of pairwise disjoint petals into `D`. -/
public theorem entries_petal_union {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (F : Finset (Finset V)) (D : Finset V)
    (hd : (F : Set (Finset V)).Pairwise Disjoint) :
    entries G.Adj (F.biUnion id) D = ∑ x ∈ F, entries G.Adj x D := by
  simp only [entries_eq_sum, sum_biUnion (t := id) hd, id_eq]

/-- The disjoint reservoir, background, matching, low and high switching groups, and final
candidates selected before the half sample. All three petal subfamilies lie in the matching;
the candidates meet neither switching group. -/
public structure InnerFrame (n : ℕ) where
  /-- Fixed background vertices. -/
  W : Finset (Fin n)
  /-- Full reservoir before deletion. -/
  U : Finset (Fin n)
  /-- First reservoir sample. -/
  R : Finset (Fin n)
  /-- Original matching of petals. -/
  M : Finset (Finset (Fin n))
  /-- Low group. -/
  L : Finset (Finset (Fin n))
  /-- High group. -/
  H : Finset (Finset (Fin n))
  /-- Candidates for the last petal. -/
  Y : Finset (Finset (Fin n))
  /-- Number of switches. -/
  s : ℕ
  /-- The path from the high group to the low group. -/
  path : PetalWalk L H s
  /-- The first sample is inside the reservoir. -/
  sample_sub : R ⊆ U
  /-- Outside vertices and reservoir vertices are disjoint. -/
  reservoir_disjoint : Disjoint W U
  /-- The matching is pairwise vertex-disjoint. -/
  matching : (M : Set (Finset (Fin n))).Pairwise Disjoint
  /-- Every matching petal lies outside the background and reservoir. -/
  outside : ∀ x ∈ M, Disjoint x (W ∪ U)
  /-- All participating petals come from the original matching. -/
  active_sub : L ∪ H ∪ Y ⊆ M
  /-- A candidate is never one of the switching petals. -/
  fresh : Disjoint Y (L ∪ H)

namespace InnerFrame

variable {n : ℕ} (F : InnerFrame n)

/-- The petals used by the first-stage choices. -/
@[expose] public def active := F.L ∪ F.H ∪ F.Y

/-- The vertex set of the current switching petals. -/
@[expose] public def V (i : ℕ) := (F.path.chosen i).biUnion id

/-- The vertex set of the unchanged petals in one replacement. -/
@[expose] public def C (i : ℕ) := (F.path.kept i).biUnion id

/-- The induced vertex set before adding the last petal, with reservoir subset `D` removed. -/
@[expose] public def base (D : Finset (Fin n)) (i : ℕ) := F.W ∪ (F.U \ D) ∪ F.V i

/-- The current petals are active at every path index. -/
public theorem chosen_sub {i : ℕ} (hi : i ≤ F.s) : F.path.chosen i ⊆ F.active :=
  (F.path.state i hi).1.trans subset_union_left

/-- The retained petals form a subfamily of the current family. -/
public theorem kept_sub {i : ℕ} (hi : i < F.s) : F.path.kept i ⊆ F.path.chosen i := by
  rw [(F.path.step i hi).2.2.2.2.1]
  exact subset_insert ..

/-- With active petal size at most `k`, each valid switching state has at most `s k` vertices. -/
public theorem state_card_le {k i : ℕ} (hi : i ≤ F.s) (hk : ∀ x ∈ F.active, x.card ≤ k) :
    (F.V i).card ≤ F.s * k := by
  have h := petal_union_card_le (F.path.chosen i) k (fun x hx => hk x (F.chosen_sub hi hx))
  rwa [(F.path.state i hi).2] at h

/-- An active petal outside a subfamily `T` is disjoint from its union. -/
public theorem disjoint_union_of_notMem {x : Finset (Fin n)} (hx : x ∈ F.active)
    {T : Finset (Finset (Fin n))} (hT : T ⊆ F.active) (hn : x ∉ T) : Disjoint x (T.biUnion id) := by
  apply (disjoint_biUnion_right ..).mpr
  intro y hy
  exact F.matching (F.active_sub hx) (F.active_sub (hT hy)) (fun h => hn (h ▸ hy))

/-- The union of any active subfamily is disjoint from the background and reservoir. -/
public theorem union_outside {T : Finset (Finset (Fin n))} (hT : T ⊆ F.active) :
    Disjoint (T.biUnion id) (F.W ∪ F.U) :=
  (disjoint_biUnion_left ..).mpr fun x hx => F.outside x (F.active_sub (hT hx))

/-- The disjoint common remainder, entering and departing petals give each edge-count switch
of the path in vertex-set form. -/
public theorem step_geometry {i : ℕ} (hi : i < F.s) :
    Disjoint F.W (F.C i) ∧ Disjoint F.U (F.C i) ∧
    Disjoint (F.path.enter i) (F.W ∪ F.U ∪ F.C i) ∧ Disjoint (F.path.leave i) (F.W ∪ F.U ∪ F.C i) ∧
    F.V i = F.C i ∪ F.path.leave i ∧ F.V (i + 1) = F.C i ∪ F.path.enter i := by
  obtain ⟨hx,hy,hxc,hyc,h1,h2⟩ := F.path.step i hi
  have hT := (F.kept_sub hi).trans (F.chosen_sub hi.le)
  have hout := (F.union_outside hT).symm
  have hd (x : Finset (Fin n)) (h : x ∈ F.active) (hn : x ∉ F.path.kept i) :
      Disjoint x (F.W ∪ F.U ∪ F.C i) := disjoint_union_right.mpr
    ⟨F.outside x (F.active_sub h), F.disjoint_union_of_notMem h hT hn⟩
  refine ⟨hout.mono_left subset_union_left, hout.mono_left subset_union_right,
    hd _ (mem_union_left _ (mem_union_left _ hx)) hxc,
    hd _ (mem_union_left _ (mem_union_right _ hy)) hyc, ?_, ?_⟩
  · simp only [V, C, h1, biUnion_insert, id_eq, union_comm (F.path.leave i)]
  · simp only [V, C, h2, biUnion_insert, id_eq, union_comm (F.path.enter i)]

/-- Each final candidate is outside the base vertex set. -/
public theorem candidate_fresh (D : Finset (Fin n)) {i : ℕ} (hi : i ≤ F.s) {x : Finset (Fin n)}
    (hx : x ∈ F.Y) : Disjoint (F.base D i) x := by
  have hxa : x ∈ F.active := mem_union_right _ hx
  have h := F.disjoint_union_of_notMem hxa (F.chosen_sub hi)
    (fun ht => disjoint_left.mp F.fresh hx ((F.path.state i hi).1 ht))
  exact (disjoint_union_right.mpr ⟨(F.outside x (F.active_sub hxa)).mono_right
    (union_subset_union Subset.rfl sdiff_subset), h⟩).symm

end InnerFrame

end MathlibExt.GraphTheory.RamseyInducedSizes
