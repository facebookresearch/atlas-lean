/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Closed isometric embeddings into real normed spaces

We use the finite-set distance coordinates of F. Paulin, *Topologie, analyse et calcul
différentiel*, §1.3, Exercise E.5, p. 17. The target is the algebraic span of the coordinate maps,
not the whole space of bounded functions.
-/

noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace Metric

universe u

variable {X : Type u} [MetricSpace X]

-- This discrete topology is only on the coordinate index type, not on `X`.
private def FiniteCoordinate (X : Type u) := {A : Finset X // A.Nonempty}

local instance : TopologicalSpace (FiniteCoordinate X) := ⊥
local instance : DiscreteTopology (FiniteCoordinate X) := ⟨rfl⟩

private theorem abs_infDist_sub_infDist_le (x y : X) (A : Set X) :
    |infDist x A - infDist y A| ≤ dist x y := by
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 ?_, sub_le_iff_le_add.2 ?_⟩
  · rw [add_comm]
    exact infDist_le_infDist_add_dist
  · rw [add_comm, dist_comm x y]
    exact infDist_le_infDist_add_dist

private def coordinateMap (o x : X) : FiniteCoordinate X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete
    (fun A ↦ infDist x (↑A.val : Set X) - infDist o (↑A.val : Set X))
    (dist x o + dist x o) fun A B ↦ by
      let a := infDist x (↑A.val : Set X) - infDist o (↑A.val : Set X)
      let b := infDist x (↑B.val : Set X) - infDist o (↑B.val : Set X)
      calc
        dist a b ≤ dist a 0 + dist 0 b := dist_triangle _ _ _
        _ ≤ dist x o + dist x o := by
          rw [Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg]
          exact add_le_add (abs_infDist_sub_infDist_le x o _) (abs_infDist_sub_infDist_le x o _)

private theorem coordinateMap_apply (o x : X) (A : FiniteCoordinate X) :
    coordinateMap o x A = infDist x (↑A.val : Set X) - infDist o (↑A.val : Set X) := rfl

private theorem isometry_coordinateMap (o : X) : Isometry (coordinateMap o) := by
  classical
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun A ↦ ?_
    simpa only [coordinateMap_apply, Real.dist_eq, sub_sub_sub_cancel_right] using
      abs_infDist_sub_infDist_le x y (↑A.val : Set X)
  · let A : FiniteCoordinate X := ⟨{y}, Finset.singleton_nonempty y⟩
    have hA (z : X) : coordinateMap o z A = dist z y - dist o y := by
      rw [coordinateMap_apply]
      change infDist z ((↑({y} : Finset X)) : Set X) -
        infDist o ((↑({y} : Finset X)) : Set X) = _
      rw [Finset.coe_singleton, infDist_singleton, infDist_singleton]
    simpa only [hA, Real.dist_eq, sub_sub_sub_cancel_right, dist_self, sub_zero,
      abs_of_nonneg dist_nonneg] using
      BoundedContinuousFunction.dist_coe_le_dist (f := coordinateMap o x) (g := coordinateMap o y) A

-- For an element of the span, a finite set of generator indices suffices to force vanishing.
private theorem exists_vanishing_coordinate (o : X) {g : FiniteCoordinate X →ᵇ ℝ}
    (hg : g ∈ Submodule.span ℝ (range (coordinateMap o))) :
    ∃ S : Finset X, o ∈ S ∧ ∀ A : FiniteCoordinate X, S ⊆ A.val → g A = 0 := by
  classical
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    refine ⟨{x, o}, by simp, fun A hA ↦ ?_⟩
    rw [coordinateMap_apply, infDist_zero_of_mem (Finset.mem_coe.2 (hA (by simp))),
      infDist_zero_of_mem (Finset.mem_coe.2 (hA (by simp))), sub_zero]
  | zero => exact ⟨{o}, by simp, fun A _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨S, hoS, hS⟩ := hf
    obtain ⟨T, _, hT⟩ := hg
    refine ⟨S ∪ T, Finset.subset_union_left hoS, fun A hA ↦ ?_⟩
    rw [add_apply, hS A (Finset.subset_union_left.trans hA),
      hT A (Finset.subset_union_right.trans hA), add_zero]
  | smul c f _ hf =>
    obtain ⟨S, hoS, hS⟩ := hf
    exact ⟨S, hoS, fun A hA ↦ by rw [smul_apply, hS A hA, smul_zero]⟩

/-- The Arens–Eells metric embedding theorem: every metric space admits an isometry into a real
normed vector space whose range is closed in that space. Neither the source nor the target is
required to be complete. See R. Arens and J. Eells, Jr., *On embedding uniform and topological
spaces*, Pacific J. Math. 6 (1956), p. 397. -/
public theorem exists_closed_isometric_embedding (X : Type u) [MetricSpace X] :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (f : X → V),
      Isometry f ∧ IsClosed (range f) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · let f : X → PUnit.{u + 1} := fun x ↦ isEmptyElim x
    refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, f, fun x _ ↦ isEmptyElim x, ?_⟩
    rw [range_eq_empty]
    exact isClosed_empty
  obtain ⟨o⟩ := hX
  let V := Submodule.span ℝ (range (coordinateMap o))
  let f : X → V := fun x ↦ ⟨coordinateMap o x, Submodule.subset_span (mem_range_self x)⟩
  have hf : Isometry f := Isometry.of_dist_eq fun x y ↦ (isometry_coordinateMap o).dist_eq x y
  refine ⟨V, inferInstance, inferInstance, f, hf, isOpen_compl_iff.1 (Metric.isOpen_iff.2 ?_)⟩
  intro g hg
  obtain ⟨S, hoS, hS⟩ := exists_vanishing_coordinate o g.property
  have hSne : S.Nonempty := ⟨o, hoS⟩
  let A : FiniteCoordinate X := ⟨S, hSne⟩
  have hgA : g.val A = 0 := hS A (fun _ ha ↦ ha)
  -- Outside the range, the minimum distance to the images of points of `S` is positive.
  obtain ⟨s, _, hsmin⟩ := S.exists_min_image (fun t ↦ dist g (f t)) hSne
  have hspos : 0 < dist g (f s) := dist_pos.2 fun h ↦ hg ⟨s, h.symm⟩
  refine ⟨dist g (f s) / 2, half_pos hspos, ?_⟩
  intro y hy
  change y ∉ range f
  rintro ⟨x, rfl⟩
  have hx : dist g (f x) < dist g (f s) / 2 := by
    simpa only [Metric.mem_ball, dist_comm] using hy
  obtain ⟨t, ht, htnear⟩ := S.finite_toSet.isCompact.exists_infDist_eq_dist
    (Finset.coe_nonempty.2 hSne) x
  -- At coordinate `S`, `g` vanishes and `f x` equals the distance to the nearest `t` in `S`.
  have hfxA : coordinateMap o x A = dist x t := by
    rw [coordinateMap_apply, infDist_zero_of_mem (x := o) (Finset.mem_coe.2 hoS), sub_zero]
    exact htnear
  have hxt : dist x t ≤ dist g (f x) := by
    change dist x t ≤ dist g.val (coordinateMap o x)
    simpa only [hgA, hfxA, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using
      BoundedContinuousFunction.dist_coe_le_dist (f := g.val) (g := coordinateMap o x) A
  have hle : dist g (f s) ≤ dist g (f x) + dist g (f x) := calc
    dist g (f s) ≤ dist g (f t) := hsmin t (Finset.mem_coe.1 ht)
    _ ≤ dist g (f x) + dist (f x) (f t) := dist_triangle _ _ _
    _ ≤ dist g (f x) + dist g (f x) := by rw [hf.dist_eq]; exact add_le_add_right hxt _
  exact (not_lt_of_ge hle) (by simpa only [add_halves] using add_lt_add hx hx)

end Metric
