/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.RealSqrt
import MathlibExt.Logic.AffineBetweennessStructures

/-!
# Examples of restricted affine betweenness, flats, and unary expansions

In the real plane the examples test betweenness on a horizontal segment and a right triangle,
zero-dimensional extension of a singleton, and membership in the open half-plane `x < y`.
When `a ≠ b`, the set `{a, b}` is a line in itself but not in the plane; its finite and
unrestricted unary expansion theories agree for all `a` and `b`, even when `a = b`.
-/

namespace AffineBetweennessStructuresTest

open AffineBetweenness FirstOrder MathlibExt.Logic.AffineBetweennessStructuresWanted

private abbrev geometry := affineBetweennessStructures 1
private abbrev plane : Set (Point 1) := Set.univ

private def pt (x y : ℝ) : plane := ⟨WithLp.toLp 2 ![x, y], Set.mem_univ _⟩

-- A point strictly between two others on the horizontal axis.
example : @Language.Structure.RelMap expansionLanguage plane (expansion plane ∅) 3
    ExpansionRelation.between ![pt 0 0, pt 1 0, pt 3 0] := by
  rw [geometry.between_iff]
  norm_num [pt, EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq]

-- Taking the detour through the right angle is longer than the hypotenuse.
example : ¬ @Language.Structure.RelMap expansionLanguage plane (expansion plane ∅) 3
    ExpansionRelation.between ![pt 3 0, pt 0 0, pt 0 4] := by
  rw [geometry.between_iff]
  norm_num [pt, EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq]

-- A pair forms a line in its own domain. In the full plane it is missing its midpoint.
example (a b : Point 1) (hab : a ≠ b) :
    geometry.isLine {a, b} {a, b} ∧ ¬ geometry.isLine plane {a, b} := by
  have ha : a ∈ ({a, b} : Set (Point 1)) := Set.mem_insert _ _
  have hb : b ∈ ({a, b} : Set (Point 1)) := Set.mem_insert_of_mem _ rfl
  constructor
  · exact (geometry.isLine_iff _ _).2 ⟨Set.Subset.rfl, ⟨a, ha, b, hb, hab⟩,
      collinear_pair ℝ a b, fun _ _ _ _ _ _ hu _ ↦ hu⟩
  · intro h
    obtain ⟨_, _, _, hclosed⟩ := (geometry.isLine_iff _ _).1 h
    have hm := hclosed a ha b hb hab _ (Set.mem_univ _) (Or.inl (wbtw_midpoint ℝ a b))
    simp [midpoint_eq_left_iff, midpoint_eq_right_iff, hab] at hm

-- A singleton has dimension zero and contains no lines; it extends in its own zero-flat.
example (p : Point 1) : geometry.extendsLinearly 0 {p} := by
  have noLine (L : Set (Point 1)) (hL : geometry.isLine {p} L) : False := by
    obtain ⟨hsub, htwo, _, _⟩ := (geometry.isLine_iff _ _).1 hL
    exact Set.not_nontrivial_singleton ((show L.Nontrivial from htwo).mono hsub)
  have hflat : geometry.isRegularFlat 0 {p} := (geometry.isRegularFlat_iff _ _).2
    ⟨Set.singleton_nonempty _, by simp,
      fun L hL ↦ (noLine L hL).elim, fun L _ hL ↦ (noLine L hL).elim⟩
  exact (geometry.extendsLinearly_iff _ _).2
    ⟨{p}, hflat, p, ⟨rfl, rfl⟩, 1, zero_lt_one, fun _ hu ↦ hu.1⟩

-- Use the open half-plane above the diagonal as a mark.
example (x y : ℝ) :
    @Language.Structure.RelMap expansionLanguage plane
      (expansion plane {p | (p : Point 1) 0 < (p : Point 1) 1}) 1
      ExpansionRelation.mark (fun _ ↦ pt x y) ↔ x < y :=
  geometry.mark_iff _ _ _

-- On a two-point domain every mark is finite, so restriction loses no interpretations.
example (a b : Point 1) : finiteUnaryExpansionTheory {a, b} = unaryExpansionTheory {a, b} := by
  let T : Set (Point 1) := {a, b}
  have instFiniteDomain : Finite T := ((Set.finite_singleton b).insert a).to_subtype
  refine Set.Subset.antisymm ?_ (unaryExpansionTheory_subset_finite T)
  intro φ hφ
  exact (geometry.unaryTheory_iff T φ).2 fun P ↦ (geometry.finiteTheory_iff T φ).1 hφ P P.toFinite

end AffineBetweennessStructuresTest
