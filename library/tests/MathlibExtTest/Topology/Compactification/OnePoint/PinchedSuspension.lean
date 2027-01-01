/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Escape
import Mathlib.Tactic

/-!
# Marked finite points, boundary classes, and alternating escape
-/

noncomputable section
open PinchedSuspension AlgebraicTopology Topology OnePoint Filter Set Metric
open scoped unitInterval
namespace PinchedSuspensionTest
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

-- A client can supply an existing quotient whose relation is stated geometrically.
private def poles : Setoid S where
  r x y := x = y ∨ (x = southPt 2 ∨ x = northPt 2) ∧ (y = southPt 2 ∨ y = northPt 2)
  iseqv := ⟨fun _ => .inl rfl, by rintro x y (rfl | ⟨hx,hy⟩); exacts [.inl rfl,.inr ⟨hy,hx⟩],
    by rintro x y z (rfl | h) (rfl | k) <;> tauto⟩
private def pinched : Quotient poles ≃ₜ OnePoint annulus :=
  annulusHomeomorph poles fun _ _ => Iff.rfl
example : pinched ⟦southPt 2⟧ = ∞ ∧ pinched ⟦northPt 2⟧ = ∞ := annulus_infty ..
example (x : annulus) : pinched ⟦sphereSuspensionQuotientMap 1 ((polar x).1, time (polar x).2)⟧ =
    ↑x := annulus_finite poles (fun _ _ => Iff.rfl) x
example (x y : annulus) (h : x ≠ y) :
    Quotient.mk poles (sphereSuspensionQuotientMap 1 ((polar x).1, time (polar x).2)) ≠
    Quotient.mk poles (sphereSuspensionQuotientMap 1 ((polar y).1, time (polar y).2)) := by
  intro e; have he := congrArg pinched e
  exact h (OnePoint.coe_injective ((annulus_finite poles _ x).symm.trans
    (he.trans (annulus_finite poles _ y))))
example : stripHomeomorph ⟦bottom⟧ = ∞ ∧ stripHomeomorph ⟦top⟧ = ∞ := strip_infty
example (y : ℝ) : (Quotient.mk (identify bottom top) (chord (0,time (realHeight y)))) ≠
    ⟦chord (1,time (realHeight y))⟧ := by
  intro e; have eq := congrArg stripHomeomorph e
  rw [strip_finite, strip_finite, OnePoint.coe_eq_coe] at eq
  have := congrArg (fun z : strip => z.val.1) eq; norm_num [stripPoint] at this
example (x : I) (y : ℝ) : stripHomeomorph ⟦chord (x,time (realHeight y))⟧ = ↑(stripPoint x y) :=
  strip_finite x y
example (c : I) : IsClosedEmbedding (line c) := line_embedding c
example : ∃ f : C(OnePoint strip, OnePoint strip), Nonempty ((ContinuousMap.id _).HomotopyRel f
    (range (line (⟨1/2, by norm_num⟩ : I)))) ∧ range f = range (line (⟨1/2, by norm_num⟩ : I)) ∧
    ∀ u y, f (stripPoint u y) = line (⟨1/2, by norm_num⟩ : I) y := line_retract _

example {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K] (k : K) :
    cylinderHomeomorph k ⟦slice (k,0)⟧ = ∞ := cylinder_infty k
example {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K] (k x : K)
    (y : ℝ) : cylinderHomeomorph k ⟦slice (x,time (realHeight y))⟧ = ↑(x,y) := cylinder_finite ..
example (y : ℝ) : OnePoint.some ((0 : I),y) ∈ collar I 2 ↔ 2 < |y| := mem_collar ..
local instance interval_connected : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by simp⟩)

example (k : I) : pathComponentIn (collar I 2 \ {∞}) (OnePoint.some (k,3)) = branch I 2 true :=
  component I 2 (by norm_num) true ((mem_branch I 2 true k 3).mpr (by norm_num))
example (k : I) : pathComponentIn (collar I 2 \ {∞}) (OnePoint.some (k,-3)) = branch I 2 false :=
  component I 2 (by norm_num) false ((mem_branch I 2 false k (-3)).mpr (by norm_num))
example {K : Type*} [TopologicalSpace K] [PathConnectedSpace K] (R : ℝ) (h : 0 ≤ R) :
    branch K R false ≠ branch K R true := (both_components K R h).2

example (t : I) : lineDeformation (⟨1/2, by norm_num⟩ : I) (t,∞) = ∞ := deformation_infty ..
example (c s : I) (y : ℝ) : lineDeformation c (s, OnePoint.some (stripPoint c y)) =
    OnePoint.some (stripPoint c y) := by rw [deformation_finite, Icc.convexComb_eq]

-- A sequence can converge to the added point while visiting opposite strip ends alternately.
example (u : ℕ → I) : Tendsto (fun n : ℕ => OnePoint.some (stripPoint (u n) ((-1 : ℝ)^n * n)))
    atTop (𝓝 ∞) := by
  apply (strip_escape atTop _).mpr
  simpa [stripPoint, abs_mul] using (tendsto_natCast_atTop_atTop (R := ℝ))

end PinchedSuspensionTest
