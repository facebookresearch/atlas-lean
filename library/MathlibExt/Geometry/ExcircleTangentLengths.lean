/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths


public section

/-!
# Tangent lengths of a triangle's excircle

The excircle opposite a vertex touches the opposite side between its endpoints, splitting it
into segments of lengths the semiperimeter minus the adjacent side lengths; the two outer
tangent segments from the opposite vertex both have length the semiperimeter. The statement
uses the existing exspheres and their touchpoints for a triangle in a two-dimensional real
Euclidean affine space, and includes the symmetry with the incircle touchpoint on the same side.

## Main results

* `Affine.Triangle.excircle_tangent_lengths` gives the splitting lengths, outer tangent lengths,
  strict orderings, and equality with the incircle tangent length for every vertex index.

## References

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56.
-/

namespace Affine.Triangle

/-- **Tangent lengths of the excircle.** In a nondegenerate triangle `t` in a two-dimensional
real Euclidean affine space, let `A`, `B`, `C` be the vertices `t.points i`, `t.points (i + 1)`,
`t.points (i + 2)` for a vertex index `i`, with side lengths `a = |BC|`, `b = |CA|`, `c = |AB|`
and semiperimeter `s = (a + b + c) / 2`. Let `E` be the touchpoint of the excircle opposite `A`
on the line `BC`, and `X`, `Y` its touchpoints on the lines `AB`, `AC`. Then `E` lies strictly
between `B` and `C`, with `|BE| = s - c` and `|CE| = s - b`; `X` lies beyond `B` on the ray from
`A` through `B` and `Y` beyond `C` on the ray from `A` through `C`, with `|AX| = |AY| = s`.
Moreover `|BE| = |CT|`, where `T` is the incircle touchpoint on `BC`: the two touchpoints are
symmetric about the midpoint of `BC`. For `i = 0` this is the excircle opposite `A`; other `i`
give the excircles opposite `B` and `C` with the letters permuted.

The singleton sign set `{i}` selects the exsphere opposite vertex `i`; the index of a
touchpoint names its opposite vertex.

Sources: Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56,
https://kskedlaya.org/geometryunbound/gu-060118.pdf; Roger A. Johnson, *Modern Geometry*,
§290, p. 184; Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411,
April 2013, §3.2.2, p. 30. -/
public theorem excircle_tangent_lengths {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P) (i : Fin 3) :
    let A := t.points i
    let B := t.points (i + 1)
    let C := t.points (i + 2)
    let E := t.touchpoint {i} i
    let X := t.touchpoint {i} (i + 2)
    let Y := t.touchpoint {i} (i + 1)
    let T := t.touchpoint ∅ i
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    Sbtw ℝ B E C ∧
    dist B E = s - c ∧
    dist C E = s - b ∧
    Sbtw ℝ X B A ∧
    Sbtw ℝ Y C A ∧
    dist A X = s ∧
    dist A Y = s ∧
    dist B E = dist C T
    := by
  intro A B C E X Y T a b c s
  have h₀₁ : i ≠ i + 1 := (by decide : ∀ j : Fin 3, j ≠ j + 1) i
  have h₀₂ : i ≠ i + 2 := (by decide : ∀ j : Fin 3, j ≠ j + 2) i
  have h₁₂ : i + 1 ≠ i + 2 := (by decide : ∀ j : Fin 3, j + 1 ≠ j + 2) i
  have hE : Sbtw ℝ B E C :=
    t.sbtw_touchpoint_singleton h₀₁.symm h₁₂ h₀₂
  have hX : Sbtw ℝ X B A :=
    t.touchpoint_singleton_sbtw h₀₂ h₀₁ h₁₂.symm
  have hY : Sbtw ℝ Y C A :=
    t.touchpoint_singleton_sbtw h₀₁ h₀₂ h₁₂
  have tangents (j k l : Fin 3) (hjk : j ≠ k) (hjl : j ≠ l) :
      dist (t.points j) (t.touchpoint {i} k) =
        dist (t.points j) (t.touchpoint {i} l) :=
    ((t.excenterExists_singleton i).isTangentAt_touchpoint k).dist_eq_of_mem_of_mem
      ((t.excenterExists_singleton i).isTangentAt_touchpoint l)
      (t.points_mem_affineSpan_faceOpposite.mpr hjk)
      (t.points_mem_affineSpan_faceOpposite.mpr hjl)
  have hBX : dist B E = dist B X := tangents (i + 1) i (i + 2) h₀₁.symm h₁₂
  have hCY : dist C E = dist C Y := tangents (i + 2) i (i + 1) h₀₂.symm h₁₂.symm
  have hAXY : dist A X = dist A Y := tangents i (i + 2) (i + 1) h₀₂ h₀₁
  have hBC : dist B E + dist C E = a := by
    simpa only [dist_comm E C] using hE.wbtw.dist_add_dist
  have hAB : c + dist B E = dist A X := by
    have h := hX.wbtw.dist_add_dist
    rw [dist_comm X B, ← hBX, dist_comm B A, dist_comm X A] at h
    dsimp only [c]
    linarith
  have hAC : b + dist C E = dist A Y := by
    have h := hY.wbtw.dist_add_dist
    rw [dist_comm Y C, ← hCY, dist_comm Y A] at h
    linarith
  have hBE : dist B E = s - c := by dsimp only [s]; linarith
  have hCE : dist C E = s - b := by dsimp only [s]; linarith
  have hAX : dist A X = s := by dsimp only [s]; linarith
  have hAY : dist A Y = s := by linarith
  have hCT : dist C T = s - c := by
    have h := t.dist_touchpoint_eq_semiperimeter_sub (i + 2) i h₀₂.symm
    rw [Fin.sum_univ_three] at h
    fin_cases i
    · exact h
    · change dist (t.points 0) (t.touchpoint ∅ 1) =
        (dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
          dist (t.points 0) (t.points 1)) / 2 - dist (t.points 1) (t.points 2) at h
      change dist (t.points 0) (t.touchpoint ∅ 1) =
        (dist (t.points 2) (t.points 0) + dist (t.points 0) (t.points 1) +
          dist (t.points 1) (t.points 2)) / 2 - dist (t.points 1) (t.points 2)
      linarith only [h]
    · change dist (t.points 1) (t.touchpoint ∅ 2) =
        (dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0) +
          dist (t.points 0) (t.points 1)) / 2 - dist (t.points 2) (t.points 0) at h
      change dist (t.points 1) (t.touchpoint ∅ 2) =
        (dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) +
          dist (t.points 2) (t.points 0)) / 2 - dist (t.points 2) (t.points 0)
      linarith only [h]
  exact ⟨hE, hBE, hCE, hX, hY, hAX, hAY, hBE.trans hCT.symm⟩

end Affine.Triangle
