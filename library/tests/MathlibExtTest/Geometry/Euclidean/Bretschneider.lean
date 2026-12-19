/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.Bretschneider
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open EuclideanGeometry

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable (A B C D : P)
variable (hABD : AffineIndependent ℝ ![B, A, D]) (hCBD : AffineIndependent ℝ ![B, C, D])

-- Rectangle specialization: opposite right angles kill the correction, with no need for a square.
example (hAC : dist C D = dist A B) (hBD : dist D A = dist B C)
    (hA : ∠ B A D = Real.pi / 2) (hC : ∠ B C D = Real.pi / 2) :
    let tABD : Affine.Triangle ℝ P := ⟨![B, A, D], hABD⟩
    let tCBD : Affine.Triangle ℝ P := ⟨![B, C, D], hCBD⟩
    (tABD.volume + tCBD.volume) ^ 2 = (dist A B * dist B C) ^ 2 := by
  dsimp only
  have hangle : ∠ B A D + ∠ B C D = Real.pi := by
    rw [hA, hC]
    ring
  have h := bretschneider_formula A B C D hABD hCBD
  dsimp only at h
  rw [hangle, Real.cos_pi_div_two, hAC, hBD] at h
  rw [h]
  ring

-- Nonsupplementary opposite angles give a strictly positive correction.
example (hangle : ∠ B A D + ∠ B C D ≠ Real.pi) :
    let tABD : Affine.Triangle ℝ P := ⟨![B, A, D], hABD⟩
    let tCBD : Affine.Triangle ℝ P := ⟨![B, C, D], hCBD⟩
    let s := (dist A B + dist B C + dist C D + dist D A) / 2
    (tABD.volume + tCBD.volume) ^ 2 <
      (s - dist A B) * (s - dist B C) * (s - dist C D) * (s - dist D A) := by
  dsimp only
  have h := bretschneider_formula A B C D hABD hCBD
  dsimp only at h
  rw [h]
  have hab : 0 < dist A B :=
    dist_pos.mpr (hABD.injective.ne (show (1 : Fin 3) ≠ 0 by decide))
  have hbc : 0 < dist B C :=
    dist_pos.mpr (hCBD.injective.ne (show (0 : Fin 3) ≠ 1 by decide))
  have hcd : 0 < dist C D :=
    dist_pos.mpr (hCBD.injective.ne (show (1 : Fin 3) ≠ 2 by decide))
  have hda : 0 < dist D A :=
    dist_pos.mpr (hABD.injective.ne (show (2 : Fin 3) ≠ 1 by decide))
  have hcos : Real.cos ((∠ B A D + ∠ B C D) / 2) ≠ 0 := by
    intro hz
    have hhalf : (∠ B A D + ∠ B C D) / 2 = Real.pi / 2 := by
      refine Real.injOn_cos ⟨?_, ?_⟩ ⟨?_, ?_⟩ (hz.trans Real.cos_pi_div_two.symm)
      · linarith only [angle_nonneg B A D, angle_nonneg B C D]
      · linarith only [angle_le_pi B A D, angle_le_pi B C D]
      · linarith only [Real.pi_pos]
      · linarith only [Real.pi_pos]
    exact hangle (by linarith only [hhalf])
  have hprod := mul_pos (mul_pos (mul_pos hab hbc) hcd) hda
  exact sub_lt_self _ (mul_pos hprod (sq_pos_of_ne_zero hcos))
