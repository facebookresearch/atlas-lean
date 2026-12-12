/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.SolidAngle

/-!
# Tests for solid angles of cones
-/

open MathlibExt

-- The whole of three-dimensional space subtends the full solid angle.
example : solidAngle (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) = 1 :=
  solidAngle_univ

-- The solid angle of a cone is the proportion of the ball of radius `2` it fills.
example {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : MeasurableSet D) (hc : IsConeAtOrigin D) :
    solidAngle D = (MeasureTheory.volume (D ∩ Metric.ball 0 2)).toReal /
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)).toReal :=
  solidAngle_eq_volume_ratio hD hc two_pos

-- A cone and its reflection through the origin subtend the same solid angle.
example {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : MeasurableSet D) (hc : IsConeAtOrigin D) :
    solidAngle (LinearIsometryEquiv.neg ℝ '' D) = solidAngle D :=
  solidAngle_image_linearIsometryEquiv hD hc _

-- Solid angles lie between `0` and `1`.
example (D : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ solidAngle D ∧ solidAngle D ≤ 1 :=
  solidAngle_nonneg_le_one D

-- The empty cone subtends no solid angle.
example : solidAngle (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
  solidAngle_empty

-- The Gaussian mass of the whole space is a positive real number, and the solid angle of a cone
-- is its share of it.
example {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : MeasurableSet D) (hc : IsConeAtOrigin D) :
    (0 < gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ≠ ⊤) ∧
    solidAngle D = (gaussianMass D).toReal /
      (gaussianMass (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))).toReal :=
  ⟨gaussianMass_univ_pos_ne_top, solidAngle_eq_gaussian_ratio hD hc⟩

-- The cone over a cone `W` in an orthogonal complement `Kᗮ`, along `K`, subtends the solid angle of
-- `W` in `Kᗮ`.
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E) [Nontrivial Kᗮ] {W : Set Kᗮ}
    (hW : MeasurableSet W) (hc : IsConeAtOrigin W) :
    solidAngle (Kᗮ.orthogonalProjectionOnto ⁻¹' W) = solidAngle W :=
  solidAngle_productCone hW hc

-- The nonnegative half-line is a cone at the origin.
example : IsConeAtOrigin (Set.Ici (0 : ℝ)) := fun t ht v => by
  simp only [Set.mem_Ici, smul_eq_mul]
  exact ⟨fun h => nonneg_of_mul_nonneg_right (by linarith) ht, fun h => mul_nonneg ht.le h⟩
