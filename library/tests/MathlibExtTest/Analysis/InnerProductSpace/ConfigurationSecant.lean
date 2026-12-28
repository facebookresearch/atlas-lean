/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.ConfigurationSecant
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open ConfigurationSpace

-- Configurations in the four-dimensional ambient space of the three-sphere.
example (x : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    unitSecant x 2 0 = -unitSecant x 0 2 :=
  unitSecant_swap x 0 2

example {p : (Fin 3 → EuclideanSpace ℝ (Fin 4)) ×
      (Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 4))}
    (hp : p ∈ closure (secantImage (ι := Fin 3) (E := EuclideanSpace ℝ (Fin 4))))
    (v : EuclideanSpace ℝ (Fin 4)) :
    ¬ (p.2 0 1 = v ∧ p.2 1 0 = v) :=
  not_eq_and_eq_of_mem_closure hp (by decide) v

-- Points listed in increasing order along a line in the plane.
example (a w : EuclideanSpace ℝ (Fin 2)) :
    unitSecant (fun k : Fin 2 ↦ a + (k : ℝ) • w) 0 1 = ‖w‖⁻¹ • w :=
  unitSecant_affine_of_lt a w (fun k : Fin 2 ↦ (k : ℝ)) (by norm_num)

example (a w : EuclideanSpace ℝ (Fin 2)) :
    unitSecant (fun k : Fin 2 ↦ a + (k : ℝ) • w) 1 0 = -(‖w‖⁻¹ • w) :=
  unitSecant_affine_of_gt a w (fun k : Fin 2 ↦ (k : ℝ)) (by norm_num)

#print axioms ConfigurationSpace.not_eq_and_eq_of_mem_closure
#print axioms ConfigurationSpace.unitSecant_affine_of_gt
