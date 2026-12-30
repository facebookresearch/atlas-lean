/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Module.ConfigurationSecant
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open ConfigurationSpace NormedSpace

-- Configurations in the four-dimensional ambient space of the three-sphere.
example (x : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    unitSecant x 2 0 = -unitSecant x 0 2 :=
  unitSecant_swap x 0 2

example (x : Fin 3 → EuclideanSpace ℝ (Fin 4)) : unitSecant x 1 1 = 0 := by
  simp

example {p : (Fin 3 → EuclideanSpace ℝ (Fin 4)) ×
      (Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 4))}
    (hp : p ∈ closure (secantImage (ι := Fin 3) (E := EuclideanSpace ℝ (Fin 4))))
    (v : EuclideanSpace ℝ (Fin 4)) :
    ¬ (p.2 0 1 = v ∧ p.2 1 0 = v) :=
  not_eq_and_eq_of_mem_closure hp (by decide) v

-- Points listed in increasing order along a line in the plane.
example (a w : EuclideanSpace ℝ (Fin 2)) :
    unitSecant (fun k : Fin 2 ↦ a + (k : ℝ) • w) 0 1 = normalize w :=
  unitSecant_affine_of_lt a w (fun k : Fin 2 ↦ (k : ℝ)) (by norm_num)

example (a w : EuclideanSpace ℝ (Fin 2)) :
    unitSecant (fun k : Fin 2 ↦ a + (k : ℝ) • w) 1 0 = -normalize w :=
  unitSecant_affine_of_gt a w (fun k : Fin 2 ↦ (k : ℝ)) (by norm_num)

-- A curve in the four-dimensional ambient space with nonzero strict derivative.
example {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {γ' : EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : HasStrictDerivAt γ γ' t) (h0 : γ' ≠ 0) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ unitSecant γ p.1 p.2)
      (nhdsWithin (t, t) {p | p.1 < p.2}) (nhds (normalize γ')) :=
  tendsto_unitSecant_of_hasStrictDerivAt hγ h0

example {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {γ' : EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : HasStrictDerivAt γ γ' t) (h0 : γ' ≠ 0) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ unitSecant γ p.1 p.2)
      (nhdsWithin (t, t) {p | p.2 < p.1}) (nhds (-normalize γ')) :=
  tendsto_unitSecant_of_hasStrictDerivAt_of_gt hγ h0

-- Three labels collapsing along a curve, in the interval order of `Fin 3`: the
-- limit point gives the unit tangent to pairs `i < j` and its negative to the
-- reverse pairs, and it is antisymmetric as every point of the closure is.
example {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {γ' : EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : HasStrictDerivAt γ γ' t) (h0 : γ' ≠ 0) :
    ((fun _ ↦ γ t), fun i j : Fin 3 ↦
        (SignType.sign ((j : ℝ) - (i : ℝ)) : ℝ) • normalize γ') ∈
      closure (secantImage (ι := Fin 3) (E := EuclideanSpace ℝ (Fin 4))) :=
  mem_closure_secantImage_of_hasStrictDerivAt hγ h0 (r := fun k : Fin 3 ↦ (k : ℝ))
    (Nat.cast_injective.comp Fin.val_injective)

example {γ' : EuclideanSpace ℝ (Fin 4)} :
    (SignType.sign (((1 : Fin 3) : ℝ) - ((0 : Fin 3) : ℝ)) : ℝ) • normalize γ' =
        normalize γ' ∧
      (SignType.sign (((0 : Fin 3) : ℝ) - ((1 : Fin 3) : ℝ)) : ℝ) • normalize γ' =
        -normalize γ' := by
  norm_num

#print axioms ConfigurationSpace.not_eq_and_eq_of_mem_closure
#print axioms ConfigurationSpace.unitSecant_affine_of_gt
#print axioms ConfigurationSpace.tendsto_unitSecant_of_hasStrictDerivAt_of_gt
#print axioms ConfigurationSpace.mem_closure_secantImage_of_hasStrictDerivAt
