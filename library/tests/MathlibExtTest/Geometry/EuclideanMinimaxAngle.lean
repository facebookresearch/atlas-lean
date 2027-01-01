/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.EuclideanMinimaxAngle

/-! # Minimax angle in Euclidean dimension `d` tests -/

namespace MathlibExt.Geometry.EuclideanMinimaxAngle

open WantedExt.Geometry.AngleBoundWanted

-- Two distinct points of the plane form no triple of distinct points, so their angle bound is
-- `0`, and hence the minimax angle of two points in the plane is `0`.
example : euclideanMinimaxAngle 2 2 = 0 := by
  set p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set q : EuclideanSpace ℝ (Fin 2) := 0
  have hpq : p ≠ q := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [p, q] at this
  have hzero : (angleBound (({p, q} : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))).val = 0 := by
    set A := (({p, q} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
    refine le_antisymm ((angleBound A).property.2.2.2 0 le_rfl Real.pi_pos.le ?_)
      (angleBound A).property.1
    intro x hx y hy z hz hxy hyz hxz
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy hz
    grind
  refine le_antisymm ?_ (euclideanMinimaxAngle_mem_Icc 2 2).1
  calc euclideanMinimaxAngle 2 2 ≤ _ := euclideanMinimaxAngle_le {p, q}
          (Finset.card_pair hpq)
    _ = 0 := hzero

-- In the zero-dimensional space there is no set of two points, so the infimum is `0`.
example : euclideanMinimaxAngle 0 2 = 0 := by
  rw [euclideanMinimaxAngle_eq]
  convert Real.sInf_empty
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨P, hP, -⟩
  have h1 : P.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
  simp only [Set.mem_ofPred_eq] at hP
  omega

-- The minimax angle of five points in three dimensions lies between `0` and `π`.
example : 0 ≤ euclideanMinimaxAngle 3 5 ∧ euclideanMinimaxAngle 3 5 ≤ Real.pi :=
  euclideanMinimaxAngle_mem_Icc 3 5

end MathlibExt.Geometry.EuclideanMinimaxAngle
