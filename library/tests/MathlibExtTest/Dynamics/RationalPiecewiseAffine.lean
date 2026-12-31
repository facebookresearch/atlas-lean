/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.RationalPiecewiseAffine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for rational piecewise affine maps

A single piece needs no inequalities. A discontinuous three-piece map uses both
kinds of inequality on its middle piece. An irrational slope fails at a rational
input, regardless of the partition.
-/

open Function (IsRationalPiecewiseAffine)
open scoped Matrix

-- The input and output dimensions can be different.
example {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    IsRationalPiecewiseAffine
      (fun x => A.map (fun q => (q : ℝ)) *ᵥ x + (fun i => (b i : ℝ))) := by
  refine ⟨hn, hm, {Set.univ}, ⟨?_, ?_⟩, ?_⟩
  · simp
    exact Set.empty_ne_univ
  · intro x
    exact ⟨Set.univ, ⟨Finset.mem_singleton_self _, Set.mem_univ x⟩,
      fun _ h => Finset.mem_singleton.mp h.1⟩
  · intro U hU
    rw [Finset.mem_singleton.mp hU]
    exact ⟨⟨∅, ∅, by simp⟩, A, b, fun _ _ => rfl⟩

-- The middle piece contains 0 and excludes 1. Both endpoints are jumps.
example : IsRationalPiecewiseAffine (fun (x : Fin 1 → ℝ) (_ : Fin 1) =>
    if x 0 < 0 then x 0 else if x 0 < 1 then -x 0 + 1 else -1) := by
  classical
  let L : Set (Fin 1 → ℝ) := {x | x 0 < 0}
  let M : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 < 1}
  let R : Set (Fin 1 → ℝ) := {x | 1 ≤ x 0}
  let P : Finset (Set (Fin 1 → ℝ)) := {L, M, R}
  have mem (U : Set (Fin 1 → ℝ)) : U ∈ P ↔ U = L ∨ U = M ∨ U = R := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨by decide, by decide, P, ⟨?_, ?_⟩, ?_⟩
  · have hl : L.Nonempty := ⟨fun _ => -1, show (-1 : ℝ) < 0 from neg_one_lt_zero⟩
    have hm : M.Nonempty := ⟨fun _ => 0, le_rfl, zero_lt_one⟩
    have hr : R.Nonempty := ⟨fun _ => 1, show (1 : ℝ) ≤ 1 from le_rfl⟩
    intro h
    rcases (mem ∅).mp h with e | e | e
    · exact hl.ne_empty e.symm
    · exact hm.ne_empty e.symm
    · exact hr.ne_empty e.symm
  · intro x
    apply existsUnique_of_exists_of_unique
    · rcases lt_or_ge (x 0) 0 with h | h
      · exact ⟨L, (mem L).mpr (.inl rfl), h⟩
      rcases lt_or_ge (x 0) 1 with h' | h'
      · exact ⟨M, (mem M).mpr (.inr (.inl rfl)), h, h'⟩
      · exact ⟨R, (mem R).mpr (.inr (.inr rfl)), h'⟩
    · have pick (U : Set (Fin 1 → ℝ)) (hU : U ∈ P) (hx : x ∈ U) :
          U = if x 0 < 0 then L else if x 0 < 1 then M else R := by
        rcases (mem U).mp hU with rfl | rfl | rfl
        · exact (ite_eq_left (show x 0 < 0 from hx)).symm
        · rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
        · rw [ite_eq_right (not_lt.mpr (zero_le_one.trans hx)), ite_eq_right (not_lt.mpr hx)]
      exact fun U V h k => (pick U h.1 h.2).trans (pick V k.1 k.2).symm
  · intro U hU
    rcases (mem U).mp hU with rfl | rfl | rfl
    · refine ⟨⟨∅, {(fun _ => 1, 0)}, ?_⟩, Matrix.of (fun _ _ => 1), fun _ => 0, ?_⟩
      · intro x
        simp [L, dotProduct]
      · intro x hx
        funext i
        simp [Matrix.mulVec_apply_eq_sum, show x 0 < 0 from hx]
    · refine ⟨⟨{(fun _ => -1, 0)}, {(fun _ => 1, -1)}, ?_⟩,
        Matrix.of (fun _ _ => -1), fun _ => 1, ?_⟩
      · intro x
        simp [M, dotProduct]
      · intro x hx
        funext i
        simp [Matrix.mulVec_apply_eq_sum, not_lt.mpr hx.1, hx.2]
    · refine ⟨⟨{(fun _ => -1, 1)}, ∅, ?_⟩, Matrix.of (fun _ _ => 0), fun _ => -1, ?_⟩
      · intro x
        simp [R, dotProduct]
      · intro x hx
        change 1 ≤ x 0 at hx
        funext i
        simp [Matrix.mulVec_apply_eq_sum, not_lt.mpr (zero_le_one.trans hx), not_lt.mpr hx]

-- At input 1 every rational affine formula gives a rational value.
example : ¬ IsRationalPiecewiseAffine (fun (x : Fin 1 → ℝ) (_ : Fin 1) => √2 * x 0) := by
  rintro ⟨_, _, P, hP, pieces⟩
  obtain ⟨U, ⟨hU, hx⟩, -⟩ := hP.2 (fun _ => 1)
  obtain ⟨A, b, h⟩ := (pieces U hU).2
  refine irrational_sqrt_two ⟨A 0 0 + b 0, ?_⟩
  simpa [Matrix.mulVec_apply_eq_sum] using (congrFun (h _ hx) 0).symm

-- A zero-dimensional source and a zero-dimensional target both violate the definition.
example : (¬ IsRationalPiecewiseAffine (fun (_ : Fin 0 → ℝ) (_ : Fin 1) => 0)) ∧
    ¬ IsRationalPiecewiseAffine (fun (_ : Fin 1 → ℝ) (_ : Fin 0) => 0) :=
  ⟨fun h => (lt_irrefl 0) h.1, fun h => (lt_irrefl 0) h.2.1⟩
