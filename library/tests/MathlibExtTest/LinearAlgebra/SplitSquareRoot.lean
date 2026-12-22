/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SplitSquareRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Module Matrix LinearMap
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace SplitRootTest

noncomputable section

private abbrev J {K : Type*} [Field K] {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K) :=
  blockDiagonal' fun i => jordanBlock (d i + 1) (a i)

private theorem criterion {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {k : ℕ}
    (d : Fin k → ℕ) (a : Fin k → K) (ha : ∀ i, a i ≠ 0) :
    (∃ S, S ^ 2 = (J d a).mulVecLin) ↔ ∀ u : K, (¬ ∃ c : K, c ^ 2 = u) → ∀ r : ℕ,
      Even (Fintype.card {i : Fin k // a i = u ∧ d i + 1 = r}) := by
  let B (i : Fin k) := jordanBlock (d i + 1) (a i)
  have hB (i) : IsUnit (B i) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hU : (B i).IsUpperTriangular := by
      intro j l h
      have hl : l.val < j.val := h
      have hne : j ≠ l := ne_of_gt (show j > l from h)
      simp [B, jordanBlock_apply, show j.val + 1 ≠ l.val by omega, hne]
    rw [Matrix.det_of_isUpperTriangular hU]
    simp [B, jordanBlock_apply, ha i]
  have hJ : IsUnit (J d a) :=
    (Pi.isUnit_iff.mpr hB).map (blockDiagonal'RingHom (fun i => Fin (d i + 1)) K)
  have hu : IsUnit (J d a).mulVecLin := Matrix.isUnit_toLin'_iff.mpr hJ
  let b := Pi.basisFun K (Σ i, Fin (d i + 1))
  exact End.exists_sq_eq_iff_even_jordanBlocks _ hu d a b (toMatrix_toLin b b (J d a))

local instance instNeZeroTwoZModThree : NeZero (2 : ZMod 3) := ⟨by decide⟩

-- Over F₃ the shapes (2,2) and (1,3) at the nonsquare 2 have the same algebraic and
-- geometric multiplicities. Only the first admits a square root.
example :
    (∃ S, S ^ 2 = (J (fun _ : Fin 2 => 1) (fun _ => (2 : ZMod 3))).mulVecLin) ∧
    ¬ ∃ S, S ^ 2 = (J (![0, 2] : Fin 2 → ℕ) (fun _ => (2 : ZMod 3))).mulVecLin := by
  have h₂ : ¬ ∃ c : ZMod 3, c ^ 2 = 2 := by decide
  constructor
  · apply (criterion (K := ZMod 3) (fun _ : Fin 2 => 1) (fun _ => 2) (fun _ => by decide)).mpr
    intro u _ r
    by_cases h : 2 = u ∧ 1 + 1 = r
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]
  · intro hr
    have h := (criterion (K := ZMod 3) (![0, 2] : Fin 2 → ℕ) (fun _ => 2) (fun _ => by decide)).mp
      hr 2 h₂ 1
    have hcard : Fintype.card {i : Fin 2 // (2 : ZMod 3) = 2 ∧ (![0, 2] : Fin 2 → ℕ) i + 1 = 1}
        = 1 := by decide
    rw [hcard] at h; exact (by decide : ¬ Even 1) h

-- A single block at a nonzero square needs no partner, even when its size exceeds the
-- characteristic (so factorial-denominator power series are not available).
example : ∃ S, S ^ 2 = (J (fun _ : Fin 1 => 5) (fun _ => (1 : ZMod 3))).mulVecLin := by
  apply (criterion (K := ZMod 3) (fun _ : Fin 1 => 5) (fun _ => 1) (fun _ => one_ne_zero)).mpr
  intro u hu r
  have hne : 1 ≠ u := fun h => hu ⟨1, by simpa using h⟩
  simp [hne]

-- In the real split case the nonsquare labels are exactly the negative eigenvalues.
example {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : End ℝ V)
    (hT : IsUnit T) {k : ℕ} (d : Fin k → ℕ) (a : Fin k → ℝ)
    (b : Basis (Σ i, Fin (d i + 1)) ℝ V)
    (hb : toMatrix b b T = blockDiagonal' fun i => jordanBlock (d i + 1) (a i)) :
    (∃ S : End ℝ V, S ^ 2 = T) ↔ ∀ u : ℝ, u < 0 → ∀ r : ℕ,
      Even (Fintype.card {i : Fin k // a i = u ∧ d i + 1 = r}) := by
  have hns (u : ℝ) : (¬ ∃ c : ℝ, c ^ 2 = u) ↔ u < 0 := by
    constructor
    · intro h; by_contra! hu; exact h ⟨√u, Real.sq_sqrt hu⟩
    · rintro hu ⟨c, rfl⟩; exact hu.not_ge (sq_nonneg c)
  rw [End.exists_sq_eq_iff_even_jordanBlocks T hT d a b hb]; simp_rw [hns]

end
end SplitRootTest
