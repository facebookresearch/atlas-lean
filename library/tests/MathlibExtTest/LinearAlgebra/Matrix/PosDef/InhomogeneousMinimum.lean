/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Star.Real
import MathlibExt.LinearAlgebra.Matrix.PosDef.InhomogeneousMinimum

open Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- The distance to `ℤ^g` unfolds to the infimum of `‖x - m‖_Y = √(ᵗ(x - m) Y (x - m))`.
example (hY : Y.PosDef) (x : Fin g → ℝ) :
    hY.intLatticeDist x = ⨅ m : Fin g → ℤ, √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) :=
  rfl

-- The inhomogeneous minimum unfolds to the supremum of the distance.
example (hY : Y.PosDef) : hY.inhomogeneousMinimum = ⨆ x : Fin g → ℝ, hY.intLatticeDist x :=
  rfl

-- `0 ≤ ψ_Y(x) ≤ ‖x - m‖_Y` for every integral `m`.
example (hY : Y.PosDef) (x : Fin g → ℝ) (m : Fin g → ℤ) :
    0 ≤ hY.intLatticeDist x ∧
      hY.intLatticeDist x ≤ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) :=
  ⟨hY.intLatticeDist_nonneg x, hY.intLatticeDist_le x m⟩

-- At a lattice point the distance is `0`.
example (hY : Y.PosDef) (m : Fin g → ℤ) : hY.intLatticeDist (Int.cast ∘ m) = 0 :=
  le_antisymm ((hY.intLatticeDist_le _ m).trans_eq (by simp))
    (hY.intLatticeDist_nonneg _)

-- `ψ_Y(x) ≤ μ(Y) ≤ √(∑ᵢ ∑ⱼ |Y i j|)` and `0 ≤ μ(Y)`.
example (hY : Y.PosDef) (x : Fin g → ℝ) :
    hY.intLatticeDist x ≤ hY.inhomogeneousMinimum ∧
      hY.inhomogeneousMinimum ≤ √(∑ i, ∑ j, |Y i j|) ∧ 0 ≤ hY.inhomogeneousMinimum :=
  ⟨hY.intLatticeDist_le_inhomogeneousMinimum x, hY.inhomogeneousMinimum_le_sqrt,
    hY.inhomogeneousMinimum_nonneg⟩

-- The characterizing bounds of the infimum and the supremum.
example (hY : Y.PosDef) (x : Fin g → ℝ) (c : ℝ)
    (h : ∀ m : Fin g → ℤ, c ≤ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))) :
    c ≤ hY.intLatticeDist x :=
  hY.le_intLatticeDist h

example (hY : Y.PosDef) (c : ℝ) (h : ∀ x : Fin g → ℝ, hY.intLatticeDist x ≤ c) :
    hY.inhomogeneousMinimum ≤ c :=
  hY.inhomogeneousMinimum_le h

/-- The infimum defining `ψ_Y(x)` is a minimum: some `m ∈ ℤ^g` has `ψ_Y(x) = ‖x - m‖_Y`, and
`‖x - m‖_Y ≤ ‖x - n‖_Y` for every `n ∈ ℤ^g`. -/
example (hY : Y.PosDef) (x : Fin g → ℝ) :
    ∃ m : Fin g → ℤ, hY.intLatticeDist x = √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) ∧
      ∀ n : Fin g → ℤ, √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) ≤
        √((x - Int.cast ∘ n) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ n)) := by
  obtain ⟨m, hm⟩ := hY.exists_intLatticeDist_eq x
  exact ⟨m, hm, fun n ↦ hm ▸ hY.intLatticeDist_le x n⟩

/-- `ψ_Y` is continuous, so it is continuous along every line `t ↦ t • v`. -/
example (hY : Y.PosDef) (v : Fin g → ℝ) : Continuous fun t : ℝ ↦ hY.intLatticeDist (t • v) :=
  hY.continuous_intLatticeDist.comp (continuous_id.smul continuous_const)

/-- `ψ_Y` is `ℤ^g`-periodic, for translations by `+ k` and by `- k`. -/
example (hY : Y.PosDef) (x : Fin g → ℝ) (k : Fin g → ℤ) :
    hY.intLatticeDist (x + Int.cast ∘ k) = hY.intLatticeDist x ∧
      hY.intLatticeDist (x - Int.cast ∘ k) = hY.intLatticeDist x :=
  ⟨hY.intLatticeDist_add_intCast x k, by
    rw [← hY.intLatticeDist_add_intCast (x - Int.cast ∘ k) k, sub_add_cancel]⟩

/-- Non-vacuity: for `g = 1` and `Y = 1`, `ψ_Y(x) = min_{m ∈ ℤ} |x - m|`, so `ψ_Y(1/2) = 1/2`,
the value at `m = 0`. -/
example : (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).intLatticeDist (fun _ ↦ 1 / 2) =
    1 / 2 := by
  have hq : ∀ m : Fin 1 → ℤ, ((fun _ ↦ (1 / 2 : ℝ)) - Int.cast ∘ m) ⬝ᵥ
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ((fun _ ↦ 1 / 2) - Int.cast ∘ m) = (1 / 2 - m 0) ^ 2 := by
    intro m
    simp [dotProduct, sq]
  refine le_antisymm ((PosDef.one.intLatticeDist_le _ 0).trans_eq ?_)
    (PosDef.one.le_intLatticeDist fun m ↦ ?_)
  · rw [hq, Pi.zero_apply, Int.cast_zero, sub_zero, Real.sqrt_sq (by norm_num)]
  · rw [hq, Real.sqrt_sq_eq_abs]
    rcases le_or_gt (m 0) 0 with h | h
    · have : (m 0 : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (1 : ℝ) ≤ m 0 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith

/-- By periodicity, `ψ_Y(3/2) = ψ_Y(1/2)` for `g = 1` and `Y = 1`. -/
example : (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).intLatticeDist (fun _ ↦ 3 / 2) =
    (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).intLatticeDist (fun _ ↦ 1 / 2) := by
  rw [← PosDef.one.intLatticeDist_add_intCast (fun _ ↦ 1 / 2) fun _ ↦ 1]
  congr 1
  ext
  norm_num
