/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Star.Real
import MathlibExt.Analysis.Control.VanishingForcing
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for vanishing forcing and finite cost under detectability

* Part 1 on a two-state diagonal system over `ℂ` with nonzero harmonic forcing.
* Part 2 on an unstable two-state diagonal system over `ℝ`, detectable through a
  rank-one output with a nonzero observer gain, with nonzero input matrix,
  identity control weight and a finitely supported input cancelling the unstable
  mode in one step.
-/

open Filter Matrix
open scoped Topology

namespace MathlibExtTest.Analysis.Control.VanishingForcing

open MathlibExt.Analysis.Control.VanishingForcingWanted

private theorem tendsto_diagonal_pow {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    (d : Fin 2 → 𝕜) (h : ∀ i, Tendsto (fun k : ℕ => d i ^ k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (Matrix.diagonal d) ^ k) atTop (𝓝 0) := by
  simp_rw [Matrix.diagonal_pow]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.diagonal_apply_eq] using h i
  · simpa [Matrix.diagonal_apply_ne _ hij] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : 𝕜)) atTop (𝓝 0))

private noncomputable def M1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1 / 2, 1 / 3]

private noncomputable def v1 : ℕ → Fin 2 → ℂ := fun k _ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)

private noncomputable def x1 : ℕ → Fin 2 → ℂ
  | 0 => ![1, 1]
  | k + 1 => M1.mulVec (x1 k) + v1 k

private theorem hM1 : Tendsto (fun k : ℕ => M1 ^ k) atTop (𝓝 0) := by
  unfold M1
  apply tendsto_diagonal_pow
  intro i
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  fin_cases i <;> simp <;> norm_num [Complex.norm_div]

private theorem hv1 : Tendsto v1 atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hreal : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hofReal := (Complex.continuous_ofReal.tendsto 0).comp hreal
  unfold v1
  simpa [Function.comp_def] using hofReal

private theorem hx1 : ∀ k, x1 (k + 1) = M1.mulVec (x1 k) + v1 k := fun _ => rfl

-- A stable diagonal complex system with harmonic forcing: every trajectory vanishes.
example : Tendsto x1 atTop (𝓝 0) :=
  tendsto_zero_of_vanishing_forcing_and_detectable_finite_cost.{0, 0, 0, 0}.1
    M1 x1 v1 hM1 hx1 hv1

private noncomputable def A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]

private def B2 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

private def C2 : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

private def R2 : Matrix (Fin 1) (Fin 1) ℝ := 1

private def L2 : Matrix (Fin 2) (Fin 1) ℝ := !![-2; 0]

private def u2 : ℕ → Fin 1 → ℝ := fun k _ => if k = 0 then -2 else 0

private noncomputable def x2 : ℕ → Fin 2 → ℝ
  | 0 => ![1, 1]
  | k + 1 => A2.mulVec (x2 k) + B2.mulVec (u2 k)

private theorem hALC : A2 + L2 * C2 = Matrix.diagonal ![0, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, L2, C2]

-- Detectability through the nonzero gain `L2`: the observer matrix is stable.
private theorem hL2 :
    ∃ L : Matrix (Fin 2) (Fin 1) ℝ,
      Tendsto (fun k : ℕ => (A2 + L * C2) ^ k) atTop (𝓝 0) := by
  refine ⟨L2, ?_⟩
  rw [hALC]
  apply tendsto_diagonal_pow
  intro i
  fin_cases i
  · apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · norm_num
    · norm_num
  · apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · norm_num
    · norm_num

-- The gain is nonzero, so detectability is nontrivial.
private theorem hL2_ne : L2 ≠ 0 := by
  intro h
  have h00 : L2 0 0 = (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0 := by rw [h]
  simp [L2] at h00

private theorem hx2 : ∀ k, x2 (k + 1) = A2.mulVec (x2 k) + B2.mulVec (u2 k) :=
  fun _ => rfl

private theorem hAmul0 (z : Fin 2 → ℝ) : (A2.mulVec z) 0 = 2 * z 0 := by
  unfold A2
  rw [Matrix.mulVec_diagonal]
  simp

private theorem hBmul0 (w : Fin 1 → ℝ) : (B2.mulVec w) 0 = w 0 := by
  simp [B2, Matrix.mulVec, dotProduct]

-- The input cancels the unstable mode in one step; it stays cancelled.
private theorem hx_first_succ : ∀ k, x2 (k + 1) 0 = 0 := by
  intro k
  induction k with
  | zero =>
    show (A2.mulVec (x2 0) + B2.mulVec (u2 0)) 0 = 0
    rw [Pi.add_apply, hAmul0, hBmul0]
    simp [x2, u2]
  | succ k ih =>
    show (A2.mulVec (x2 (k + 1)) + B2.mulVec (u2 (k + 1))) 0 = 0
    rw [Pi.add_apply, hAmul0, hBmul0, ih]
    have hu : u2 (k + 1) 0 = 0 := by simp [u2]
    rw [hu]
    ring

private theorem hCmul (x : Fin 2 → ℝ) : C2.mulVec x = ![x 0] := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [C2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem hCx_zero : ∀ k, k ≠ 0 → C2.mulVec (x2 k) = 0 := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [hCmul]
  have h0 : x2 (j + 1) 0 = 0 := hx_first_succ j
  simp [h0]

private theorem hu_zero : ∀ k, k ≠ 0 → u2 k = 0 := by
  intro k hk
  funext i
  simp [u2, hk]

private theorem hcost_zero : ∀ k, k ≠ 0 →
    ‖C2.mulVec (x2 k)‖ ^ 2 + (u2 k) ⬝ᵥ (R2.mulVec (u2 k)) = 0 := by
  intro k hk
  rw [hCx_zero k hk, hu_zero k hk]
  simp

private theorem hR2 : R2.PosDef := by
  simpa [R2] using Matrix.PosDef.one

-- The cost vanishes after step zero, so it is summable by finite support.
private theorem hcost2 :
    Summable (fun k => ‖C2.mulVec (x2 k)‖ ^ 2 + (u2 k) ⬝ᵥ (R2.mulVec (u2 k))) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro b hb
  simp at hb
  exact hcost_zero b hb

-- An unstable two-state system, detectable with a nonzero gain and with
-- summable output-plus-control cost: the state vanishes.
example : Tendsto x2 atTop (𝓝 0) :=
  tendsto_zero_of_vanishing_forcing_and_detectable_finite_cost.{0, 0, 0, 0}.2
    A2 B2 C2 R2 hR2 x2 u2 hL2 hx2 hcost2

end MathlibExtTest.Analysis.Control.VanishingForcing
