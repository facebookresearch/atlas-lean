/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.KelvinCirculation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-! # Kelvin circulation in a steady shear flow -/

open Set

namespace KelvinCirculationTest

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e₀" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
local notation "e₁" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

-- Velocity (y, 0, 0) transports a particle to (x + t y, y, z).
private noncomputable def shear : Space →L[ℝ] Space :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight e₀

private noncomputable def moved (γ : ℝ → Space) (t s : ℝ) := γ s + t • shear (γ s)

private lemma shear_twice (x : Space) : shear (shear x) = 0 := by
  simp [shear, EuclideanSpace.proj]

-- Initial and final times are endpoints, in either order. The time interval may be a singleton.
private lemma shearBalance (γ : ℝ → Space) (hc : ContinuousOn γ (Icc 0 1)) (hl : γ 0 = γ 1)
    (hpc : ∃ (n : ℕ) (a : Fin (n + 1) → ℝ), StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧
      ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ))) (T : ℝ) :
    (∫ s in (0 : ℝ)..1, inner ℝ (shear (moved γ T s)) (derivWithin (moved γ T) (Icc 0 1) s)) =
      ∫ s in (0 : ℝ)..1, inner ℝ (shear (γ s)) (derivWithin γ (Icc 0 1) s) := by
  have h := WantedExt.Physics.kelvin_circulation_constant univ isOpen_univ univ isOpen_univ
    ordConnected_univ 1 zero_lt_one (fun x _ ↦ shear x) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (shear.contDiff.comp contDiff_fst).contDiffOn contDiffOn_const contDiffOn_const
    (fun x _ t _ ↦ by simp [shear.hasFDerivAt.fderiv, shear_twice, gradient_fun_const])
    (fun x _ t _ ↦ by
      rw [shear.hasFDerivAt.fderiv]
      apply Finset.sum_eq_zero
      intro i _
      fin_cases i <;> simp [shear, EuclideanSpace.proj])
    0 trivial γ hc (fun _ _ ↦ trivial) hl hpc (uIcc 0 T) ordConnected_uIcc (subset_univ _)
    left_mem_uIcc (fun t x ↦ x + t • shear x) (by simp) (fun s _ t _ ↦ by
      simpa [map_add, map_smul, shear_twice] using
        (((hasDerivAt_id t).smul_const (shear (γ s))).const_add (γ s)).hasDerivWithinAt
          (s := uIcc 0 T)) (fun _ _ _ _ ↦ trivial) T right_mem_uIcc
  unfold moved
  simpa only [zero_smul, add_zero] using h

-- This polynomial loop has signed circulation -1/60, not zero. Shearing the loop
-- changes its tangent but preserves that nonzero value, including for negative times.
private noncomputable def loop (s : ℝ) : Space :=
  (s - s ^ 2) • e₀ + (s ^ 2 - s ^ 3) • e₁

example (T : ℝ) :
    (∫ s in (0 : ℝ)..1, inner ℝ (shear (moved loop T s))
      (derivWithin (moved loop T) (Icc 0 1) s)) = -1 / 60 := by
  have hc : ContDiff ℝ 1 loop := by unfold loop; fun_prop
  have hl : loop 0 = loop 1 := by simp [loop]
  rw [shearBalance loop hc.continuous.continuousOn hl (by
    refine ⟨1, fun i ↦ (i.val : ℝ), fun i j hij ↦ Nat.cast_lt.mpr hij, by simp, by simp,
      fun _ ↦ hc.contDiffOn⟩) T]
  have hd (s : ℝ) : HasDerivAt loop ((1 - 2 * s) • e₀ + (2 * s - 3 * s ^ 2) • e₁) s := by
    unfold loop
    simpa only [Pi.add_def, Pi.sub_def, id_eq, Nat.cast_ofNat, Nat.reduceSub,
      pow_one] using (((hasDerivAt_id s).sub (hasDerivAt_pow 2 s)).smul_const e₀).add
        (((hasDerivAt_pow 2 s).sub (hasDerivAt_pow 3 s)).smul_const e₁)
  calc
    _ = ∫ s in (0 : ℝ)..1, (s ^ 2 - s ^ 3) * (1 - 2 * s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
      change inner ℝ (shear (loop s)) (derivWithin loop (Icc 0 1) s) = _
      rw [(hd s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs')]
      simp [shear, EuclideanSpace.proj, loop, real_inner_smul_left,
        EuclideanSpace.inner_single_left]
    _ = _ := by
      let F (s : ℝ) := s ^ 3 / 3 - 3 * s ^ 4 / 4 + 2 * s ^ 5 / 5
      have hf (s : ℝ) : HasDerivAt F ((s ^ 2 - s ^ 3) * (1 - 2 * s)) s := by
        unfold F
        convert (((hasDerivAt_pow 3 s).div_const 3).sub
          (((hasDerivAt_pow 4 s).const_mul 3).div_const 4)).add
          (((hasDerivAt_pow 5 s).const_mul 2).div_const 5) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num [F]

-- At a corner the one-sided tangents need not match. Two C¹ arcs suffice, even for
-- transport backwards from the right endpoint of the time interval.
example (γ : ℝ → Space) (hc : ContinuousOn γ (Icc 0 1)) (hl : γ 0 = γ 1)
    (h₀ : ContDiffOn ℝ 1 γ (Icc 0 (1 / 2))) (h₁ : ContDiffOn ℝ 1 γ (Icc (1 / 2) 1)) :
    (∫ s in (0 : ℝ)..1, inner ℝ (shear (moved γ (-1) s))
      (derivWithin (moved γ (-1)) (Icc 0 1) s)) =
      ∫ s in (0 : ℝ)..1, inner ℝ (shear (γ s)) (derivWithin γ (Icc 0 1) s) := by
  apply shearBalance γ hc hl
  refine ⟨2, fun i ↦ (i.val : ℝ) / 2, fun i j hij ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num), by simp, by norm_num, ?_⟩
  intro i
  fin_cases i
  · simpa using h₀
  · simpa using h₁

end KelvinCirculationTest
