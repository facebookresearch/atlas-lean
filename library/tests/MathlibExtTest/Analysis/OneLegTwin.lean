/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.OneLegTwin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the one-leg twin of a linear multistep method

Concrete instances of `oneLegTwin_normalization_and_scaling`: a method with `σ(1) = 3`
(weight-sum normalization, admissibility, the normalized step equation and scaling by `2`),
the `σ(1) = 1` case, and both trapezium presentations giving the implicit midpoint rule.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.OneLegTwin

open scoped BigOperators
open MathlibExt.Analysis.Numerical

/-- A method with `α = (-1, 1)` and `β = (1, 2)`, so `s = σ(1) = 3`: the normalized
weight sum is `1`, admissibility is preserved, the window `0, 1` is a step for `f = id`
and `h = 1 / 2`, and both the normalized and the `2`-scaled coefficient lists give
the same step. -/
theorem test_three_weight_method :
    (∑ j : Fin (1 + 1), (if j = 0 then (1 : ℝ) else 2) / 3) = 1 ∧
    (if Fin.last 1 = 0 then (-1 : ℝ) else 1) / 3 ≠ 0 ∧
    ((if (0 : Fin (1 + 1)) = 0 then (-1 : ℝ) else 1) / 3 ≠ 0 ∨
      (if (0 : Fin (1 + 1)) = 0 then (1 : ℝ) else 2) / 3 ≠ 0) ∧
    IsOneLegStep 1 (fun j => if j = 0 then -1 else 1)
      (fun j => if j = 0 then (1 : ℝ) else 2) (fun t => t) (1 / 2)
      (fun n => (n : ℝ)) 0 ∧
    IsOneLegStep 1 (fun j => (if j = 0 then (-1 : ℝ) else 1) / 3)
      (fun j => (if j = 0 then (1 : ℝ) else 2) / 3) (fun t => t) (1 / 2)
      (fun n => (n : ℝ)) 0 ∧
    (∑ j : Fin (1 + 1), 2 * (if j = 0 then (1 : ℝ) else 2)) ≠ 0 ∧
    IsOneLegStep 1 (fun j => 2 * (if j = 0 then (-1 : ℝ) else 1))
      (fun j => 2 * (if j = 0 then (1 : ℝ) else 2)) (fun t => t) (1 / 2)
      (fun n => (n : ℝ)) 0 := by
  have hk1 : 0 < (1 : ℕ) := by norm_num
  have hlast : Fin.last 1 ≠ (0 : Fin (1 + 1)) := by decide
  have hαA : (if Fin.last 1 = 0 then (-1 : ℝ) else 1) ≠ 0 := by
    rw [ite_eq_right hlast]
    norm_num
  have h₀A : (if (0 : Fin (1 + 1)) = 0 then (-1 : ℝ) else 1) ≠ 0 ∨
      (if (0 : Fin (1 + 1)) = 0 then (1 : ℝ) else 2) ≠ 0 := by
    rw [ite_eq_left rfl]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsumA : (∑ j : Fin (1 + 1), (if j = 0 then (1 : ℝ) else 2)) = 3 := by
    change (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 2)) = _
    rw [Fin.sum_univ_two]
    simp only [ite_true, h10, ite_false]
    norm_num
  have hsA3 : (linearMultistepMethod 1 hk1
      (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
      (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 2) hαA h₀A).sigma.eval 1 = 3 := by
    rw [LinearMultistepData.sigma_eval_one]
    exact hsumA
  have hsA : (linearMultistepMethod 1 hk1
      (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
      (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 2) hαA h₀A).sigma.eval 1 ≠ 0 := by
    rw [hsA3]
    norm_num
  have hmain := oneLegTwin_normalization_and_scaling 1 hk1
    (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
    (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 2) hαA h₀A hsA
  obtain ⟨hw, hadm, hadm0, hall⟩ := hmain
  obtain ⟨haC, hbC, -, hdC, -, -⟩ :=
    hall (fun t : ℝ => t) (1 / 2) (fun n : ℕ => (n : ℝ)) 0
  have eA : (∑ j : Fin (1 + 1),
      ((if j = 0 then (-1 : ℝ) else 1) / 3) * (((0 : ℕ) + j.val : ℕ) : ℝ)) = 1 / 3 := by
    change (∑ j : Fin 2, ((if j = 0 then (-1 : ℝ) else 1) / 3) * (((0 : ℕ) + j.val : ℕ) : ℝ)) = _
    rw [Fin.sum_univ_two]
    simp only [ite_true, h10, ite_false, Fin.val_zero, Fin.val_one, add_zero, zero_add,
      Nat.cast_zero, Nat.cast_one]
    norm_num
  have eB : (∑ j : Fin (1 + 1),
      ((if j = 0 then (1 : ℝ) else 2) / 3) * (((0 : ℕ) + j.val : ℕ) : ℝ)) = 2 / 3 := by
    change (∑ j : Fin 2, ((if j = 0 then (1 : ℝ) else 2) / 3) * (((0 : ℕ) + j.val : ℕ) : ℝ)) = _
    rw [Fin.sum_univ_two]
    simp only [ite_true, h10, ite_false, Fin.val_zero, Fin.val_one, add_zero, zero_add,
      Nat.cast_zero, Nat.cast_one]
    norm_num
  rw [hsA3] at hw hadm hadm0 haC hbC
  have hstep : IsOneLegStep 1 (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
      (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 2)
      (fun t : ℝ => t) (1 / 2) (fun n : ℕ => (n : ℝ)) 0 := by
    simp only [eA, eB] at haC
    exact haC.mpr (by norm_num)
  have hnormstep : IsOneLegStep 1 (fun j : Fin (1 + 1) => (if j = 0 then (-1 : ℝ) else 1) / 3)
      (fun j : Fin (1 + 1) => (if j = 0 then (1 : ℝ) else 2) / 3)
      (fun t : ℝ => t) (1 / 2) (fun n : ℕ => (n : ℝ)) 0 :=
    hbC.mpr hstep
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  obtain ⟨hdsum, hdstep⟩ := hdC 2 h2
  exact ⟨hw, hadm, hadm0, hstep, hnormstep, hdsum, hdstep.mpr hstep⟩

/-- A method with `α = (-1, 1)` and `β = (1, 0)`, so `s = σ(1) = 1`: the window at indices
`0, 1`, with values `2, 3`, is a step for `f = id` and `h = 1 / 2` via the division-free
equation. -/
theorem test_unit_weight_method :
    IsOneLegStep 1 (fun j => if j = 0 then -1 else 1)
      (fun j => if j = 0 then (1 : ℝ) else 0) (fun t => t) (1 / 2)
      (fun n => (n : ℝ) + 2) 0 := by
  have hk1 : 0 < (1 : ℕ) := by norm_num
  have hlast : Fin.last 1 ≠ (0 : Fin (1 + 1)) := by decide
  have hαB : (if Fin.last 1 = 0 then (-1 : ℝ) else 1) ≠ 0 := by
    rw [ite_eq_right hlast]
    norm_num
  have h₀B : (if (0 : Fin (1 + 1)) = 0 then (-1 : ℝ) else 1) ≠ 0 ∨
      (if (0 : Fin (1 + 1)) = 0 then (1 : ℝ) else 0) ≠ 0 := by
    rw [ite_eq_left rfl]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsumB : (∑ j : Fin (1 + 1), (if j = 0 then (1 : ℝ) else 0)) = 1 := by
    change (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 0)) = _
    rw [Fin.sum_univ_two]
    simp only [ite_true, h10, ite_false]
    norm_num
  have hsB1 : (linearMultistepMethod 1 hk1
      (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
      (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 0) hαB h₀B).sigma.eval 1 = 1 := by
    rw [LinearMultistepData.sigma_eval_one]
    exact hsumB
  have hsB : (linearMultistepMethod 1 hk1
      (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
      (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 0) hαB h₀B).sigma.eval 1 ≠ 0 := by
    rw [hsB1]
    norm_num
  have hmain := oneLegTwin_normalization_and_scaling 1 hk1
    (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
    (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 0) hαB h₀B hsB
  obtain ⟨-, -, -, hall⟩ := hmain
  obtain ⟨-, -, hcC, -, -, -⟩ :=
    hall (fun t : ℝ => t) (1 / 2) (fun n : ℕ => (n : ℝ) + 2) 0
  have hcB := hcC hsB1
  have eAB : (∑ j : Fin (1 + 1),
      (if j = 0 then (-1 : ℝ) else 1) * ((((0 : ℕ) + j.val : ℕ) : ℝ) + 2)) = 1 := by
    change (∑ j : Fin 2, (if j = 0 then (-1 : ℝ) else 1) * ((((0 : ℕ) + j.val : ℕ) : ℝ) + 2)) = _
    rw [Fin.sum_univ_two]
    simp only [ite_true, h10, ite_false, Fin.val_zero, Fin.val_one, add_zero, zero_add,
      Nat.cast_zero, Nat.cast_one]
    norm_num
  have eBB : (∑ j : Fin (1 + 1),
      (if j = 0 then (1 : ℝ) else 0) * ((((0 : ℕ) + j.val : ℕ) : ℝ) + 2)) = 2 := by
    change (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 0) * ((((0 : ℕ) + j.val : ℕ) : ℝ) + 2)) = _
    rw [Fin.sum_univ_two]
    simp only [ite_true, h10, ite_false, Fin.val_zero, Fin.val_one, add_zero, zero_add,
      Nat.cast_zero, Nat.cast_one]
    norm_num
  have hnormB : (∑ j : Fin (1 + 1),
      (if j = 0 then (-1 : ℝ) else 1) * ((((0 : ℕ) + j.val : ℕ) : ℝ) + 2)) =
      (1 / 2) * (fun t : ℝ => t) (∑ j : Fin (1 + 1),
        (if j = 0 then (1 : ℝ) else 0) * ((((0 : ℕ) + j.val : ℕ) : ℝ) + 2)) := by
    rw [eAB, eBB]
    norm_num
  exact hcB.mpr hnormB

/-- Both trapezium presentations give the implicit midpoint rule: with `f = id`, `h = 1`
and geometric samples, the window at indices `0, 1`, with values `1, 3`, is a step in each
presentation. -/
theorem test_trapezium_midpoint :
    IsOneLegStep 1 (fun j => if j = 0 then -1 else 1)
      (fun _ => (1 / 2 : ℝ)) (fun t => t) 1 (fun n => (3 : ℝ) ^ n) 0 ∧
    IsOneLegStep 1 (fun j => if j = 0 then -2 else 2)
      (fun _ => (1 : ℝ)) (fun t => t) 1 (fun n => (3 : ℝ) ^ n) 0 := by
  have hk1 : 0 < (1 : ℕ) := by norm_num
  have hlast : Fin.last 1 ≠ (0 : Fin (1 + 1)) := by decide
  have hαA : (if Fin.last 1 = 0 then (-1 : ℝ) else 1) ≠ 0 := by
    rw [ite_eq_right hlast]
    norm_num
  have h₀A : (if (0 : Fin (1 + 1)) = 0 then (-1 : ℝ) else 1) ≠ 0 ∨
      (if (0 : Fin (1 + 1)) = 0 then (1 : ℝ) else 2) ≠ 0 := by
    rw [ite_eq_left rfl]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsumA : (∑ j : Fin (1 + 1), (if j = 0 then (1 : ℝ) else 2)) = 3 := by
    change (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 2)) = _
    rw [Fin.sum_univ_two]
    simp only [ite_true, h10, ite_false]
    norm_num
  have hsA3 : (linearMultistepMethod 1 hk1
      (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
      (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 2) hαA h₀A).sigma.eval 1 = 3 := by
    rw [LinearMultistepData.sigma_eval_one]
    exact hsumA
  have hsA : (linearMultistepMethod 1 hk1
      (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
      (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 2) hαA h₀A).sigma.eval 1 ≠ 0 := by
    rw [hsA3]
    norm_num
  have hmain := oneLegTwin_normalization_and_scaling 1 hk1
    (fun j : Fin (1 + 1) => if j = 0 then (-1 : ℝ) else 1)
    (fun j : Fin (1 + 1) => if j = 0 then (1 : ℝ) else 2) hαA h₀A hsA
  obtain ⟨-, -, -, hall⟩ := hmain
  obtain ⟨-, -, -, -, heC, hfC⟩ :=
    hall (fun t : ℝ => t) 1 (fun n : ℕ => (3 : ℝ) ^ n) 0
  exact ⟨heC.mpr (by norm_num), hfC.mpr (by norm_num)⟩

end MathlibExtTest.Analysis.OneLegTwin
