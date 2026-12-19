/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.FinitePipeUpwind
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set MathlibExt.Analysis.Numerical

/- With one evolved node, the left neighbour is the inflow and cannot be the old node.
At CFL equality the old nodal error of `90` vanishes in one step. -/
example (v : ℕ → Fin 2 → ℝ) (hinit : v 0 1 = 97) (hin : v 0 0 = 7)
    (hstep : ∀ i : Fin 1, v 1 i.succ = (1 - (1 : ℝ)) * v 0 i.succ + 1 * v 0 i.castSucc) :
    ‖fun i : Fin 1 => v 0 i.succ - 7‖ = 90 ∧ ‖fun i : Fin 1 => v 1 i.succ - 7‖ = 0 := by
  have hnext : v 1 1 = 7 := by simpa using (hstep 0).trans (by simp [hin])
  constructor
  · apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 90)).2
      intro i
      fin_cases i
      change ‖v 0 1 - 7‖ ≤ 90
      norm_num [hinit, Real.norm_eq_abs]
    · have h := norm_le_pi_norm (fun i : Fin 1 => v 0 i.succ - 7) 0
      change ‖v 0 1 - 7‖ ≤ _ at h
      norm_num [hinit, Real.norm_eq_abs] at h
      exact h
  · apply norm_eq_zero.mpr
    funext i
    fin_cases i
    change v 1 1 - 7 = 0
    simp [hnext]

/- An affine traveling profile has zero defect, including at the rightmost node.
Here `ℓ = 4`, `N = 2`, `dt = a = 1`, so `dx = 2` and `ν = 1/2`. -/
example (p q : ℝ) (n : ℕ) :
    let u (x t : ℝ) := p * (x - t) + q
    ‖fun i : Fin 2 => u ((i.succ.val : ℝ) * 2) (n + 1) -
      ((1 / 2 : ℝ) * u ((i.succ.val : ℝ) * 2) n +
        (1 / 2 : ℝ) * u ((i.castSucc.val : ℝ) * 2) n)‖ = 0 := by
  intro u
  apply norm_eq_zero.mpr
  funext i
  dsimp [u]
  push_cast
  ring

/- For `u(x,t) = (x-t)^2` on the same grid, the scheme at the first step gives `(2,10)`
from `(4,16)` with inflow `0`. The new exact values are `(1,9)`, giving defect `-1` at
both nodes. The next step uses inflow `1` and gives `(3/2,6)`, not the wrapped update. -/
example :
    let u (x t : ℝ) := (x - t) ^ 2
    let w (n : ℕ) (j : Fin 3) := u ((j.val : ℝ) * 2) n
    let advance (g : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :=
      (1 / 2 : ℝ) * v i + (1 / 2 : ℝ) * Fin.cases g v i.castSucc
    let v₀ : Fin 2 → ℝ := fun i => w 0 i.succ
    let v₁ := advance 0 v₀
    let v₂ := advance 1 v₁
    (∀ i : Fin 2, w 1 i.succ - v₁ i = -1) ∧
      ‖fun i : Fin 2 => v₀ i - w 0 i.succ‖ = 0 ∧
      ‖fun i : Fin 2 => v₁ i - w 1 i.succ‖ = 1 ∧
      ‖fun i : Fin 2 => v₂ i - w 2 i.succ‖ = 2 := by
  intro u w advance v₀ v₁ v₂
  have hleft₀ (g : ℝ) (v : Fin 2 → ℝ) : Fin.cases g v (0 : Fin 2).castSucc = g := rfl
  have hleft₁ (g : ℝ) (v : Fin 2 → ℝ) : Fin.cases g v (1 : Fin 3) = v 0 := rfl
  have hdefect (i : Fin 2) : w 1 i.succ - v₁ i = -1 := by
    fin_cases i
    · change w 1 (0 : Fin 2).succ - v₁ 0 = -1
      norm_num [w, u, v₁, advance, v₀, hleft₀]
    · change w 1 (1 : Fin 2).succ - v₁ 1 = -1
      norm_num [w, u, v₁, advance, v₀, hleft₁]
  have h₁ (i : Fin 2) : ‖v₁ i - w 1 i.succ‖ = 1 := by
    rw [Real.norm_eq_abs, ← abs_neg, neg_sub, hdefect i]
    norm_num
  have h₂₀ : ‖v₂ 0 - w 2 (0 : Fin 2).succ‖ = 3 / 2 := by
    norm_num [w, u, v₂, v₁, advance, v₀, hleft₀, Real.norm_eq_abs]
  have h₂₁ : ‖v₂ 1 - w 2 (1 : Fin 2).succ‖ = 2 := by
    norm_num [w, u, v₂, v₁, advance, v₀, hleft₀, hleft₁, Real.norm_eq_abs]
  refine ⟨hdefect, by simp [v₀], le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (h₁ i).le
  · exact (h₁ 0).ge.trans (norm_le_pi_norm (fun i : Fin 2 => v₁ i - w 1 i.succ) 0)
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    fin_cases i
    · change ‖v₂ 0 - w 2 (0 : Fin 2).succ‖ ≤ 2
      rw [h₂₀]
      norm_num
    · exact h₂₁.le
  · exact h₂₁.ge.trans (norm_le_pi_norm (fun i : Fin 2 => v₂ i - w 2 i.succ) 1)

/- Client of the public theorem: the constant solution with exact inflow of `7` has
zero Taylor defect, and its error bound applies at time zero and at `t₁ = T = 1`. -/
example (v : ℕ → Fin 2 → ℝ) (hin : ∀ n, v n 0 = 7) (hinit : v 0 1 = 97)
    (hstep : ∀ n (i : Fin 1), v (n + 1) i.succ = v n i.castSucc) :
    ‖fun i : Fin 1 => v 0 i.succ - 7‖ ≤ 90 ∧ ‖fun i : Fin 1 => v 1 i.succ - 7‖ ≤ 90 := by
  have hE : ‖fun i : Fin 1 => v 0 i.succ - 7‖ ≤ 90 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 90)).2
    intro i
    fin_cases i
    change ‖v 0 1 - 7‖ ≤ 90
    norm_num [hinit, Real.norm_eq_abs]
  have h := finite_pipe_upwind_error (N := 1) (by decide) (ℓ := 1) (T := 1) (dt := 1)
    (a := 1) (Btt := 0) (Bxx := 0) (ε₀ := 90) (u := fun _ => 7) (v := v)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    contDiff_const.contDiffOn (by simp) (by simp [iteratedDerivWithin_const])
    (by simp [iteratedDerivWithin_const]) (by norm_num)
    (fun n _ => hin n) (fun n _ i => by simpa using hstep n i) hE
  exact ⟨by simpa using h.2 0 (by norm_num), by simpa using h.2 1 (by norm_num)⟩
