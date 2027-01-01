/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalHoldingKernel
import Mathlib.Tactic

/-! # Holding in the four-cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.3, Lemma 2.55 p. 39 concerns absolute eigenvalues.
The four-cycle example verifies two distinct signed centered endpoints and the optimum at a
one-third hold rather than a one-half hold. -/

open Matrix Finset MathlibExt.Probability.OptimalHolding MathlibExt.Combinatorics.SpectralExpander

private abbrev V := Bool × Bool
private noncomputable def P : Matrix V V ℝ := fun i j ↦ if i.1 = j.1 then 0 else 1 / 2
private def sign (b : Bool) : ℝ := if b then 1 else -1
private lemma symP : P.IsSymm := by ext i j; simp [P, eq_comm]
private lemma row : P ∈ rowStochastic ℝ V := by
  rw [mem_rowStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
  · unfold P; split <;> norm_num
  · cases a <;> norm_num [P, Fintype.sum_prod_type]

private lemma ends : Extremes P (-1) 0 := by
  have nz (g : V → ℝ) (h : g (true, true) = 1) : g ≠ 0 := by intro z; simp [z] at h
  refine ⟨⟨fun i ↦ sign i.1, nz _ rfl, by simp [Fintype.sum_prod_type, sign], ?_⟩,
    ⟨fun i ↦ sign i.2, nz _ rfl, by simp [Fintype.sum_prod_type, sign], ?_⟩, ?_⟩
  · funext ⟨a, b⟩; cases a <;> norm_num [P, sign, mulVec, dotProduct, Fintype.sum_prod_type]
  · funext ⟨a, b⟩; cases a <;> norm_num [P, sign, mulVec, dotProduct, Fintype.sum_prod_type]
  · rintro r ⟨x, hx, hc, he⟩
    have eq : P ^ 2 + P = Matrix.of (fun _ _ : V ↦ (1 / 2 : ℝ)) := by
      ext ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases c <;>
        norm_num [P, sq, Matrix.mul_apply, Fintype.sum_prod_type]
    have z := congrArg (fun A : Matrix V V ℝ ↦ A *ᵥ x) eq
    simp only [add_mulVec, sq, ← mulVec_mulVec, he, mulVec_smul, smul_smul] at z
    have y : Matrix.of (fun _ _ : V ↦ (1 / 2 : ℝ)) *ᵥ x = 0 := by
      funext i; simp [mulVec, dotProduct, ← mul_sum, hc]
    rw [y] at z
    have v : (r * (r + 1)) • x = 0 := by rw [mul_add, mul_one, add_smul]; exact z
    rcases mul_eq_zero.mp ((smul_eq_zero.mp v).resolve_right hx) with h | h <;>
      constructor <;> linarith

example : best (-1) 0 = 2 / 3 ∧ factor (-1) 0 (1 / 2) = 1 / 2 ∧ factor (-1) 0 (2 / 3) = 1 / 3 := by
  norm_num [best, factor]

example : IsLeast {b : ℝ | 0 ≤ b ∧ IsSpectralBound (held P (2 / 3)) b} (1 / 3) := by
  have h := sharp row symP ends (show (2 / 3 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  norm_num [factor] at h; exact h

example : best (1 / 4) (3 / 4) = 1 ∧ factor (1 / 4) (3 / 4) 1 = 3 / 4 := by norm_num [best, factor]
example : factor (-1 / 2) (-1 / 2) (best (-1 / 2) (-1 / 2)) = 0 := by norm_num [best, factor]

example : IsLeast {b : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b ∧ IsSpectralBound (held P s) b}
    (1 / 3) := by
  have h := optimum row symP ends; norm_num at h; exact h

-- The two-state identity has two disconnected components. Every centered mode has value one.
example : Extremes (1 : Matrix Bool Bool ℝ) 1 1 := by
  have mode : Mode (1 : Matrix Bool Bool ℝ) 1 := by
    refine ⟨sign, ?_, by simp [sign], by simp⟩
    intro h
    have htrue := congrFun h true
    norm_num [sign] at htrue
  refine ⟨mode, mode, ?_⟩
  rintro r ⟨x, hx, _, he⟩
  rw [one_mulVec] at he
  have h : (r - 1) • x = 0 := by rw [sub_smul, one_smul, ← he, sub_self]
  have hr := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hx)
  exact ⟨hr.ge, hr.le⟩

-- On a singleton the centered subspace is zero for every holding rate.
example (s : ℝ) : IsLeast {b : ℝ | 0 ≤ b ∧
    IsSpectralBound (held (1 : Matrix Unit Unit ℝ) s) b} 0 :=
  MathlibExt.Probability.OptimalHolding.trivial _ s
