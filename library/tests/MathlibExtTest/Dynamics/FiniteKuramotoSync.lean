/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.FiniteKuramotoSync
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for finite Kuramoto synchronization

`MathlibExtTest.Dynamics.FiniteKuramotoSync.two_cohesive` specializes positive invariance to
two oscillators with distinct natural frequencies `0` and `1/4`, coupling `1` and cohesive
angle `π/6`. `MathlibExtTest.Dynamics.FiniteKuramotoSync.two_pairwise_exp_sync` derives
exponential convergence of their real phase difference to the difference of locked offsets.
Both results apply to any solution starting in the cohesive arc.

The private definition `MathlibExtTest.Dynamics.FiniteKuramotoSync.twoOmega` specifies the
frequencies. The private lemmas `MathlibExtTest.Dynamics.FiniteKuramotoSync.two_spread`,
`MathlibExtTest.Dynamics.FiniteKuramotoSync.two_angle` and
`MathlibExtTest.Dynamics.FiniteKuramotoSync.two_coupling` check the strict hypotheses.
-/

public section

namespace MathlibExtTest.Dynamics.FiniteKuramotoSync

open WantedExt.Dynamics.FiniteKuramotoSync

private noncomputable def twoOmega (i : Fin 2) : ℝ := (i.val : ℝ) / 4

private lemma two_spread : freqSpread 2 twoOmega = 1 / 4 := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    apply ciSup_le
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [twoOmega]
  · have h₁ := le_ciSup (Set.finite_range (fun j => |twoOmega 0 - twoOmega j|)).bddAbove
      (1 : Fin 2)
    have h₂ := le_ciSup (Set.finite_range (fun i => ⨆ j, |twoOmega i - twoOmega j|)).bddAbove
      (0 : Fin 2)
    change (1 : ℝ) / 4 ≤ ⨆ i, ⨆ j, |twoOmega i - twoOmega j|
    convert h₁.trans h₂ using 1
    norm_num [twoOmega]

private lemma two_angle : 0 < Real.pi / 6 ∧ Real.pi / 6 < Real.pi / 2 := by
  constructor <;> linarith [Real.pi_pos]

private lemma two_coupling : freqSpread 2 twoOmega / Real.sin (Real.pi / 6) < 1 := by
  rw [two_spread, Real.sin_pi_div_six]
  norm_num

/-- `MathlibExtTest.Dynamics.FiniteKuramotoSync.two_cohesive` gives positive invariance for
two oscillators with distinct natural frequencies. -/
theorem two_cohesive (θ : ℝ → Fin 2 → ℝ)
    (hθ : IsKuramotoSolution 2 (fun i => (i.val : ℝ) / 4) 1 θ)
    (h₀ : θ 0 ∈ cohesiveArc 2 (Real.pi / 6)) (t : ℝ) (ht : 0 ≤ t) :
    θ t ∈ cohesiveArc 2 (Real.pi / 6) := by
  exact (kuramotoField_cohesive_exp_sync 2 le_rfl twoOmega 1 (Real.pi / 6)
    two_angle two_coupling).1 θ hθ h₀ t ht

/-- `MathlibExtTest.Dynamics.FiniteKuramotoSync.two_pairwise_exp_sync` gives exponential
convergence of the real phase difference to a locked phase difference. -/
theorem two_pairwise_exp_sync (θ : ℝ → Fin 2 → ℝ)
    (hθ : IsKuramotoSolution 2 (fun i => (i.val : ℝ) / 4) 1 θ)
    (h₀ : θ 0 ∈ cohesiveArc 2 (Real.pi / 6)) :
    ∃ Ω : ℝ, ∃ φ : Fin 2 → ℝ, IsPhaseLocked 2 (fun i => (i.val : ℝ) / 4) 1 Ω φ ∧
      ∃ C lam : ℝ, 0 ≤ C ∧ 0 < lam ∧ ∀ t : ℝ, 0 ≤ t →
        |(θ t 1 - θ t 0) - (φ 1 - φ 0)| ≤ C * Real.exp (-lam * t) := by
  obtain ⟨Ω, φ, hlocked, C, lam, hC, hlam, hbound⟩ :=
    (kuramotoField_cohesive_exp_sync 2 le_rfl twoOmega 1 (Real.pi / 6)
      two_angle two_coupling).2 θ hθ h₀
  refine ⟨Ω, φ, hlocked, 2 * C, lam, by linarith, hlam, ?_⟩
  intro t ht
  have h₁ := hbound t ht 1
  have h₂ := hbound t ht 0
  have htriangle := abs_sub (θ t 1 - Ω * t - φ 1) (θ t 0 - Ω * t - φ 0)
  rw [show (θ t 1 - Ω * t - φ 1) - (θ t 0 - Ω * t - φ 0) =
    (θ t 1 - θ t 0) - (φ 1 - φ 0) by ring] at htriangle
  linarith

end MathlibExtTest.Dynamics.FiniteKuramotoSync
