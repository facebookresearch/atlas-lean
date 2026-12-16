/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.ForcedNeuralOscillatorChain
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the forced neural oscillator chain

The rostral convention of `predecessor`, a trajectory the solution predicate accepts, so
that it is satisfiable, one it rejects because the activation response does not vanish, and
a two-oscillator pair that the predicate accepts without the predecessor coupling and
rejects with it.
-/

namespace DomainsTest.Biology.Physiology.ForcedNeuralOscillatorChain

open WantedExt.Biology.ForcedNeuralOscillatorChainWanted

/-! ## The rostral end has no predecessor -/

example (x : Fin 3 → ℝ → ℝ) (t : ℝ) : predecessor x 0 t = 0 := rfl

example (x : Fin 3 → ℝ → ℝ) (t : ℝ) : predecessor x 1 t = x 0 t := rfl

example (x : Fin 3 → ℝ → ℝ) (t : ℝ) : predecessor x 2 t = x 1 t := rfl

/-! ## A solution and a nonsolution

One oscillator on `[0, 1]` with unit time constants, `θo = 1/2` and every other coefficient
zero. Both shifted responses then vanish identically, since `lambdaE = lambdaI = 0` makes each
a difference of two equal sigmoid values, and the activation response is the constant
`(1 - θo) / 2 = 1/4`, since `gθ = 0`. So `E = I = 0` solves the first two equations, and `θ`
relaxes from `1` to `3/4` as `θ t = 3/4 + (1/4) e^{-t}`. -/

private noncomputable def chain :=
  forcedNeuralOscillatorChain 1 le_rfl 1 one_pos 1 1 1 one_pos one_pos one_pos
    (1 / 2) ⟨by norm_num, by norm_num⟩ 0 0 0 0 0 0 0 0 0 0 0 0
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => continuousOn_const) (fun _ => continuousOn_const)

private theorem derivWithin_eq {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : derivWithin f (Set.Icc 0 1) t = f' :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)

private theorem hasDerivAt_relaxation (t : ℝ) :
    HasDerivAt (fun t : ℝ => 3 / 4 + 1 / 4 * Real.exp (-t))
      (1 / 4 * (Real.exp (-t) * -1)) t :=
  (((hasDerivAt_id t).neg.exp).const_mul (1 / 4 : ℝ)).const_add (3 / 4 : ℝ)

example :
    chain.1 (fun _ _ => 0) (fun _ _ => 0) (fun _ t => 3 / 4 + 1 / 4 * Real.exp (-t)) := by
  refine (chain.2 _ _ _).mpr ⟨fun i => ⟨contDiffOn_const, contDiffOn_const, ?_⟩,
    fun i t ht => ⟨?_, ?_, ?_⟩, fun i => ⟨rfl, rfl, ?_⟩⟩
  · exact ContDiff.contDiffOn (by fun_prop)
  · rw [derivWithin_eq (hasDerivAt_const t (0 : ℝ)) ht]
    simp
  · rw [derivWithin_eq (hasDerivAt_const t (0 : ℝ)) ht]
    simp
  · rw [derivWithin_eq (hasDerivAt_relaxation t) ht]
    simp [Real.tanh_zero]
    ring
  · norm_num

example : ¬ chain.1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) := by
  intro h
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hθ := (((chain.2 _ _ _).mp h).2.1 0 0 ht).2.2
  rw [derivWithin_eq (hasDerivAt_const (0 : ℝ) (1 : ℝ)) ht] at hθ
  simp [Real.tanh_zero] at hθ
  norm_num at hθ

/-! ## The predecessor coupling

Two oscillators on `[0, 1]`, unit time constants, `θo = 1/2`, `lambdaE = lambdaI = 1` and
every other coefficient zero except the predecessor weight `b`, with the rostral oscillator
driven by the constant input `log 3`. Then `σE (log 3) = 3/4 - 1/2 = 1/4`, so the rostral
activity obeys `E₀' = 1/4 - (5/4) E₀` and `E₀ t = (1/5)(1 - e^{-(5/4)t})` from `E₀ 0 = 0`,
while the caudal oscillator receives `b * E₀`. The chain accepts the trajectory with the
caudal oscillator at rest when `b = 0` and rejects it when `b = 1`, since `σE` is injective
and `E₀ 1 > 0`. -/

private noncomputable def coupledInput : Fin 2 → ℝ → ℝ := ![fun _ => Real.log 3, fun _ => 0]

private noncomputable def coupledChain (b : ℝ) :=
  forcedNeuralOscillatorChain 2 (by norm_num) 1 one_pos 1 1 1 one_pos one_pos one_pos
    (1 / 2) ⟨by norm_num, by norm_num⟩ 0 b 0 0 0 0 1 1 0 0 0 0
    coupledInput (fun _ _ => 0) (fun i => by fin_cases i <;> exact continuousOn_const)
    (fun _ => continuousOn_const)

private noncomputable def coupledActivity : Fin 2 → ℝ → ℝ :=
  ![fun t => 1 / 5 * (1 - Real.exp (-(5 / 4) * t)), fun _ => 0]

private noncomputable def coupledRelaxation : Fin 2 → ℝ → ℝ :=
  fun _ t => 3 / 4 + 1 / 4 * Real.exp (-t)

private theorem coupledActivity_zero :
    coupledActivity 0 = fun t => 1 / 5 * (1 - Real.exp (-(5 / 4) * t)) := rfl

private theorem coupledActivity_one : coupledActivity 1 = fun _ => 0 := rfl

private theorem sigmoid_log_three : Real.sigmoid (Real.log 3) = 3 / 4 := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

private theorem derivWithin_coupledActivity_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (coupledActivity 0) (Set.Icc 0 1) t = 1 / 4 * Real.exp (-(5 / 4) * t) := by
  refine derivWithin_eq ?_ ht
  have h := ((((hasDerivAt_id t).const_mul (-(5 / 4) : ℝ)).exp).const_sub 1).const_mul (1 / 5 : ℝ)
  simp only [id] at h
  rw [coupledActivity_zero]
  exact h.congr_deriv (by ring)

private theorem derivWithin_coupledActivity_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (coupledActivity 1) (Set.Icc 0 1) t = 0 := by
  rw [coupledActivity_one]
  exact derivWithin_eq (hasDerivAt_const t (0 : ℝ)) ht

private theorem derivWithin_coupledRelaxation (i : Fin 2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (coupledRelaxation i) (Set.Icc 0 1) t = 1 / 4 * (Real.exp (-t) * -1) :=
  derivWithin_eq (hasDerivAt_relaxation t) ht

private theorem derivWithin_const_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 1) t = 0 :=
  derivWithin_eq (hasDerivAt_const t (0 : ℝ)) ht

example : (coupledChain 0).1 coupledActivity (fun _ _ => 0) coupledRelaxation := by
  refine (coupledChain 0).2 _ _ _ |>.mpr ⟨fun i => ⟨?_, contDiffOn_const, ?_⟩,
    fun i t ht => ⟨?_, ?_, ?_⟩, fun i => ⟨?_, rfl, ?_⟩⟩
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, coupledActivity_zero,
        coupledActivity_one]
    · exact ContDiff.contDiffOn (by fun_prop)
    · exact contDiffOn_const
  · exact ContDiff.contDiffOn
      (show ContDiff ℝ 1 fun s : ℝ => 3 / 4 + 1 / 4 * Real.exp (-s) by fun_prop)
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [derivWithin_coupledActivity_zero ht]
      simp [coupledActivity_zero, coupledInput, predecessor, sigmoid_log_three]
      ring
    · rw [derivWithin_coupledActivity_one ht]
      simp [coupledActivity_zero, coupledActivity_one, coupledInput, predecessor]
  · rw [derivWithin_const_zero ht]
    simp
  · rw [derivWithin_coupledRelaxation i ht]
    simp [coupledRelaxation, Real.tanh_zero]
    ring
  · fin_cases i <;> simp [coupledActivity_zero, coupledActivity_one]
  · norm_num [coupledRelaxation]

example : ¬ (coupledChain 1).1 coupledActivity (fun _ _ => 0) coupledRelaxation := by
  intro h
  have ht : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hE := ((((coupledChain 1).2 _ _ _).mp h).2.1 1 1 ht).1
  rw [derivWithin_coupledActivity_one ht] at hE
  simp [coupledActivity_zero, coupledActivity_one, coupledInput, predecessor] at hE
  have hx : Real.sigmoid (5⁻¹ * (1 - Real.exp (-(5 / 4)))) = Real.sigmoid 0 := by
    rw [Real.sigmoid_zero]; linarith
  have hzero : (5 : ℝ)⁻¹ * (1 - Real.exp (-(5 / 4))) = 0 := Real.sigmoid_inj.mp hx
  have hlt : Real.exp (-(5 / 4 : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_zero] at hlt
  linarith

end DomainsTest.Biology.Physiology.ForcedNeuralOscillatorChain
