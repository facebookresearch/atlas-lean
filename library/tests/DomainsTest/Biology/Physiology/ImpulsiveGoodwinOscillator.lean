/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.ImpulsiveGoodwinOscillator
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the continuously forced impulsive Goodwin oscillator

The matrices `A`, `B`, `C` and `D` are evaluated on states with distinct coordinates, with the
distinct parameters `b₁ = 2`, `b₂ = 3`, `b₃ = 5`, `g₁ = 7` and `g₂ = 11` in `A`.

The model is instantiated at the distinct rates `b₁ = 1`, `b₂ = 2` and `b₃ = 3`, the gains
`g₁ = 0` and `g₂ = 5`, the constant input `β ≡ 6`, the frequency modulation
`Φ z = 1/2 + min (max (z - 1) 0) (1/2)`, nondecreasing with values in `[1/2, 1]`, and the
amplitude modulation `F z = 2 - min (max (z - 1) 0) 1`, nonincreasing with values in `[1, 2]`.
So `Φ 2 = 1` and `F 2 = 1`, while `Φ z = 1/2` and `F z = 2` at every level `z ≤ 1`.

`periodicSolution` exhibits a solution of this instance: the firing times `τ k = k`, the unit
pulse weights, LH at `0`, testosterone at its equilibrium `β / b₃ = 2`, and GnRH
`s e^{⌈t⌉ - t}` with `s = 1 / (e - 1)`. Between pulses GnRH decays at rate `b₁`, it is
left-continuous at the firing times, and each pulse raises it by the unit weight, since
`s e = s + 1`. The firing times and weights are read from the testosterone level `2`, at which
the modulation functions differ from their values at the GnRH and LH levels.

`not_isSolution_const` shows that a trajectory constant in time is never a solution: the pulse
at the first firing time has weight at least `1`, so the trajectory must jump there.
-/

namespace DomainsTest.Biology.Physiology.ImpulsiveGoodwinOscillator

open WantedExt.Biology.ImpulsiveGoodwinOscillatorWanted
open Filter Set Topology
open scoped NNReal

/-! ### The matrices -/

private theorem A_mulVec_sample :
    (A 2 3 5 7 11).mulVec ![1, 2, 3] = ![-2, 1, 7] := by
  ext i
  fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

private theorem B_mulVec_sample : B.mulVec ![13] = ![13, 0, 0] := by
  ext i
  fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]

private theorem C_mulVec_sample : C.mulVec ![1, 2, 3] = ![3] := by
  ext i
  fin_cases i
  simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem D_mulVec_sample : D.mulVec ![13] = ![0, 0, 13] := by
  ext i
  fin_cases i <;> simp [D, C, Matrix.mulVec, dotProduct]

/-! ### The instance -/

private noncomputable def freqMod (z : ℝ) : ℝ := 1 / 2 + min (max (z - 1) 0) (1 / 2)

private noncomputable def ampMod (z : ℝ) : ℝ := 2 - min (max (z - 1) 0) 1

private theorem freqMod_continuous : Continuous freqMod :=
  continuous_const.add
    (((continuous_id.sub continuous_const).max continuous_const).min continuous_const)

private theorem freqMod_monotone : Monotone freqMod := by
  intro a b hab
  unfold freqMod
  gcongr

private theorem freqMod_bounds : ∃ l u : ℝ, 0 < l ∧ ∀ z : ℝ, l ≤ freqMod z ∧ freqMod z ≤ u := by
  refine ⟨1 / 2, 1, by norm_num, fun z => ⟨?_, ?_⟩⟩
  · have := le_min (le_max_right (z - 1) 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    unfold freqMod
    linarith
  · have := min_le_right (max (z - 1) 0) (1 / 2 : ℝ)
    unfold freqMod
    linarith

private theorem ampMod_continuous : Continuous ampMod :=
  continuous_const.sub
    (((continuous_id.sub continuous_const).max continuous_const).min continuous_const)

private theorem ampMod_antitone : Antitone ampMod := by
  intro a b hab
  unfold ampMod
  gcongr

private theorem ampMod_lower (z : ℝ) : 1 ≤ ampMod z := by
  have := min_le_right (max (z - 1) 0) (1 : ℝ)
  unfold ampMod
  linarith

private theorem ampMod_bounds : ∃ l u : ℝ, 0 < l ∧ ∀ z : ℝ, l ≤ ampMod z ∧ ampMod z ≤ u := by
  refine ⟨1, 2, one_pos, fun z => ⟨ampMod_lower z, ?_⟩⟩
  have := le_min (le_max_right (z - 1) 0) (zero_le_one : (0 : ℝ) ≤ 1)
  unfold ampMod
  linarith

private theorem freqMod_two : freqMod 2 = 1 := by
  norm_num [freqMod, max_def, min_def]

private theorem ampMod_two : ampMod 2 = 1 := by
  norm_num [ampMod, max_def, min_def]

/-- The instance: rates `1, 2, 3`, gains `0, 5`, input `β ≡ 6`, modulation `freqMod` and
`ampMod`. -/
private noncomputable def model :=
  continuouslyForcedImpulsiveGoodwinOscillator 1 2 3 0 5 (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (fun _ => 6) freqMod ampMod continuous_const
    (fun _ => by norm_num) freqMod_continuous freqMod_monotone freqMod_bounds ampMod_continuous
    ampMod_antitone ampMod_bounds

/-! ### A periodic solution -/

private theorem exp_one_sub_one_pos : 0 < Real.exp 1 - 1 := by
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

/-- The pre-pulse GnRH level `1 / (e - 1)` of the periodic solution. -/
private noncomputable def s₀ : ℝ := 1 / (Real.exp 1 - 1)

private theorem s₀_pos : 0 < s₀ := div_pos one_pos exp_one_sub_one_pos

private theorem s₀_mul_exp_one : s₀ * Real.exp 1 = s₀ + 1 := by
  have h := exp_one_sub_one_pos.ne'
  unfold s₀
  field_simp
  ring

/-- The periodic trajectory: GnRH `s₀ e^{⌈t⌉ - t}`, LH `0` and testosterone `2`. -/
private noncomputable def traj (t : ℝ) : Concentrations :=
  ![⟨s₀ * Real.exp (⌈t⌉ - t), mul_nonneg s₀_pos.le (Real.exp_pos _).le⟩, 0, 2]

private theorem realState_traj (t : ℝ) :
    realState (traj t) = ![s₀ * Real.exp (⌈t⌉ - t), 0, 2] := by
  ext i
  fin_cases i
  · rfl
  · simp [realState, traj]
  · simp [realState, traj]

private theorem realState_traj_natCast (k : ℕ) : realState (traj k) = ![s₀, 0, 2] := by
  rw [realState_traj, Int.ceil_natCast]
  simp

private theorem output_traj (t : ℝ) : (C.mulVec (realState (traj t))) 0 = 2 := by
  rw [realState_traj]
  simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- On `(n - 1, n]` the ceiling is `n`. -/
private theorem ceil_eq_of_mem {n : ℤ} {y : ℝ} (h₁ : (n : ℝ) - 1 < y) (h₂ : y ≤ n) :
    ⌈y⌉ = n :=
  Int.ceil_eq_iff.2 ⟨h₁, h₂⟩

private theorem continuous_profile (c : ℝ) :
    Continuous fun y : ℝ => (![s₀ * Real.exp (c - y), 0, 2] : Fin 3 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))
  · exact continuous_const
  · exact continuous_const

private theorem periodicSolution :
    model.1 0 (traj 0) traj (fun k => (k : ℝ)) (fun _ => 1) := by
  refine (model.2 _ _ _ _ _).2 ⟨by simp, rfl, ?_, fun k => ⟨?_, ?_⟩, fun k => ?_, fun k => ?_⟩
  · -- Between pulses: GnRH decays at rate `b₁ = 1`, LH and testosterone are at rest.
    intro t ht hk
    have hlo : (⌈t⌉ : ℝ) - 1 < t := by
      have := Int.ceil_lt_add_one t
      linarith
    have hhi : t < ⌈t⌉ := by
      refine lt_of_le_of_ne (Int.le_ceil t) fun h => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.ceil_pos.2 ht).le
      exact hk n (by rw [h, hn]; simp)
    have hev : (fun y => realState (traj y)) =ᶠ[𝓝 t]
        fun y => (![s₀ * Real.exp (⌈t⌉ - y), 0, 2] : Fin 3 → ℝ) := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
      rw [realState_traj, ceil_eq_of_mem hy.1 hy.2.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    rw [realState_traj]
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · show HasDerivAt (fun y => s₀ * Real.exp (⌈t⌉ - y)) _ t
      refine ((hasDerivAt_id' t).const_sub (⌈t⌉ : ℝ)).exp.const_mul s₀ |>.congr_deriv ?_
      simp [A, D, C]
    · show HasDerivAt (fun _ => (0 : ℝ)) _ t
      refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [A, D, C]
    · show HasDerivAt (fun _ => (2 : ℝ)) _ t
      refine (hasDerivAt_const t (2 : ℝ)).congr_deriv ?_
      simp [A, D, C]
      norm_num
  · -- Left-continuity at the firing time `k`.
    rw [realState_traj_natCast]
    have hev : (fun y => (![s₀ * Real.exp (k - y), 0, 2] : Fin 3 → ℝ)) =ᶠ[𝓝[<] (k : ℝ)]
        fun y => realState (traj y) := by
      filter_upwards [Ioo_mem_nhdsLT (show (k : ℝ) - 1 < k by linarith)] with y hy
      rw [realState_traj, ceil_eq_of_mem (n := k) (by simpa using hy.1) (by simpa using hy.2.le)]
      simp
    refine Tendsto.congr' hev (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    convert (continuous_profile k).tendsto (k : ℝ) using 2
    simp
  · -- The jump by the unit weight at the firing time `k`.
    rw [realState_traj_natCast]
    have hev : (fun y => (![s₀ * Real.exp ((k + 1 : ℝ) - y), 0, 2] : Fin 3 → ℝ))
        =ᶠ[𝓝[>] (k : ℝ)] fun y => realState (traj y) := by
      filter_upwards [Ioo_mem_nhdsGT (show (k : ℝ) < k + 1 by linarith)] with y hy
      rw [realState_traj, ceil_eq_of_mem (n := k + 1) (by push_cast; linarith [hy.1])
        (by push_cast; exact hy.2.le)]
      simp
    refine Tendsto.congr' hev (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    convert (continuous_profile ((k : ℝ) + 1)).tendsto (k : ℝ) using 2
    ext i
    fin_cases i
    · simp [B, s₀_mul_exp_one]
    · simp [B]
    · simp [B]
  · -- The firing law: the next firing time comes `Φ 2 = 1` later.
    rw [output_traj, freqMod_two]
    push_cast
    ring
  · -- The pulse weight is `F 2 = 1`.
    rw [output_traj, ampMod_two]

/-! ### A rejected trajectory -/

private theorem not_isSolution_const (t₀ : ℝ) (x₀ : Concentrations) (τ weights : ℕ → ℝ) :
    ¬ model.1 t₀ x₀ (fun _ => x₀) τ weights := by
  rw [model.2]
  rintro ⟨-, -, -, hjump, -, hweight⟩
  have hsame : realState x₀ + B.mulVec ![weights 0] = realState x₀ :=
    tendsto_nhds_unique (hjump 0).2 tendsto_const_nhds
  have h0 := congrFun hsame 0
  simp [B] at h0
  have := ampMod_lower ((C.mulVec (realState x₀)) 0)
  rw [← hweight 0, h0] at this
  norm_num at this

end DomainsTest.Biology.Physiology.ImpulsiveGoodwinOscillator
