/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.FiniteSquareWell.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The energy and phase coordinates of a finite well

## i. Overview

The physical open energy band maps bijectively to the open phase interval below the depth
phase. The kinetic energy above the well bottom is quadratic in that phase.
-/

open Set Filter Real WantedExt.Physics

namespace FiniteSquareWell

/-- The energy corresponding to a dimensionless interior phase `z` is
`ħ² z² / (2 m a²) - V₀`.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
@[expose] public noncomputable def energyAtPhase (m ħ a V₀ z : ℝ) : ℝ :=
  ħ ^ 2 / (2 * m * a ^ 2) * z ^ 2 - V₀

private theorem scale_pos {m ħ a : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a) :
    0 < ħ ^ 2 / (2 * m * a ^ 2) := by positivity

/-- For positive `m`, `ħ`, and `a`, converting an energy `E ≥ -V` to phase and back
returns `E`, including at the well bottom `E = -V`.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem energyAtPhase_phase {m ħ a V E : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a)
    (he : 0 ≤ E + V) : energyAtPhase m ħ a V (finiteSquareWellPhase m ħ a V E) = E := by
  simp only [finiteSquareWellPhase, energyAtPhase, div_pow, mul_pow,
    sq_sqrt (mul_nonneg (by positivity : 0 ≤ 2 * m) he)]
  field_simp
  ring

private theorem depth_energy {m ħ a V : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a)
    (hv : 0 < V) : energyAtPhase m ħ a V (finiteSquareWellDepthPhase m ħ a V) = 0 := by
  simpa [finiteSquareWellPhase, finiteSquareWellDepthPhase] using
    energyAtPhase_phase (E := 0) hm hh ha (by simpa using hv.le : 0 ≤ 0 + V)

/-- For positive `m`, `ħ`, and `a` and any fixed `V`, the energy is strictly increasing
as a function of the phase on `0 ≤ z`.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem energyAtPhase_strictMonoOn {m ħ a : ℝ} (V : ℝ) (hm : 0 < m) (hh : 0 < ħ)
    (ha : 0 < a) : StrictMonoOn (energyAtPhase m ħ a V) (Ici 0) := by
  intro z hz y hy h
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hz hy).mpr h) (scale_pos hm hh ha)) V

/-- For positive `m`, `ħ`, `a`, and `V`, a phase strictly between zero and the depth phase
maps to an energy in `(-V, 0)`, and converting that energy back returns the original phase.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem phase_energyAtPhase {m ħ a V z : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a)
    (hv : 0 < V) (hz : z ∈ Ioo 0 (finiteSquareWellDepthPhase m ħ a V)) :
    energyAtPhase m ħ a V z ∈ Ioo (-V) 0 ∧
      finiteSquareWellPhase m ħ a V (energyAtPhase m ħ a V z) = z := by
  have mono := energyAtPhase_strictMonoOn V hm hh ha
  have hq := hz.1.trans hz.2
  have h₁ := mono (Set.mem_Ici.mpr (le_refl 0)) hz.1.le hz.1
  have h₂ := mono hz.1.le hq.le hz.2
  rw [depth_energy hm hh ha hv] at h₂
  have hband : -V < energyAtPhase m ħ a V z := by simpa [energyAtPhase] using h₁
  refine ⟨⟨hband, h₂⟩, mono.injOn ?_ hz.1.le (energyAtPhase_phase hm hh ha (by linarith))⟩
  change 0 ≤ a * √(2 * m * (energyAtPhase m ħ a V z + V)) / ħ
  positivity

/-- For positive `m`, `ħ`, `a`, and `V`, an energy `-V < E < 0` has phase strictly
between zero and the depth phase.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem phase_mem_of_energy {m ħ a V E : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a)
    (hv : 0 < V) (he : E ∈ Ioo (-V) 0) :
    finiteSquareWellPhase m ħ a V E ∈ Ioo 0 (finiteSquareWellDepthPhase m ħ a V) := by
  have hp : 0 < E + V := by linarith [he.1]
  have hz : 0 < finiteSquareWellPhase m ħ a V E := by unfold finiteSquareWellPhase; positivity
  have hq : 0 < finiteSquareWellDepthPhase m ħ a V := by
    unfold finiteSquareWellDepthPhase
    positivity
  refine ⟨hz, ((energyAtPhase_strictMonoOn V hm hh ha).lt_iff_lt hz.le hq.le).mp ?_⟩
  simpa only [energyAtPhase_phase hm hh ha hp.le, depth_energy hm hh ha hv] using he.2

/-- With mass, width and reduced Planck constant fixed and positive, the depth phase
tends to infinity as the depth does.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1,
https://davidtong.org/teaching/quantum-mechanics/. -/
public theorem depthPhase_atTop {m ħ a : ℝ} (hm : 0 < m) (hh : 0 < ħ) (ha : 0 < a) :
    Tendsto (finiteSquareWellDepthPhase m ħ a) atTop atTop := by
  have ht := tendsto_id.const_mul_atTop (show 0 < 2 * m by positivity)
  exact ((Real.tendsto_sqrt_atTop.comp ht).const_mul_atTop ha).atTop_div_const hh

end FiniteSquareWell
