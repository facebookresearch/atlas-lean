/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Capture in an ideal settler

A rectangular basin of positive length `L`, width `W` and depth `H`, with positive
volumetric flow `Q`, has uniform horizontal plug-flow speed `u = Q / (W * H)` and
no vertical mixing. A particle's signed downward terminal velocity `vₜ` is constant.
Floor contact counts from entry through the outlet, including both endpoints.
The theorem gives the criterion for capture at a positive entry height and the
surface overflow rate `Q / (W * L)` required to capture at every height in `[0, H]`.

For a sphere of radius `a > 0` in fluid of density `ρf > 0` and dynamic viscosity
`μ > 0`, the particle Reynolds number `2 * a * ρf * |vₜ| / μ` is a diagnostic
for creeping flow, not a hypothesis or an error bound for this kinematic model.
No settling-speed law, hindered settling or turbulent settling is modeled.

## References

- The Catholic University of America, *Environmental Processes* (CEE 466/566),
  Module 8, “Settling”, §3, “Discrete settling in an ideal basin”, derivation
  “Why only the overflow rate matters”, steps 1–4, and §2, “The drag coefficient
  and the Reynolds number”.
  <https://hydroscholar.com/cee466-566-environmental-processes/module-08-settling/>
-/

namespace Domains.Physics.FluidMechanics.IdealSettler

/-- **Floor contact in an ideal settler.** This predicate means `0 ≤ t`,
`u * t ≤ L`, and `z₀ - vₜ * t = 0`. For `L > 0` and `u > 0`, these conditions
say that a particle entering at height `z₀` reaches the floor at time `t`,
from entry through the outlet `u * t = L`, including both endpoints. The model
uses uniform horizontal speed `u` and constant signed downward velocity `vₜ`,
with no vertical mixing. The predicate itself does not require `L > 0` or `u > 0`. -/
@[expose] public def FloorContact (L u vₜ z₀ t : ℝ) : Prop :=
  0 ≤ t ∧ u * t ≤ L ∧ z₀ - vₜ * t = 0

/-- **Capture in an ideal settler.** Let `L`, `W`, `H` and `Q` be positive real
length, width, depth and volumetric flow. With uniform horizontal plug flow
at speed `u = Q / (W * H)` and no vertical mixing, the outlet time is `T = L / u`.
The particle has constant signed downward terminal velocity `vₜ`. It is captured
when its trajectory first contacts the floor at some `t ≥ 0` with `u * t ≤ L`.
A particle entering at height zero contacts the floor at `t = 0`. For each
`z₀ ∈ (0, H]`, capture is equivalent to `z₀ ≤ vₜ * T`; if equality holds,
contact occurs exactly at `t = T` and not earlier. All `z₀ ∈ [0, H]` are captured
if and only if the overflow rate `Q / (W * L)` is at most `vₜ`. If `vₜ < 0`,
no positive entry height in `(0, H]` is captured.

Source: The Catholic University of America, *Environmental Processes*
(CEE 466/566), Module 8, “Settling”, §3, “Discrete settling in an ideal basin”,
derivation “Why only the overflow rate matters”, steps 1–4. The signed-velocity
and initial-contact conventions are explicit here. -/
public theorem capture_in_ideal_settler {L W H Q vₜ : ℝ}
    (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) (hQ : 0 < Q) :
    let u := Q / (W * H)
    let T := L / u
    let Captured (z₀ : ℝ) := ∃ t, FloorContact L u vₜ z₀ t
    FloorContact L u vₜ 0 0 ∧
      (∀ z₀ ∈ Set.Ioc 0 H, Captured z₀ ↔ z₀ ≤ vₜ * T) ∧
      (∀ z₀ ∈ Set.Ioc 0 H, z₀ = vₜ * T → ∀ t, FloorContact L u vₜ z₀ t ↔ t = T) ∧
      ((∀ z₀ ∈ Set.Icc 0 H, Captured z₀) ↔ Q / (W * L) ≤ vₜ) ∧
      (vₜ < 0 → ∀ z₀ ∈ Set.Ioc 0 H, ¬ Captured z₀) := by
  intro u T Captured
  have hu : 0 < u := div_pos hQ (mul_pos hW hH)
  have hT : 0 < T := div_pos hL hu
  have hTx : u * T = L := by
    dsimp only [T]
    rw [mul_comm, div_mul_cancel₀ _ hu.ne']
  have hzero : FloorContact L u vₜ 0 0 := by simp [FloorContact, hL.le]
  have hpositive (z₀ : ℝ) (hz₀ : 0 < z₀) : Captured z₀ ↔ z₀ ≤ vₜ * T := by
    constructor
    · rintro ⟨t, ht, hx, hz⟩
      have hzt : z₀ = vₜ * t := sub_eq_zero.mp hz
      have hv : 0 < vₜ := pos_of_mul_pos_left (hzt ▸ hz₀) ht
      have htT : t ≤ T := le_of_mul_le_mul_left (by rwa [hTx]) hu
      rw [hzt]
      exact mul_le_mul_of_nonneg_left htT hv.le
    · intro hz
      have hv : 0 < vₜ := pos_of_mul_pos_left (hz₀.trans_le hz) hT.le
      have htT : z₀ / vₜ ≤ T := (div_le_iff₀ hv).2 (by rwa [mul_comm T])
      refine ⟨z₀ / vₜ, (div_pos hz₀ hv).le, ?_, ?_⟩
      · rw [← hTx]
        exact mul_le_mul_of_nonneg_left htT hu.le
      · rw [mul_comm vₜ, div_mul_cancel₀ _ hv.ne', sub_self]
  have htop : H ≤ vₜ * T ↔ Q / (W * L) ≤ vₜ := by
    have hrate : H / T = Q / (W * L) := by
      dsimp only [T, u]
      field_simp [hL.ne', hW.ne', hH.ne', hQ.ne']
    rw [← hrate, div_le_iff₀ hT]
  refine ⟨hzero, fun z₀ hz₀ ↦ hpositive z₀ hz₀.1, ?_, ?_, ?_⟩
  · intro z₀ hz₀ hcrit t
    constructor
    · intro ⟨_, _, hz⟩
      have hv : 0 < vₜ := pos_of_mul_pos_left (hcrit ▸ hz₀.1) hT.le
      exact mul_left_cancel₀ hv.ne' ((sub_eq_zero.mp hz).symm.trans hcrit)
    · rintro rfl
      exact ⟨hT.le, hTx.le, sub_eq_zero.mpr hcrit⟩
  · rw [← htop]
    constructor
    · intro h
      exact (hpositive H hH).mp (h H ⟨hH.le, le_rfl⟩)
    · intro h z₀ hz₀
      rcases hz₀.1.eq_or_lt with hfloor | habove
      · exact ⟨0, hfloor.symm ▸ hzero⟩
      · exact (hpositive z₀ habove).mpr (hz₀.2.trans h)
  · intro hv z₀ hz₀ hc
    exact (not_lt_of_ge ((hpositive z₀ hz₀.1).mp hc))
      ((mul_neg_of_neg_of_pos hv hT).trans hz₀.1)

end Domains.Physics.FluidMechanics.IdealSettler
