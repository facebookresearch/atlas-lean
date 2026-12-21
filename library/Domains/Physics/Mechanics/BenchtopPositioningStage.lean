/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Benchtop positioning stage with a geared DC motor and incremental encoder

A rotary load is driven through a rigid, lossless gear of constant ratio `G > 0` by a
constant-field DC motor, and an incremental encoder on the motor shaft counts level crossings of
the motor angle. The model fixes the variables, sign conventions, torques and armature equations
of the stage on a time interval `[0, T)` with `0 < T ≤ ∞`.

## Main definitions

* `Domains.Physics.Mechanics.BenchtopPositioningStage`: the stage model, its parameters, inputs,
  trajectories and equations.

## Conventions

`stageTimes T = [0, T)` for `T : EReal`, `0 < T`, so `T = ⊤` is the infinite horizon. The jump
times are the times of `[0, T)` at which an input is not continuous within `[0, T)`; they are finite
in every `[0, b]`, `b < T`, and the inputs have one-sided limits at them (only the right one at
`0`). Derivatives are taken within `[0, T)`, right-hand at `0`, and the balances hold at every time
of `[0, T)` that is not a jump time. The encoder count lies between `⌈(θm t - ℓ) / Δ⌉ - 1` and
`⌊(θm t - ℓ) / Δ⌋` for some level `ℓ`, so `ℓ` and the count at a level are left open.
-/

@[expose] public section

open Filter Topology Set

namespace Domains.Physics.Mechanics

-- The time interval `[0, T)` of the stage, for `T : EReal`; `T = ⊤` is the infinite horizon.
@[nolint docBlame]
def stageTimes (T : EReal) : Set ℝ := {t | 0 ≤ t ∧ (t : EReal) < T}

/-- **Benchtop positioning stage model.** A rotary load is driven through a rigid, lossless gear of
constant ratio by a constant-field DC motor, with an incremental encoder on the motor shaft. Time
ranges over $[0, T)$ with $0 < T \le \infty$, and all quantities are in coherent SI units. The
model consists of the following data and equations.

Parameters: gear ratio $G > 0$; motor rotor inertia $J_m > 0$ and load inertia $J_L > 0$, with
any gear inertia lumped into them; viscous friction coefficients $b_m \ge 0$ (motor side) and
$b_L \ge 0$ (load side); armature resistance $R > 0$ and inductance $L > 0$; motor constant
$K > 0$; an encoder disk with $n_{\mathrm{lines}} \ge 1$ lines per revolution and decoding factor
$c \in \{1, 2, 4\}$, so $N = c\, n_{\mathrm{lines}}$ decoded counts per revolution and count
spacing $\Delta = 2\pi/N > 0$.

Inputs: the armature voltage $V$ and the opposing load torque $\tau_{\mathrm{ext}}$, counted
positive in the negative load direction, both piecewise continuous on $[0, T)$: the jump times,
the times of $[0, T)$ at which $V$ or $\tau_{\mathrm{ext}}$ is not continuous within $[0, T)$, are
finite in every interval $[0, b]$ with $b < T$, and both inputs have a finite right limit at each
jump and a finite left limit at each jump after $0$.

Trajectories: the unwrapped motor and load angles $\theta_m, \theta_L$, real numbers oriented so
that positive motor rotation drives positive load rotation, with speeds $\omega_m$ and
$\omega_L$, where $\omega_m$ is the derivative of $\theta_m$; the armature current $i$ and back
EMF $e$; the electromagnetic torque $\tau_e$ on the rotor; the motor gear-port torque $\tau_g$,
delivered by the motor shaft into the gear, so that the gear exerts $-\tau_g$ on the rotor; the
gear output torque $\tau_{\mathrm{out}}$ on the load; and the integer encoder count $n$. Torques
are counted positive in the positive direction of the shaft they act on, except
$\tau_{\mathrm{ext}}$. The current, the motor angle and the motor speed are continuous on
$[0, T)$, also across the jumps of the inputs, and the state $(\theta_m, \omega_m, i)$ has the
initial values $\theta_m(0)$, $\omega_m(0)$ and $i(0)$.

Equations, for $t \in [0, T)$, the differential ones off the jumps with derivatives taken within
$[0, T)$:
1. rigid lossless transmission: $\theta_m = G\,\theta_L$ and $\omega_m = G\,\omega_L$, and the
   virtual-work law $\tau_g\,(G\,\delta) = \tau_{\mathrm{out}}\,\delta$ for every virtual load
   displacement $\delta$;
2. rigid-body balances: $J_m\,\dot\omega_m = \tau_e - b_m\,\omega_m - \tau_g$ and
   $J_L\,\dot\omega_L = G\,\tau_g - b_L\,\omega_L - \tau_{\mathrm{ext}}$;
3. constant-field armature equations: $L\,\dot i + R\,i = V - e$, $e = K\,\omega_m$ and
   $\tau_e = K\,i$, with equal torque and back-EMF constants $K_t = K_b = K$;
4. encoder: the count changes by $\pm 1$ each time the motor angle crosses one of the levels
   $\ell + k\Delta$, $k \in \mathbb{Z}$, spaced exactly $\Delta$ apart, for some level $\ell$:
   $n(t) = k$ whenever $\ell + k\Delta < \theta_m(t) < \ell + (k + 1)\Delta$, and
   $n(t) \in \{k - 1, k\}$ whenever $\theta_m(t) = \ell + k\Delta$. The level $\ell$ and the count
   at a level are left open, so floor, rounding, an offset and a reference level of the count are
   all allowed.

Source: Derived here from the [benchtop positioning stage with a geared DC motor and incremental encoder](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/Physics/classical-mechanics/mechatronics/benchtop-positioning-stage-model.md). -/
structure BenchtopPositioningStage where
  /-- The gear ratio `G`, motor speed over load speed. -/
  G : ℝ
  /-- The motor rotor inertia `J_m`. -/
  Jm : ℝ
  /-- The load inertia `J_L`. -/
  JL : ℝ
  /-- The motor-side viscous friction coefficient `b_m`. -/
  bm : ℝ
  /-- The load-side viscous friction coefficient `b_L`. -/
  bL : ℝ
  /-- The armature resistance `R`. -/
  R : ℝ
  /-- The armature inductance `L`. -/
  L : ℝ
  /-- The motor constant `K`, both torque and back-EMF constant. -/
  K : ℝ
  /-- The number of physical lines per revolution of the encoder disk. -/
  nLines : ℕ
  /-- The encoder's decoding factor `c`, decoded counts per line. -/
  decoding : ℕ
  /-- The encoder's decoded count spacing `Δ`, in radians. -/
  Δ : ℝ
  /-- The end `T` of the time interval `[0, T)`; `⊤` is the infinite horizon. -/
  T : EReal
  G_pos : 0 < G
  Jm_pos : 0 < Jm
  JL_pos : 0 < JL
  bm_nonneg : 0 ≤ bm
  bL_nonneg : 0 ≤ bL
  R_pos : 0 < R
  L_pos : 0 < L
  K_pos : 0 < K
  one_le_nLines : 1 ≤ nLines
  decoding_mem : decoding = 1 ∨ decoding = 2 ∨ decoding = 4
  Δ_eq : Δ = 2 * Real.pi / ((decoding : ℝ) * nLines)
  T_pos : 0 < T
  /-- The armature voltage `V`, an input. -/
  V : ℝ → ℝ
  /-- The opposing load torque `τ_ext`, an input, positive in the negative load direction. -/
  τext : ℝ → ℝ
  /-- The jump times of the inputs: the times of `[0, T)` at which `V` or `τ_ext` is not continuous
  within `[0, T)`. -/
  jumps : Set ℝ
  jumps_subset : jumps ⊆ stageTimes T
  not_continuousWithinAt_of_mem_jumps : ∀ t ∈ jumps,
    ¬ (ContinuousWithinAt V (stageTimes T) t ∧ ContinuousWithinAt τext (stageTimes T) t)
  jumps_finite : ∀ b : ℝ, (b : EReal) < T → (jumps ∩ Icc 0 b).Finite
  V_continuousWithinAt : ∀ t ∈ stageTimes T \ jumps, ContinuousWithinAt V (stageTimes T) t
  V_rightLimit : ∀ t ∈ jumps, ∃ y, Tendsto V (𝓝[>] t) (𝓝 y)
  V_leftLimit : ∀ t ∈ jumps, 0 < t → ∃ y, Tendsto V (𝓝[<] t) (𝓝 y)
  τext_continuousWithinAt : ∀ t ∈ stageTimes T \ jumps,
    ContinuousWithinAt τext (stageTimes T) t
  τext_rightLimit : ∀ t ∈ jumps, ∃ y, Tendsto τext (𝓝[>] t) (𝓝 y)
  τext_leftLimit : ∀ t ∈ jumps, 0 < t → ∃ y, Tendsto τext (𝓝[<] t) (𝓝 y)
  /-- The unwrapped motor angle `θ_m`. -/
  θm : ℝ → ℝ
  /-- The motor speed `ω_m`. -/
  ωm : ℝ → ℝ
  /-- The unwrapped load angle `θ_L`. -/
  θL : ℝ → ℝ
  /-- The load speed `ω_L`. -/
  ωL : ℝ → ℝ
  /-- The armature current `i`. -/
  i : ℝ → ℝ
  /-- The back EMF `e`. -/
  e : ℝ → ℝ
  /-- The electromagnetic torque `τ_e` on the rotor. -/
  τe : ℝ → ℝ
  /-- The motor gear-port torque `τ_g`, delivered by the motor shaft into the gear. -/
  τg : ℝ → ℝ
  /-- The gear output torque `τ_out` on the load. -/
  τout : ℝ → ℝ
  /-- The encoder count `n`. -/
  count : ℝ → ℤ
  hasDerivWithinAt_θm : ∀ t ∈ stageTimes T, HasDerivWithinAt θm (ωm t) (stageTimes T) t
  continuousOn_ωm : ContinuousOn ωm (stageTimes T)
  continuousOn_i : ContinuousOn i (stageTimes T)
  angle_eq : ∀ t ∈ stageTimes T, θm t = G * θL t
  speed_eq : ∀ t ∈ stageTimes T, ωm t = G * ωL t
  virtual_work : ∀ t ∈ stageTimes T, ∀ δ : ℝ, τg t * (G * δ) = τout t * δ
  motor_balance : ∀ t ∈ stageTimes T \ jumps,
    ∃ a, HasDerivWithinAt ωm a (stageTimes T) t ∧ Jm * a = τe t - bm * ωm t - τg t
  load_balance : ∀ t ∈ stageTimes T \ jumps,
    ∃ a, HasDerivWithinAt ωL a (stageTimes T) t ∧ JL * a = G * τg t - bL * ωL t - τext t
  armature : ∀ t ∈ stageTimes T \ jumps,
    ∃ a, HasDerivWithinAt i a (stageTimes T) t ∧ L * a + R * i t = V t - e t
  back_emf : ∀ t ∈ stageTimes T, e t = K * ωm t
  torque_eq : ∀ t ∈ stageTimes T, τe t = K * i t
  count_spec : ∃ ℓ : ℝ, ∀ t ∈ stageTimes T,
    ⌈(θm t - ℓ) / Δ⌉ - 1 ≤ count t ∧ count t ≤ ⌊(θm t - ℓ) / Δ⌋

-- The time interval `[0, T)` is an interval with nonempty interior when `0 < T`, so derivatives
-- within it are unique.
theorem uniqueDiffOn_stageTimes {T : EReal} (hT : 0 < T) : UniqueDiffOn ℝ (stageTimes T) := by
  apply uniqueDiffOn_convex
  · refine Set.OrdConnected.convex ⟨fun x hx y hy z hz => ⟨hx.1.trans hz.1, ?_⟩⟩
    exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2) hy.2
  · obtain ⟨b, hb0, hbT⟩ := EReal.lt_iff_exists_real_btwn.mp hT
    have hb : 0 < b := EReal.coe_pos.mp hb0
    refine ⟨b / 2, mem_interior.mpr ⟨Ioo 0 b, fun x hx => ⟨hx.1.le, ?_⟩, isOpen_Ioo,
      ⟨by positivity, by linarith⟩⟩⟩
    exact lt_trans (EReal.coe_lt_coe_iff.mpr hx.2) hbT

namespace BenchtopPositioningStage

variable (m : BenchtopPositioningStage)

-- The count spacing is positive.
theorem Δ_pos : 0 < m.Δ := by
  rw [m.Δ_eq]
  have hc : (0 : ℝ) < m.decoding := by
    rcases m.decoding_mem with h | h | h <;> rw [h] <;> norm_num
  have hn : (0 : ℝ) < m.nLines := by exact_mod_cast m.one_le_nLines
  positivity

-- The jump times are exactly the times of `[0, T)` at which an input is not continuous within
-- `[0, T)`.
theorem jumps_eq :
    m.jumps = {t ∈ stageTimes m.T | ¬ (ContinuousWithinAt m.V (stageTimes m.T) t ∧
      ContinuousWithinAt m.τext (stageTimes m.T) t)} := by
  ext t
  refine ⟨fun ht ↦ ⟨m.jumps_subset ht, m.not_continuousWithinAt_of_mem_jumps t ht⟩, ?_⟩
  rintro ⟨ht, hc⟩
  by_contra hj
  exact hc ⟨m.V_continuousWithinAt t ⟨ht, hj⟩, m.τext_continuousWithinAt t ⟨ht, hj⟩⟩

-- A time at which both inputs are continuous within `[0, T)` is not a jump time, so the
-- balances hold there.
theorem notMem_jumps_of_continuousWithinAt {t : ℝ}
    (hV : ContinuousWithinAt m.V (stageTimes m.T) t)
    (hτ : ContinuousWithinAt m.τext (stageTimes m.T) t) : t ∉ m.jumps :=
  fun ht ↦ m.not_continuousWithinAt_of_mem_jumps t ht ⟨hV, hτ⟩

-- The virtual-work law of the ideal gear gives the output torque `τout = G τg`.
theorem outputTorque_eq {t : ℝ} (ht : t ∈ stageTimes m.T) : m.τout t = m.G * m.τg t := by
  have h := m.virtual_work t ht 1
  rw [mul_one, mul_one] at h
  rw [← h, mul_comm]

-- The load angle and speed follow from the motor angle and speed.
theorem loadAngle_eq {t : ℝ} (ht : t ∈ stageTimes m.T) : m.θL t = m.θm t / m.G := by
  rw [m.angle_eq t ht, mul_div_cancel_left₀ _ m.G_pos.ne']

-- The load speed is `ω_m / G`.
theorem loadSpeed_eq {t : ℝ} (ht : t ∈ stageTimes m.T) : m.ωL t = m.ωm t / m.G := by
  rw [m.speed_eq t ht, mul_div_cancel_left₀ _ m.G_pos.ne']

-- Off the jumps, the gear-port torque is determined by the two rigid-body balances and the
-- kinematic constraint.
theorem gearTorque_eq {t : ℝ} (ht : t ∈ stageTimes m.T \ m.jumps) :
    m.τg t = (m.JL * m.τe t + (m.Jm * m.bL - m.JL * m.bm) * m.ωm t + m.G * m.Jm * m.τext t) /
      (m.JL + m.G ^ 2 * m.Jm) := by
  obtain ⟨am, ham, h1⟩ := m.motor_balance t ht
  obtain ⟨aL, haL, h2⟩ := m.load_balance t ht
  have hcongr : (fun x => m.G * m.ωL x) =ᶠ[𝓝[stageTimes m.T] t] m.ωm :=
    eventually_mem_nhdsWithin.mono fun x hx => (m.speed_eq x hx).symm
  have hG : HasDerivWithinAt m.ωm (m.G * aL) (stageTimes m.T) t :=
    (haL.const_mul m.G).congr_of_eventuallyEq hcongr.symm (m.speed_eq t ht.1)
  have hacc : am = m.G * aL := (uniqueDiffOn_stageTimes m.T_pos t ht.1).eq_deriv _ ham hG
  have hω := m.speed_eq t ht.1
  have hden : m.JL + m.G ^ 2 * m.Jm ≠ 0 := by
    have := m.JL_pos
    have := m.Jm_pos
    positivity
  rw [eq_div_iff hden]
  linear_combination m.JL * h1 - m.G * m.Jm * h2 - m.JL * m.Jm * hacc - m.Jm * m.bL * hω

end BenchtopPositioningStage

end Domains.Physics.Mechanics
