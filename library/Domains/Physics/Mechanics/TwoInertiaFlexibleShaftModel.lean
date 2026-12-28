/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.Mechanics.TwoInertiaFlexibleShaft

/-!
# The two-inertia flexible-shaft model as data

The motor and load of the benchtop stage are two rigid rotors joined by a massless torsional
spring and damper at unit gear ratio. This file packages the parameters, the Kelvin–Voigt shaft
torque, the state and input matrices, and the trajectory conditions of the model. The state-space
equation for a trajectory is `WantedExt.Physics.two_inertia_flexible_shaft_state_space`, which is
reused here.
-/

@[expose] public section

open Set Matrix

namespace Domains.Physics.Mechanics

/-- **Two-inertia flexible-shaft model.** The parameters of the two-inertia flexible-shaft model of
the benchtop stage: the motor rotor has inertia `Jm > 0`, the load rotor has inertia `Jl > 0`, and
the massless shaft joining them at unit gear ratio has torsional stiffness `k > 0` and internal
torsional damping coefficient `c ≥ 0`.

Source: [G. Shahgholian, *Modeling and Simulation of a Two-Mass Resonant System with Speed
Controller* (§II, Fig. 2 and Table I, p. 448, and (1)–(2), p. 449)][shahgholian2013twomass],
with the frame-referenced viscous losses set to zero and the internal shaft damper retained, as on
the page. -/
structure TwoInertiaFlexibleShaft where
  /-- The motor inertia. -/
  Jm : ℝ
  /-- The load inertia. -/
  Jl : ℝ
  /-- The torsional stiffness of the shaft. -/
  k : ℝ
  /-- The internal torsional damping coefficient of the shaft. -/
  c : ℝ
  Jm_pos : 0 < Jm
  Jl_pos : 0 < Jl
  k_pos : 0 < k
  c_nonneg : 0 ≤ c

namespace TwoInertiaFlexibleShaft

variable (P : TwoInertiaFlexibleShaft)

/-- The model is **undamped** when the internal torsional damping coefficient is `c = 0`, as on the
page. -/
def IsUndamped : Prop :=
  P.c = 0

/-- **Kelvin–Voigt shaft torque.** For a two-inertia flexible-shaft model with stiffness `k` and
damping `c`, motor angle `θm`, motor speed `ωm`, load angle `θl` and load speed `ωl`, the internal
shaft torque is `Ts = k (θm - θl) + c (ωm - ωl)`.

Source: [G. Shahgholian, *Modeling and Simulation of a Two-Mass Resonant System with Speed
Controller* (§II, shaft stiffness and damping coefficient, Fig. 2 and Table I, p. 448)]
[shahgholian2013twomass]. The source treats the shaft torque as a state with the rate equation
(1), p. 449, which follows from this law and the rotor balances when the frame-referenced losses are
zero; the law itself is the page's. -/
def shaftTorque (θm ωm θl ωl : ℝ) : ℝ :=
  P.k * (θm - θl) + P.c * (ωm - ωl)

/-- **State matrix of the two-inertia flexible-shaft model.** For the state
`x = (θm, ωm, θl, ωl)`, the rows of the state matrix are `(0, 1, 0, 0)`,
`(-k/Jm, -c/Jm, k/Jm, c/Jm)`, `(0, 0, 0, 1)` and `(k/Jl, c/Jl, -k/Jl, -c/Jl)`.

This matrix is the page's.

Source: [G. Shahgholian, *Modeling and Simulation of a Two-Mass Resonant System with Speed
Controller* (§II, (1)–(2), p. 449)][shahgholian2013twomass], whose state equation uses the state
`(ω_M, T_S, ω_L)` instead. -/
noncomputable def stateMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; -P.k / P.Jm, -P.c / P.Jm, P.k / P.Jm, P.c / P.Jm;
    0, 0, 0, 1; P.k / P.Jl, P.c / P.Jl, -P.k / P.Jl, -P.c / P.Jl]

/-- **Input matrix of the two-inertia flexible-shaft model.** For the input `u = (Tm, TL)` of motor
torque and opposing load torque, the rows of the input matrix are `(0, 0)`, `(1/Jm, 0)`, `(0, 0)`
and `(0, -1/Jl)`.

This matrix is the page's, for the state `(θm, ωm, θl, ωl)`.

Source: [G. Shahgholian, *Modeling and Simulation of a Two-Mass Resonant System with Speed
Controller* (§II, motor equation (1) and load equation (2), p. 449)][shahgholian2013twomass], for
the nonzero input coefficients; the source's state is `(ω_M, T_S, ω_L)`. -/
noncomputable def inputMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  !![0, 0; 1 / P.Jm, 0; 0, 0; 0, -1 / P.Jl]

/-- **Trajectory of the two-inertia flexible-shaft model.** For a two-inertia flexible-shaft model
with inertias `Jm`, `Jl`, a motor input torque `Tm` and an opposing load torque `TL` on `[0, ∞)`,
the functions `θm, ωm, θl, ωl` form a trajectory with breakpoint set `s` when: the inputs are
piecewise continuous (continuous off `s`, with `s` finite on every bounded interval and finite
one-sided limits at its points); the angles are `C¹` and the speeds continuous on `[0, ∞)`, with
`ωm = θm'` and `ωl = θl'`; and off `s` the speeds are differentiable and satisfy the rotor balances
`Jm ωm' = Tm - Ts` and `Jl ωl' = Ts - TL`, where `Ts` is the Kelvin–Voigt shaft torque (acting on
the load rotor in the positive direction and on the motor rotor in the negative direction). All
derivatives are taken within `[0, ∞)`.

Source: [G. Shahgholian, *Modeling and Simulation of a Two-Mass Resonant System with Speed
Controller* (§II, (1)–(2), p. 449)][shahgholian2013twomass], with the frame-referenced viscous
losses set to zero; the regularity conditions are the page's. -/
structure IsTrajectory (Tm TL : ℝ → ℝ) (s : Set ℝ) (θm ωm θl ωl : ℝ → ℝ) : Prop where
  breakpoints_finite : ∀ T : ℝ, 0 ≤ T → (s ∩ Icc 0 T).Finite
  continuousOn_Tm : ContinuousOn Tm (Ici 0 \ s)
  continuousOn_TL : ContinuousOn TL (Ici 0 \ s)
  right_limit_Tm : ∀ t ∈ s ∩ Ici (0 : ℝ), ∃ L : ℝ, Filter.Tendsto Tm (nhdsWithin t (Ioi t)) (nhds L)
  right_limit_TL : ∀ t ∈ s ∩ Ici (0 : ℝ), ∃ L : ℝ, Filter.Tendsto TL (nhdsWithin t (Ioi t)) (nhds L)
  left_limit_Tm : ∀ t ∈ s ∩ Ioi (0 : ℝ), ∃ L : ℝ,
    Filter.Tendsto Tm (nhdsWithin t (Ico 0 t)) (nhds L)
  left_limit_TL : ∀ t ∈ s ∩ Ioi (0 : ℝ), ∃ L : ℝ,
    Filter.Tendsto TL (nhdsWithin t (Ico 0 t)) (nhds L)
  contDiffOn_θm : ContDiffOn ℝ 1 θm (Ici 0)
  contDiffOn_θl : ContDiffOn ℝ 1 θl (Ici 0)
  continuousOn_ωm : ContinuousOn ωm (Ici 0)
  continuousOn_ωl : ContinuousOn ωl (Ici 0)
  differentiable_ωm : ∀ t ∈ Ici (0 : ℝ) \ s, DifferentiableWithinAt ℝ ωm (Ici 0) t
  differentiable_ωl : ∀ t ∈ Ici (0 : ℝ) \ s, DifferentiableWithinAt ℝ ωl (Ici 0) t
  ωm_eq : ∀ t ∈ Ici (0 : ℝ), ωm t = derivWithin θm (Ici 0) t
  ωl_eq : ∀ t ∈ Ici (0 : ℝ), ωl t = derivWithin θl (Ici 0) t
  motor_balance : ∀ t ∈ Ici (0 : ℝ) \ s,
    P.Jm * derivWithin ωm (Ici 0) t = Tm t - P.shaftTorque (θm t) (ωm t) (θl t) (ωl t)
  load_balance : ∀ t ∈ Ici (0 : ℝ) \ s,
    P.Jl * derivWithin ωl (Ici 0) t = P.shaftTorque (θm t) (ωm t) (θl t) (ωl t) - TL t

-- The state-space equation of a trajectory, from the existing theorem.
theorem IsTrajectory.state_space {Tm TL : ℝ → ℝ} {s : Set ℝ} {θm ωm θl ωl : ℝ → ℝ}
    (h : P.IsTrajectory Tm TL s θm ωm θl ωl) :
    ∀ t ∈ Ici (0 : ℝ) \ s,
      derivWithin (fun r => ![θm r, ωm r, θl r, ωl r]) (Ici 0) t =
        P.stateMatrix *ᵥ ![θm t, ωm t, θl t, ωl t] + P.inputMatrix *ᵥ ![Tm t, TL t] :=
  WantedExt.Physics.two_inertia_flexible_shaft_state_space P.Jm_pos P.Jl_pos P.k_pos P.c_nonneg
    Tm TL s h.breakpoints_finite h.continuousOn_Tm h.continuousOn_TL h.right_limit_Tm
    h.right_limit_TL h.left_limit_Tm h.left_limit_TL θm ωm θl ωl
    (fun t => P.shaftTorque (θm t) (ωm t) (θl t) (ωl t)) h.contDiffOn_θm h.contDiffOn_θl
    h.continuousOn_ωm h.continuousOn_ωl h.differentiable_ωm h.differentiable_ωl h.ωm_eq h.ωl_eq
    (fun _ _ => rfl) h.motor_balance h.load_balance

end TwoInertiaFlexibleShaft

end Domains.Physics.Mechanics
