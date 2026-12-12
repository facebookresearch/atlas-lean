# Robot dynamics and control

Rigid-body spatial inertia, Lie-algebraic Newton–Euler equations, Euler–Lagrange open-chain manipulator equations and their structural properties, recursive Newton–Euler inverse dynamics, nonholonomic Lagrange–d'Alembert dynamics, and feedback stabilization, with safety-critical synthesis: computed-torque, passivity-based and adaptive tracking, operational-space and impedance control, LQR tracking, control Lyapunov and barrier functions, input-to-state stability and safety, and robust tube MPC.

## Rigid-body and open-chain manipulator dynamics

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Spatial momentum](spatial-momentum.md)
- [Kinetic energy as a quadratic form](half-dot-product-spatial-inertia-matrix.md)
- [The spatial inertia matrix is symmetric positive definite](pos-def-spatial-inertia-matrix.md)
- [Spatial inertia in another body frame](spatial-inertia-in-another-body-frame.md)
- [Lie-algebraic Newton–Euler equations of a rigid body](lie-algebraic-newton-euler-equations-of-a-rigid-body.md)
- [Newton–Euler equations of a rigid body in another body frame](newton-euler-equations-of-a-rigid-body-in-another-body-frame.md)
- [Euler–Lagrange manipulator equation of an open chain](euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Positive definiteness of the manipulator mass matrix](positive-definiteness-of-the-manipulator-mass-matrix.md)
- [Skew-symmetry of mass-rate minus twice Coriolis matrix](skew-symmetry-of-mass-rate-minus-twice-coriolis-matrix.md)
- [Recursive Newton–Euler algorithm for inverse dynamics](recursive-newton-euler-algorithm-for-inverse-dynamics.md)
- [Equivalence of recursive Newton–Euler and Euler–Lagrange dynamics](equivalence-of-recursive-newton-euler-and-euler-lagrange-dynamics.md)

## Constrained and nonholonomic dynamics

- [Pfaffian constraints and Lagrange–d'Alembert nonholonomic dynamics](pfaffian-constraints-and-lagrange-dalembert-nonholonomic-dynamics.md)

## State-space dynamics and feedback control

- [The forward dynamics of a robot as a control-affine state-space system](the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)
- [PD control with gravity compensation drives a robot to a setpoint](pd-control-with-gravity-compensation-drives-a-robot-to-a-setpoint.md)

## Manipulator tracking, passivity, and interaction control

- [Computed-torque inverse-dynamics trajectory tracking](computed-torque-inverse-dynamics-tracking-control.md)
- [Robustness of computed-torque control under bounded torque disturbances](robustness-of-computed-torque-under-bounded-torque-disturbances.md)
- [Passivity-based Slotine–Li trajectory tracking control](passivity-based-slotine-li-trajectory-tracking.md)
- [Slotine–Li adaptive manipulator tracking control](slotine-li-adaptive-manipulator-tracking-control.md)
- [Operational-space dynamics and dynamically consistent null-space projection](operational-space-dynamics-and-dynamically-consistent-null-space.md)
- [Impedance control of a robotic manipulator](impedance-control-of-a-robotic-manipulator.md)

## Optimal tracking, CLFs, CBFs, and robust MPC

- [Finite-horizon time-varying LQR trajectory tracking](finite-horizon-time-varying-lqr-trajectory-tracking.md)
- [Control Lyapunov function for control-affine systems](control-lyapunov-function-for-control-affine-systems.md)
- [Artstein's theorem on control-Lyapunov stabilizability](artstein-theorem-on-control-lyapunov-stabilizability.md)
- [Sontag's universal stabilizing feedback formula](sontag-universal-stabilizing-feedback-formula.md)
- [Is Class K](is-class-k.md)
- [Is Class KInf](is-class-kinf.md)
- [Is Class KL](is-class-kl.md)
- [Is Caratheodory Solution](is-caratheodory-solution.md)
- [Is Input To State Stable](is-input-to-state-stable.md)
- [Is ISSLyapunov](is-isslyapunov.md)
- [Is ISSLyapunov Diss](is-isslyapunov-diss.md)
- [Input-to-state stability and ISS-Lyapunov characterization](input-to-state-stability-and-iss-lyapunov-characterization.md)
- [CLF–CBF quadratic program for unified stabilization and safety](clf-cbf-quadratic-program-unified-control.md)
- [Local Lipschitz continuity of the CLF–CBF quadratic program](feasibility-regularity-and-safety-of-clf-cbf-qp.md)
- [High-order control barrier functions for relative-degree-r systems](high-order-control-barrier-functions-for-relative-degree-r-systems.md)
- [Zeroing CBF robustness and input-to-state safety](zeroing-cbf-robustness-and-input-to-state-safety.md)
- [Robust positively invariant sets and error tubes for linear systems](robust-positively-invariant-sets-and-error-tubes.md)
- [Tube model predictive control: recursive feasibility and robust stability](tube-model-predictive-control-recursive-feasibility-and-robust-stability.md)

## Spatial Inertia

- [Spatial inertia and rigid-body kinetic energy](spatial-inertia-kinetic-energy.md)

## Related topics

- [Robot kinematics](../robot-kinematics/README.md): spatial twists, wrenches, adjoints, and manipulator Jacobians.
- [Grasping and contact](../grasping-and-contact/README.md): contact complementarity, friction cones, and force-closure grasping.
- [Control theory](../../../Analysis/control-theory/README.md): passivity, nonlinear controllability, LQR, algebraic Riccati equations, MPC, safety filters, and control barrier functions.
