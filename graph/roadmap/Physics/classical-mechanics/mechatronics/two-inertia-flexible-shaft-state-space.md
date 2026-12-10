# State-space form of the two-inertia flexible-shaft model

Assume the following model of the
benchtop stage: the motor and the load are
two rigid rotors of inertias `Jm > 0` and `Jl > 0`, joined by a massless shaft with torsional
stiffness `k > 0` and internal torsional damping `c ≥ 0`, at unit gear ratio, with both angles
`θm t` (motor) and `θl t` (load) measured in one physical shaft coordinate, positive in the
same rotational direction. Speeds are `ωm = θm'` and `ωl = θl'`, the shaft twist is
`φ = θm - θl`, `Tm` is the prescribed motor input torque, `TL` the opposing external load
torque, and `Ts` the internal shaft torque, positive on the load rotor and reacting back on
the motor rotor. The inputs `Tm, TL` are piecewise continuous on `[0, ∞)`: they are continuous
off a common breakpoint set `s`, which is finite in every bounded nonnegative time interval,
and have finite right limits at its nonnegative points and finite left limits at its positive
points. Angles are C¹ and speeds are continuous on the half-line, including across input jumps;
speeds need only be differentiable off `s`. All derivatives are within the half-line and at
zero are right-sided; left input limits are taken within `[0, t)` only for `t > 0`.
The shaft constitutive law (Kelvin–Voigt) is
`Ts = k * (θm - θl) + c * (ωm - ωl)`, and the rotor balances, read between input
discontinuities, are `Jm * ωm' = Tm - Ts` and `Jl * ωl' = Ts - TL`. With state
`x = (θm, ωm, θl, ωl)` and input `u = (Tm, TL)`, the model takes the state-space form
`x' = A *ᵥ x + B *ᵥ u` off `s`, where the rows of A are (0, 1, 0, 0), (−k/Jm, −c/Jm, k/Jm, c/Jm),
(0, 0, 0, 1) and (k/Jl, c/Jl, −k/Jl, −c/Jl), and the rows of B are (0, 0), (1/Jm, 0), (0, 0) and
(0, −1/Jl). The case `c = 0` is the undamped two-inertia model.

## Sources

- G. Shahgholian, "Modeling and Simulation of a Two-Mass Resonant System with Speed Controller", International Journal of Information and Electronics Engineering 3 (2013), §II (https://ijiee.org/index.php/ijiee/article/download/723/705/1427), for the motor, load and shaft dynamics. Here both frame-referenced viscous losses are set to zero and the internal shaft damper is retained. The source does not prove the four-coordinate state-space implication under the half-line regularity and breakpoint assumptions used here.
