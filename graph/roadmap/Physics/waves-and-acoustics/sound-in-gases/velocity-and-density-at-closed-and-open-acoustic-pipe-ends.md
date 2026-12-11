# Velocity and density at closed and open acoustic pipe ends

Consider small, source-free, one-dimensional acoustic disturbances of a gas at rest in a pipe. Write $v$ for the axial velocity, $r$ for the excess density above the constant $\rho_0>0$, and $p_1=c^2r$ for the excess pressure, with $c^2=p'(\rho_0)>0$ in the chosen pressure law. Assume the fields and their first derivatives extend continuously to the fixed left end $x=0$ and satisfy

$$\rho_0 v_t+c^2 r_x=0,\qquad r_t+\rho_0 v_x=0.$$

At a rigid closed end the velocity trace is prescribed to vanish, and the density has zero spatial derivative:

$$v(0,t)=0,\qquad r_x(0,t)=0.$$

At an ideal open end the excess pressure trace is prescribed to vanish, and the roles reverse:

$$r(0,t)=0,\qquad v_x(0,t)=0.$$

The second condition in each pair follows from the first-order equations; these are not two independently prescribed conditions on a single scalar wave equation.

## Depends on

- [Speed of sound in an ideal gas](speed-of-sound-in-an-ideal-gas.md): the linked ideal-gas case distinguishes equilibrium and perturbed fields and gives $p_1=c^2 r$. The endpoint argument only requires the stated positive derivative of the pressure law, not the ideal-gas adiabatic expression for $c$.

## Proof depends on

- [Linearized acoustic wave equation, Helmholtz equation and characteristic impedance](../acoustic-helmholtz-and-radiation/linearized-acoustic-helmholtz-equation.md): take zero mass and force sources and dependence on the axial coordinate only. At the closed end the identically zero velocity trace has $v_t=0$, so momentum balance gives $r_x=0$. At the open end $p_1=0$ gives $r=0$ and hence $r_t=0$; mass balance gives $v_x=0$. The order of these implications matters.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=87), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.2, pipe equations (A)–(D) and endpoint cases (a)–(b), p. 77; linearization in Example 1.4.3, (1.4.3)–(1.4.7), pp. 16–17.
