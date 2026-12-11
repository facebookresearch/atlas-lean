# Motor-side antiresonance of a flexible drive

Two fixed-axis inertias $J_m,J_l>0$ are coupled by a massless linear torsional spring of stiffness $k>0$. Angles have the same positive direction. Apply torque $u$ at the motor, no external torque at the load, and take all damping, initial displacements and initial velocities to be zero. The equations are

$$
J_m\ddot\theta_m=u-k(\theta_m-\theta_l),\qquad
J_l\ddot\theta_l=k(\theta_m-\theta_l).
$$

The transfer functions from motor torque to motor and load angular velocity, respectively, are

$$
G_m(s)=\frac{J_l s^2+k}{s[J_mJ_l s^2+k(J_m+J_l)]},\qquad
G_l(s)=\frac{k}{s[J_mJ_l s^2+k(J_m+J_l)]}.
$$

Thus the motor-speed response has a zero at angular frequency $\omega_a=\sqrt{k/J_l}$ while the load-speed response does not. Both have an elastic-mode pole at $\omega_r=\sqrt{k(1/J_m+1/J_l)}>\omega_a$ (frequencies refer to $s=\mathrm{i}\omega$). The pole at zero represents free rigid rotation. A zero of one output is not a zero of motion everywhere in the machine.

**Derivation.** After Laplace transformation, the angle equations have diagonal coefficients $J_m s^2+k$, $J_l s^2+k$ and off-diagonal coefficients $-k$. Their determinant is $s^2[J_mJ_l s^2+k(J_m+J_l)]$. Solve the two equations and multiply each angle transfer function by $s$ for speed. At $s^2=-k/J_l$ the bracket in the denominator is $kJ_l\ne0$. A damped experimental drive need not have an exact notch on the imaginary axis.

## Depends on

- [Two-inertia flexible-shaft model](two-inertia-flexible-shaft-model.md), with zero shaft damping.
- [One-sided Laplace transform](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md)

## Proof depends on

- [Rotor balances and the shaft law](two-inertia-flexible-shaft-model.md)
- [Laplace transform of a derivative](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md), applied to the zero-initial-state equations.

## Related result

- [Frequency of the two-mass oscillating mode](../particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/two-mass-frequency-sq.md) gives the corresponding free frequency. The motor-side zero is an input–output property.

## Sources

- G. Shahgholian, [“Modeling and Simulation of a Two-Mass Resonant System with Speed Controller”](https://ijiee.org/index.php/ijiee/article/download/723/705/1427), *International Journal of Information and Electronics Engineering* 3 (2013), §II, especially the load- and motor-speed transfer functions (3) and (4). Here all three viscous damping coefficients are set to zero.
