# Three-dimensional spacecraft attitude dynamics with a multi-wheel reaction-wheel array

A rigid spacecraft equipped with $m \ge 3$ reaction wheels aligned along unit spin axes $a_1, \dots, a_m \in S^2$ obeys $J_s \dot\omega + \omega \times (J_s \omega + A_w h_w) = -A_w \tau_w + \tau_{\mathrm{ext}}$ with $\dot h_w = \tau_w$, conserving inertial total angular momentum when external torque vanishes.

Consider a rigid spacecraft bus carrying $m \ge 3$ axisymmetric reaction wheels whose spin axes are fixed in the spacecraft body frame along unit vectors $a_1, \dots, a_m \in S^2$, assembled as columns of the spin-axis distribution matrix $A_w = [a_1 \;\cdots\; a_m] \in \mathbb{R}^{3 \times m}$. Let $J_s \in \mathbb{R}^{3 \times 3}$ be the symmetric positive-definite spacecraft inertia tensor excluding the axial inertias $I_{w,i} > 0$ of the spinning rotors (so $J_s = J_{\mathrm{total}} - \sum_{i=1}^m I_{w,i} a_i a_i^\top \succ 0$), let $\omega \in \mathbb{R}^3$ be the spacecraft body angular velocity, and let $h_w = (h_{w,1}, \dots, h_{w,m})^\top \in \mathbb{R}^m$ be the vector of axial rotor angular momenta relative to inertial space ($h_{w,i} = I_{w,i}(a_i^\top \omega + \Omega_{w,i})$).

The **total body-frame angular momentum** of the spacecraft–wheel system is

$$
H_B = J_s \omega + A_w h_w \in \mathbb{R}^3.
$$

Time ranges over $\mathbb{R}$. Let $\omega$ be differentiable, let $\tau_w = \dot h_w \in \mathbb{R}^m$ be the internal motor reaction torque vector applied to the wheels, let $\tau_{\mathrm{ext}} \in \mathbb{R}^3$ be the external disturbance/thruster torque in the body frame, and let $R : \mathbb{R} \to SO(3)$ map body components to inertial components, with $\frac{d}{dt}\bigl(R(t) v\bigr) = R(t)\bigl(\omega(t) \times v\bigr)$ for every constant vector $v$. Then:

1. at each time, the Newton–Euler balance $\dot H_B + \omega \times H_B = \tau_{\mathrm{ext}}$ holds if and only if the **coupled 3D reaction-wheel spacecraft equations** hold, $J_s \dot\omega + \omega \times (J_s \omega + A_w h_w) = -A_w \tau_w + \tau_{\mathrm{ext}}$ and $\dot h_w = \tau_w$;
2. the inertial angular momentum $H_{\mathcal{I}}(t) = R(t) H_B(t)$ satisfies $\dot H_{\mathcal{I}} = R(\dot H_B + \omega \times H_B)$;
3. if the balance holds at all times and $\tau_{\mathrm{ext}} \equiv 0$, then $\dot H_{\mathcal{I}} = 0$ and $H_{\mathcal{I}}$ is constant;
4. at a time where the coupled equations hold and $\tau_w = 0$, $J_s \dot\omega + \omega \times (J_s \omega) = \tau_{\mathrm{ext}} - \omega \times (A_w h_w)$: the stored wheel momentum contributes the gyroscopic bias torque $-\omega \times (A_w h_w)$.

## Sources

- F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and Control*, Springer, 2014, [doi:10.1007/978-1-4939-0802-8](https://doi.org/10.1007/978-1-4939-0802-8), Section 3.3.5 (Spacecraft with internal moving parts and reaction wheels).
- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 4.3 (Rigid body with reaction wheels).
