# Modified Rodrigues parameter kinematic differential equation

Under body-rate quaternion kinematics $\dot q = \frac{1}{2} q (0, \omega_B)$ away from $q_0 = -1$, the MRP vector $\sigma$ evolves according to $\dot\sigma = \frac{1}{4} B(\sigma)\,\omega_B$ with $B(\sigma) = (1 - \|\sigma\|^2)I_3 + 2[\sigma]_\times + 2\sigma\sigma^\top$, satisfying $B(\sigma)^\top B(\sigma) = (1 + \|\sigma\|^2)^2 I_3$.

Let $q : I \to S^3$ be a differentiable unit-quaternion attitude trajectory on an open interval $I \subseteq \mathbb{R}$ obeying body-rate kinematics $\dot q(t) = \frac{1}{2} q(t)(0, \omega_B(t))$ with body angular velocity $\omega_B : I \to \mathbb{R}^3$, and suppose $q_0(t) \neq -1$ for all $t \in I$. Define the MRP vector $\sigma(t) = q_v(t)/(1 + q_0(t)) \in \mathbb{R}^3$ and the $3 \times 3$ matrix

$$
B(\sigma) = (1 - \|\sigma\|^2) I_3 + 2[\sigma]_\times + 2\sigma\sigma^\top.
$$

**Theorem.** For every $t \in I$:
1. **Kinematic ODE.** The MRP vector satisfies

$$
\dot\sigma(t) = \frac{1}{4} B(\sigma(t))\,\omega_B(t).
$$

2. **Conformal orthogonality and exact inverse.** For every $\sigma \in \mathbb{R}^3$,

$$
B(\sigma)^\top B(\sigma) = B(\sigma) B(\sigma)^\top = (1 + \|\sigma\|^2)^2 I_3,
$$

so $B(\sigma)$ is everywhere invertible with $B(\sigma)^{-1} = (1 + \|\sigma\|^2)^{-2} B(\sigma)^\top$, giving $\omega_B(t) = \frac{4}{(1 + \|\sigma(t)\|^2)^2} B(\sigma(t))^\top \dot\sigma(t)$.

**Proof.** Writing $q = (q_0, q_v)$ with $q_0 = \frac{1 - \|\sigma\|^2}{1 + \|\sigma\|^2}$ and $q_v = \frac{2\sigma}{1 + \|\sigma\|^2}$, the pure-quaternion right product $\dot q = \frac{1}{2} q(0, \omega_B)$ expands to $\dot q_0 = -\frac{1}{2} q_v^\top \omega_B$ and $\dot q_v = \frac{1}{2}(q_0 \omega_B + q_v \times \omega_B)$. Differentiating $\sigma = q_v / (1 + q_0)$ and using $1 + q_0 = \frac{2}{1 + \|\sigma\|^2}$ gives

$$
\dot\sigma = \frac{(1 + q_0)\dot q_v - \dot q_0 q_v}{(1 + q_0)^2} = \frac{1}{4}\Bigl((1 - \|\sigma\|^2)\omega_B + 2(\sigma \times \omega_B) + 2(\sigma^\top \omega_B)\sigma\Bigr) = \frac{1}{4} B(\sigma)\,\omega_B.
$$

For part 2, since $[\sigma]_\times^\top = -[\sigma]_\times$, $[\sigma]_\times \sigma = 0$, and $[\sigma]_\times^2 = \sigma\sigma^\top - \|\sigma\|^2 I_3$, expanding $B(\sigma)^\top B(\sigma)$ cancels the cross-product linear terms and yields

$$
B(\sigma)^\top B(\sigma) = (1 - \|\sigma\|^2)^2 I_3 + 4(1 - \|\sigma\|^2)\sigma\sigma^\top + 4\|\sigma\|^2\sigma\sigma^\top - 4(\sigma\sigma^\top - \|\sigma\|^2 I_3) = (1 + \|\sigma\|^2)^2 I_3,
$$

which is strictly positive definite for all $\sigma \in \mathbb{R}^3$.

## Depends on

- [Body-rate quaternion kinematics keep a unit quaternion unit](../spacecraft-attitude-and-reaction-wheels/norm-eq-one-of-has-deriv-at.md)
- [Rotation-matrix kinematics from body-rate quaternion kinematics](../spacecraft-attitude-and-reaction-wheels/has-deriv-at-rot-matrix.md)
- [Modified Rodrigues parameters and stereographic projection from unit quaternions](modified-rodrigues-parameters-and-stereographic-projection.md)

## Proof depends on

- [Body-rate quaternion kinematics keep a unit quaternion unit](../spacecraft-attitude-and-reaction-wheels/norm-eq-one-of-has-deriv-at.md)
- [Modified Rodrigues parameters and stereographic projection from unit quaternions](modified-rodrigues-parameters-and-stereographic-projection.md)

## Sources

- M. D. Shuster, *A survey of attitude representations*, Journal of the Astronautical Sciences 41(4) (1993), 439–517, Section 3.3 (MRP kinematic differential equation).
- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 3.8.3, Eqs. (3.153)–(3.158).
