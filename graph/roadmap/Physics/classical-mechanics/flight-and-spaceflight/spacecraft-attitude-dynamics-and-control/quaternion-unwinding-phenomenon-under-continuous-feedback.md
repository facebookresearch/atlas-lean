# Quaternion unwinding phenomenon under continuous attitude feedback

Under continuous unit-quaternion PD feedback $\tau = -k_p q_v - k_d \omega$ stabilizing $(+1, 0) \in S^3 \times \mathbb{R}^3$, the antipodal equilibrium $(-1, 0)$ representing the identical attitude $I_3 \in \mathrm{SO}(3)$ is unstable, causing arbitrarily small perturbations near $(-1, 0)$ to execute a full $2\pi$ slew.

Consider a rigid spacecraft with inertia tensor $I \succ 0$ governed by unit-quaternion kinematics $\dot q = \frac{1}{2} q(0, \omega)$ on $S^3$ ($q = (q_0, q_v)$) and Euler dynamics $I\dot\omega + \omega \times (I\omega) = \tau$. Let $k_p > 0$ and $K_d \succ 0$ be symmetric positive-definite gains, and apply the continuous quaternion proportional–derivative feedback

$$
\tau(q, \omega) = -k_p q_v - K_d \omega.
$$

**Theorem (Quaternion unwinding).**
1. **Antipodal equilibria.** The closed-loop system on $S^3 \times \mathbb{R}^3$ has exactly two equilibria, $e_+ = ((+1, 0), 0)$ and $e_- = ((-1, 0), 0)$, both projecting to the same physical rest attitude $(I_3, 0) \in \mathrm{SO}(3) \times \mathbb{R}^3$.
2. **Almost-global stability of $e_+$ and saddle instability of $e_-$.** Linearizing at $e_-$ yields $\ddot q_v + I^{-1} K_d \dot q_v - \frac{k_p}{2} I^{-1} q_v = 0$, a hyperbolic saddle with three strictly positive and three strictly negative eigenvalues (hence a 3-dimensional immersed stable manifold $W^s(e_-) \subset S^3 \times \mathbb{R}^3$ of measure zero). The equilibrium $e_+$ is almost-globally asymptotically stable with domain of attraction $(S^3 \times \mathbb{R}^3) \setminus W^s(e_-)$, while $e_-$ is Lyapunov unstable.
3. **Unwinding excursion.** For every neighborhood $U$ of $e_-$ in $S^3 \times \mathbb{R}^3$ (arbitrarily close to the physical target orientation $I_3$), every initial condition $(q(0), \omega(0)) \in U \setminus W^s(e_-)$ — in particular every rest perturbation $(q(0), 0)$ with $q_0(0) \in (-1, 0)$ — converges to $e_+$, forcing $q_0(t)$ to cross $0$ and the spacecraft to traverse the full principal rotation angle $\phi = \pi$ en route to a near-$2\pi$ rotation back to $I_3$.

**Proof.** At an equilibrium, $\dot q = 0 \implies \omega = 0$, and then $0 = \tau = -k_p q_v \implies q_v = 0$, hence $q_0 = \pm 1$, giving exactly $e_+$ and $e_-$. Consider the smooth Lyapunov function on $S^3 \times \mathbb{R}^3$

$$
V(q, \omega) = 2 k_p (1 - q_0) + \frac{1}{2}\omega^\top I \omega \ge 0,
$$

which achieves its unique global minimum $0$ at $e_+$ and equals $4 k_p$ at $e_-$. Differentiating along solutions using $\dot q_0 = -\frac{1}{2} q_v^\top \omega$ and $\omega^\top (\omega \times I\omega) = 0$ gives

$$
\dot V = k_p q_v^\top \omega + \omega^\top(-k_p q_v - K_d \omega) = -\omega^\top K_d \omega \le 0.
$$

Because $V$ is radially unbounded in $\omega$ and $S^3$ is compact, all trajectories are bounded and forward complete. By LaSalle's invariance principle, every trajectory converges to the largest invariant subset of $\{\dot V = 0\} = \{\omega = 0\}$, namely $\{e_+, e_-\}$. Linearizing at $e_-$ ($\dot q_v \approx -\frac{1}{2}\omega$, $I\dot\omega \approx -k_p q_v - K_d\omega$) yields the $6\times 6$ Jacobian with three eigenvalues of positive real part and three of negative real part (by the symmetric-definite pencil $I\lambda^2 + K_d\lambda - \frac{k_p}{2}I_3 = 0$), so $e_-$ is a hyperbolic saddle whose stable manifold $W^s(e_-)$ is a 3-dimensional immersed submanifold of Lebesgue measure zero in the 6-dimensional state space $S^3 \times \mathbb{R}^3$. Every trajectory outside $W^s(e_-)$ cannot converge to $e_-$ and therefore converges to $e_+$; in particular, every rest perturbation $(q(0), 0)$ with $q_0(0) \in (-1, 0)$ has $V(q(0), 0) = 2k_p(1 - q_0(0)) < 4k_p$ and cannot reach $e_-$, so $q_0(t)$ starts negative and tends to $+1$, crossing $q_0 = 0$ ($\phi = \pi$) by the intermediate value theorem.

## Depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Body-rate quaternion kinematics keep a unit quaternion unit](../spacecraft-attitude-and-reaction-wheels/norm-eq-one-of-has-deriv-at.md)
- [Rot Matrix one eq rot Matrix neg one](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-one-eq-rot-matrix-neg-one.md)
- [Bhat–Bernstein obstruction to global continuous attitude stabilization on SO(3)](bhat-bernstein-obstruction-to-continuous-attitude-stabilization-on-so3.md)

## Proof depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Body-rate quaternion kinematics keep a unit quaternion unit](../spacecraft-attitude-and-reaction-wheels/norm-eq-one-of-has-deriv-at.md)
- [Rot Matrix one eq rot Matrix neg one](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-one-eq-rot-matrix-neg-one.md)

## Sources

- S. P. Bhat and D. S. Bernstein, *A topological obstruction to continuous global stabilization of rotational motion and the unwinding phenomenon*, Systems & Control Letters 39(1) (2000), 63–70, [doi:10.1016/S0167-6911(99)00090-0](https://doi.org/10.1016/S0167-6911(99)00090-0), Section 3 (Unwinding phenomenon on S^3).
- C. G. Mayhew, R. G. Sanfelice, and A. R. Teel, *Quaternion-based hybrid control for robust global attitude tracking*, IEEE Transactions on Automatic Control 56(11) (2011), 2555–2566, [doi:10.1109/TAC.2011.2108490](https://doi.org/10.1109/TAC.2011.2108490), Sections I–II (Analysis of continuous quaternion feedback and unwinding).
