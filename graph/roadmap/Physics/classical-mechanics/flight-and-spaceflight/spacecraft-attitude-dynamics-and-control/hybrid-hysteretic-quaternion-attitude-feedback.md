# Hybrid hysteretic quaternion feedback for unwinding-free global attitude stabilization

Augmenting quaternion PD feedback $\tau = -k_p h q_v - K_d \omega$ with a hysteretic discrete state $h \in \{-1, +1\}$ switching when $h q_0 \le -\delta$ ($\delta \in (0, 1)$) globally asymptotically stabilizes the physical attitude $(I_3, 0)$ without unwinding and with robustness to small measurement noise.

Consider a rigid spacecraft with inertia $I \succ 0$, unit-quaternion attitude $q = (q_0, q_v) \in S^3$, body angular velocity $\omega \in \mathbb{R}^3$, and discrete logic state $h \in \{-1, +1\}$ on the hybrid state space $\mathcal{X} = S^3 \times \mathbb{R}^3 \times \{-1, +1\}$. Fix gains $k_p > 0$, $K_d \succ 0$ (symmetric), and a hysteresis half-width $\delta \in (0, 1)$. Define the **flow set** $C$ and **jump set** $D$ by

$$
C = \{(q, \omega, h) \in \mathcal{X} : h q_0 \ge -\delta\}, \qquad D = \{(q, \omega, h) \in \mathcal{X} : h q_0 \le -\delta\}.
$$

During flows $(q, \omega, h) \in C$, the state obeys

$$
\dot q = \frac{1}{2} q(0, \omega), \qquad I\dot\omega = -\omega \times (I\omega) - k_p h q_v - K_d \omega, \qquad \dot h = 0.
$$

At jumps $(q, \omega, h) \in D$, the continuous state is preserved and the logic variable flips: $(q^+, \omega^+, h^+) = (q, \omega, -h)$. Let $\mathcal{A} = \{(q, \omega, h) \in \mathcal{X} : q = (h, 0),\, \omega = 0\}$ denote the target set corresponding to physical identity attitude $R(q) = I_3$ and zero angular velocity.

**Theorem (Mayhew–Sanfelice–Teel hybrid attitude stabilization).** For every $k_p > 0$, $K_d \succ 0$, and $\delta \in (0, 1)$:
1. **Strict Lyapunov decrease across flows and jumps.** The hybrid Lyapunov function $V(q, \omega, h) = 2 k_p(1 - h q_0) + \frac{1}{2}\omega^\top I \omega$ satisfies $V \ge 0$, $V(x) = 0 \iff x \in \mathcal{A}$, $\dot V = -\omega^\top K_d \omega \le 0$ on $C$, and a strict jump decrease

$$
V(q^+, \omega^+, h^+) - V(q, \omega, h) = 4 k_p h q_0 \le -4 k_p \delta < 0 \qquad \forall (q, \omega, h) \in D.
$$

2. **Global asymptotic stability without Zeno or unwinding.** Every maximal hybrid solution is complete, undergoes at most finitely many jumps (in fact, at most $\lfloor V(x(0)) / (4 k_p \delta) \rfloor$ jumps), avoids unwinding near $q = (-h, 0)$ by jumping immediately to the closer quaternion hemisphere, and converges globally asymptotically to $\mathcal{A}$.
3. **Robustness.** Because $C$ and $D$ are closed and the jump map is single-valued on $D$, the hybrid closed loop satisfies the hybrid basic conditions and is therefore robust to sufficiently small adversarial measurement and actuation perturbations (unlike discontinuous memoryless switching at $q_0 = 0$, which exhibits chattering).

**Proof.** During flows on $C$, $\dot h = 0$ and $\dot q_0 = -\frac{1}{2}q_v^\top \omega$, so $\dot V = k_p h q_v^\top \omega + \omega^\top(-k_p h q_v - K_d \omega) = -\omega^\top K_d \omega \le 0$. Across a jump from $D$, $h^+ = -h$ while $q^+ = q$ and $\omega^+ = \omega$, so $V(x^+) - V(x) = 2k_p(1 + h q_0) - 2k_p(1 - h q_0) = 4 k_p h q_0 \le -4 k_p \delta < 0$. Since $V \ge 0$ is nonincreasing along flows and drops by at least $4 k_p \delta$ at every jump, each solution can jump at most $\lfloor V(x(0))/(4 k_p \delta) \rfloor$ times and therefore has no Zeno behavior. After the last jump, the solution remains in $C$, where the flow-only invariant set with $\dot V = 0$ ($\omega \equiv 0$, $q_v \equiv 0$) must satisfy $h q_0 \ge -\delta > -1$, forcing $q_0 = h$ and hence $(q, \omega, h) \in \mathcal{A}$. By the hybrid invariance principle, $\mathcal{A}$ is globally asymptotically stable.

## Depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Body-rate quaternion kinematics keep a unit quaternion unit](../spacecraft-attitude-and-reaction-wheels/norm-eq-one-of-has-deriv-at.md)
- [Rot Matrix one eq rot Matrix neg one](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-one-eq-rot-matrix-neg-one.md)
- [Quaternion unwinding phenomenon under continuous attitude feedback](quaternion-unwinding-phenomenon-under-continuous-feedback.md)

## Proof depends on

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Body-rate quaternion kinematics keep a unit quaternion unit](../spacecraft-attitude-and-reaction-wheels/norm-eq-one-of-has-deriv-at.md)
- [Quaternion unwinding phenomenon under continuous attitude feedback](quaternion-unwinding-phenomenon-under-continuous-feedback.md)

## Sources

- C. G. Mayhew, R. G. Sanfelice, and A. R. Teel, *Quaternion-based hybrid control for robust global attitude tracking*, IEEE Transactions on Automatic Control 56(11) (2011), 2555–2566, [doi:10.1109/TAC.2011.2108490](https://doi.org/10.1109/TAC.2011.2108490), Section IV, Theorem 1 (global asymptotic stability and robustness of hysteretic quaternion feedback).
- R. Goebel, R. G. Sanfelice, and A. R. Teel, *Hybrid Dynamical Systems: Modeling, Stability, and Robustness*, Princeton University Press, 2012, [doi:10.23943/princeton/9780691153896.001.0001](https://doi.org/10.23943/princeton/9780691153896.001.0001), Chapters 6–7 (Hybrid invariance principle and robustness).
