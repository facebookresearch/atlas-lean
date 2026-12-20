# Slotine–Li adaptive manipulator tracking control

When the inertial parameters $\pi \in \mathbb{R}^p$ of a $C^1$ manipulator are unknown, pairing the passivity-based regressor law $\tau = Y(q, \dot q, \dot q_r, \ddot q_r)\hat\pi - K_d s$ with the gradient parameter update $\dot{\hat\pi} = -\Gamma Y^\top s$ guarantees bounded parameter estimates and global asymptotic trajectory tracking via Barbalat's lemma.

Consider an $n$-DOF manipulator $M(q; \pi)\ddot q + C(q, \dot q; \pi)\dot q + g(q; \pi) = \tau$ with unknown constant inertial parameter vector $\pi \in \mathbb{R}^p$, $C^1$ functions $M, C, g$ (so $C(q, \dot q; \pi)$ is bounded on bounded sets), uniform mass-matrix bounds $0 < m_{\min} I_n \preceq M(q; \pi) \preceq m_{\max} I_n$, skew-symmetry of $\dot M - 2C$, and linear-in-parameters regressor identity

$$
M(q; \pi)\ddot q_r + C(q, \dot q; \pi)\dot q_r + g(q; \pi) = Y(q, \dot q, \dot q_r, \ddot q_r)\pi,
$$

where $Y$ is $C^1$ and bounded on bounded sets of $(q, \dot q, \dot q_r, \ddot q_r)$. Let $q_d, \dot q_d, \ddot q_d$ be continuous and bounded on $[0, \infty)$, fix symmetric positive-definite matrices $\Lambda, K_d \in \mathbb{R}^{n \times n}$ and $\Gamma \in \mathbb{R}^{p \times p}$, set $\tilde q = q - q_d$, $\dot q_r = \dot q_d - \Lambda \tilde q$, $s = \dot{\tilde q} + \Lambda \tilde q$, and $\tilde\pi = \hat\pi - \pi$, and apply the **Slotine–Li adaptive controller**

$$
\tau = Y(q, \dot q, \dot q_r, \ddot q_r)\hat\pi - K_d s, \qquad \dot{\hat\pi} = -\Gamma Y(q, \dot q, \dot q_r, \ddot q_r)^\top s.
$$

**Theorem (Slotine–Li, 1987).** Every closed-loop solution exists for all $t \ge 0$, satisfies the Lyapunov inequality for the composite energy

$$
V(t) = \frac{1}{2} s^\top M(q) s + \frac{1}{2}\tilde\pi^\top \Gamma^{-1}\tilde\pi,
$$

namely

$$
\dot V(t) = -s(t)^\top K_d s(t) \le 0,
$$

so $s(t)$ and $\hat\pi(t)$ remain globally bounded on $[0, \infty)$ with $s \in L^2([0, \infty))$, and the tracking errors converge globally: $\tilde q(t) \to 0$ and $\dot{\tilde q}(t) \to 0$ as $t \to \infty$ (even without persistent excitation of $\hat\pi \to \pi$).

**Proof.** Because $M, C, g, Y$ are $C^1$ and $M \succeq m_{\min} I_n$, the closed-loop ODE in $(q, \dot q, \hat\pi)$ is locally Lipschitz. The closed-loop error dynamics are $M(q)\dot s + C(q, \dot q) s + K_d s = Y\tilde\pi$. Differentiating $V$ and applying skew-symmetry of $\dot M - 2C$ together with $\dot{\tilde\pi} = \dot{\hat\pi} = -\Gamma Y^\top s$ gives

$$
\dot V = s^\top(Y\tilde\pi - K_d s) + \tilde\pi^\top \Gamma^{-1}(-\Gamma Y^\top s) = -s^\top K_d s \le 0.
$$

Thus $V(t) \le V(0)$ on the maximal existence interval, bounding $s$ and $\tilde\pi$ (hence $\hat\pi$). Since $\dot{\tilde q} + \Lambda \tilde q = s$ is a stable linear filter driven by bounded $s$ and $q_d, \dot q_d$ are bounded, $q$ and $\dot q$ remain bounded, preventing finite-time escape so every solution exists for all $t \ge 0$. Integrating $\lambda_{\min}(K_d)\int_0^T \|s(t)\|_2^2\,dt \le V(0) - V(T) \le V(0)$ yields $s \in L^2([0, \infty))$. Boundedness of $(q, \dot q, \dot q_r, \ddot q_r, \tilde\pi)$ and $C^1$ continuity of $C, Y$ imply that $\dot s = M(q)^{-1}(Y\tilde\pi - C s - K_d s)$ is uniformly bounded on $[0, \infty)$. Therefore $t \mapsto s(t)^\top K_d s(t)$ is uniformly continuous with finite integral, so Barbalat's lemma gives $s(t) \to 0$, and the stable filter $\dot{\tilde q} + \Lambda\tilde q = s$ yields $\tilde q(t) \to 0$ and $\dot{\tilde q}(t) \to 0$.

## Depends on

- [Passivity-based Slotine–Li trajectory tracking control](passivity-based-slotine-li-trajectory-tracking.md)
- [Barbalat's lemma](../../../Analysis/control-theory/optimal-robust-and-adaptive-control/adaptive-control/barbalat-s-lemma.md)

## Proof depends on

- [Passivity-based Slotine–Li trajectory tracking control](passivity-based-slotine-li-trajectory-tracking.md)
- [Barbalat's lemma](../../../Analysis/control-theory/optimal-robust-and-adaptive-control/adaptive-control/barbalat-s-lemma.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Sources

- J.-J. E. Slotine and W. Li, *On the Adaptive Control of Robot Manipulators*, International Journal of Robotics Research 6(3) (1987), 49–59, [doi:10.1177/027836498700600303](https://doi.org/10.1177/027836498700600303), adaptive manipulator tracking control and Lyapunov stability proof.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 8 (Motion Control), Adaptive control of manipulators.
