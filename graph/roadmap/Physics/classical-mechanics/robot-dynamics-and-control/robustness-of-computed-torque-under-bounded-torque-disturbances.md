# Robustness of computed-torque control under bounded torque disturbances

When a computed-torque controller suffers an additive unmodeled acceleration mismatch $d(t) = -M(q)^{-1}\Delta\tau(t)$ bounded by $\|d(t)\|_2 \le \delta$, the tracking error state $(e(t), \dot e(t))$ remains globally uniformly ultimately bounded within a ball whose radius is linear in $\delta$.

Under the hypotheses of computed-torque control with symmetric positive-definite gains $K_p, K_d \in \mathbb{R}^{n \times n}$, suppose the actual plant dynamics contain a model mismatch or disturbance torque $\Delta\tau(t)$, so the closed-loop error state $z(t) = (e(t), \dot e(t)) \in \mathbb{R}^{2n}$ satisfies

$$
\dot z = A_e z + B_e d(t), \qquad A_e = \begin{bmatrix} 0 & I_n \\ -K_p & -K_d \end{bmatrix}, \quad B_e = \begin{bmatrix} 0 \\ I_n \end{bmatrix},
$$

where $d(t) = -M(q(t))^{-1}\Delta\tau(t)$ is continuous and satisfies $\|d(t)\|_2 \le \delta$ for all $t \ge 0$ (for instance, $\delta = m_{\min}^{-1}\bar\tau$ when $M(q) \succeq m_{\min} I_n$ and $\|\Delta\tau(t)\|_2 \le \bar\tau$). Because $A_e$ is Hurwitz, fix any symmetric positive-definite $Q \in \mathbb{R}^{2n \times 2n}$ and let $P \succ 0$ be the unique symmetric positive-definite solution of the continuous Lyapunov equation $A_e^\top P + P A_e = -Q$, with eigenvalues $0 < \lambda_{\min}(P) \le \lambda_{\max}(P)$ and $q_{\min} = \lambda_{\min}(Q) > 0$.

**Theorem.** Along every closed-loop solution $z(t)$ with $V(z) = z^\top P z$, for every $t \ge 0$,

$$
\|z(t)\|_2 \le \sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}} \, e^{-\gamma t} \|z(0)\|_2 + \frac{2\|P B_e\|_2}{q_{\min}} \frac{\lambda_{\max}(P)}{\lambda_{\min}(P)} \, \delta, \qquad \gamma = \frac{q_{\min}}{2\lambda_{\max}(P)} > 0.
$$

In particular, the closed-loop error is input-to-state stable with respect to $d$, so every trajectory is globally uniformly ultimately bounded in a ball of radius linear in $\delta$.

**Proof.** Differentiating $V(z) = z^\top P z$ along $\dot z = A_e z + B_e d$ gives

$$
\dot V = -z^\top Q z + 2 z^\top P B_e d \le -q_{\min}\|z\|_2^2 + 2\|P B_e\|_2 \delta \|z\|_2.
$$

Writing $W = \sqrt{V} \ge 0$ gives $\sqrt{\lambda_{\min}(P)}\|z\|_2 \le W$ and $W \le \sqrt{\lambda_{\max}(P)}\|z\|_2$. Wherever $W(t) > 0$, $W$ is differentiable with

$$
\frac{dW}{dt} = \frac{\dot V}{2W} \le -\frac{q_{\min}}{2\lambda_{\max}(P)} W + \frac{\|P B_e\|_2}{\sqrt{\lambda_{\min}(P)}}\delta = -\gamma W + \frac{\|P B_e\|_2}{\sqrt{\lambda_{\min}(P)}}\delta,
$$

and at any instant where $W(t) = 0$ (so $z(t) = 0$), the upper right Dini derivative $D^+ W(t)$ satisfies

$$
D^+ W(t) = \sqrt{d(t)^\top B_e^\top P B_e d(t)} \le \frac{\|P B_e\|_2}{\sqrt{\lambda_{\min}(P)}}\delta,
$$

satisfying the same differential inequality (using $P B_e = P^{1/2} P^{1/2} B_e$ and $\|P^{1/2} B_e\|_2 \le \|P^{-1/2}\|_2 \|P B_e\|_2$). Applying the Grönwall comparison lemma for Dini derivatives to $W(t)$ yields

$$
W(t) \le e^{-\gamma t} W(0) + \frac{\|P B_e\|_2}{\gamma \sqrt{\lambda_{\min}(P)}}\delta = e^{-\gamma t} W(0) + \frac{2\lambda_{\max}(P)\|P B_e\|_2}{q_{\min}\sqrt{\lambda_{\min}(P)}}\delta;
$$

dividing by $\sqrt{\lambda_{\min}(P)}$ and using $W(0) \le \sqrt{\lambda_{\max}(P)}\|z(0)\|_2$ gives the stated bound.

## Depends on

- [Computed-torque inverse-dynamics trajectory tracking](computed-torque-inverse-dynamics-tracking-control.md)

## Proof depends on

- [Computed-torque inverse-dynamics trajectory tracking](computed-torque-inverse-dynamics-tracking-control.md)
- [Lyapunov, asymptotic, and BIBO stability of linear systems](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/lyapunov-asymptotic-and-bounded-input-bounded-output-stability-of-linear-systems.md)

## Sources

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Section 4.5.2 (computed torque control), pp. 190–193.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 8 (Motion Control), Robust inverse dynamics control.
