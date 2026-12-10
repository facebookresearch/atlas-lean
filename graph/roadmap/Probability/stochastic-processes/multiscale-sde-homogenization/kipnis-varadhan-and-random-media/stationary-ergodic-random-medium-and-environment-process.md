# Stationary ergodic random medium and environment-viewed-from-the-particle process

A diffusion in a stationary ergodic random medium induces a stationary Markov process $\eta_t = \tau_{X_t}\omega$ on the environment space, reducing spatial homogenization to an additive functional of the environment process.

Let $d \ge 1$, let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space equipped with a measurable group of measure-preserving transformations $(\tau_x)_{x \in \mathbb{R}^d}$ ($\tau_0 = \mathrm{id}$, $\tau_{x+y} = \tau_x \circ \tau_y$) that is **ergodic**: every shift-invariant event $A \in \mathcal{F}$ satisfies $\mathbb{P}(A) \in \{0, 1\}$. A **uniformly elliptic stationary random diffusion medium** is a measurable matrix field $a : \Omega \to \mathbb{R}^{d \times d}_{\mathrm{sym}}$ such that $x \mapsto a(\tau_x \omega)$ is $C^2$ on $\mathbb{R}^d$ with uniformly bounded first and second spatial derivatives (so $\nabla \cdot a(\tau_\cdot \omega)$ and $\sqrt{2 a(\tau_\cdot \omega)}$ are globally Lipschitz) and satisfies

$$
\lambda |\xi|^2 \le \xi^\top a(\omega) \xi \le \Lambda |\xi|^2 \qquad \text{for all } \xi \in \mathbb{R}^d,\; \mathbb{P}\text{-a.e. } \omega \in \Omega,
$$

for deterministic constants $0 < \lambda \le \Lambda < \infty$. For each $\omega \in \Omega$, let $(X_t)_{t \ge 0}$ be the unique strong solution of the divergence-form diffusion in the medium $a(\tau_x \omega)$:

$$
dX_t = (\nabla \cdot a)(\tau_{X_t} \omega)\, dt + \sqrt{2 a(\tau_{X_t} \omega)}\, dW_t, \qquad X_0 = 0,
$$

with generator $\mathcal{L}_\omega = \nabla \cdot (a(\tau_x \omega) \nabla)$ on $\mathbb{R}^d$. The **environment viewed from the particle** is the $\Omega$-valued Markov process

$$
\eta_t := \tau_{X_t} \omega, \qquad t \ge 0.
$$

With horizontal derivatives $(D_i F)(\omega) := \left.\frac{\partial}{\partial x_i} F(\tau_x \omega)\right|_{x=0}$ on $L^2(\mathbb{P})$, the environment process $(\eta_t)_{t \ge 0}$ is stationary, ergodic, and reversible with respect to $\mathbb{P}$, with symmetric nonpositive generator $\mathcal{L}_{\mathrm{env}} = \sum_{i,j=1}^d D_i (a_{ij} D_j)$.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)
- [Dirichlet-form Hilbert spaces $\mathcal{H}_1$ and $\mathcal{H}_{-1}$ of a reversible Markov process](reversible-markov-process-h1-and-h-minus-1-spaces.md)

## Proof depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)
- [Dirichlet-form Hilbert spaces $\mathcal{H}_1$ and $\mathcal{H}_{-1}$ of a reversible Markov process](reversible-markov-process-h1-and-h-minus-1-spaces.md)

## Sources

- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 9, Sections 9.1–9.2, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
- S. M. Kozlov, *Averaging of random operators*, Math. USSR Sb. 37 (1980), 167–180, Section 1, [IOPscience](https://doi.org/10.1070/SM1980v037n02ABEH001948).
