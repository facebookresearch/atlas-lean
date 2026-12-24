# Zeroing CBF robustness and input-to-state safety

When a disturbance enters a CBF-filtered control-affine system through its input channel, an input-to-state safe barrier function keeps an enlarged safe set forward invariant, and the enlargement vanishes as the disturbance bound does.

Let $E$ and $U$ be real inner product spaces, let $D \subseteq E$ be open, let $f : E \to E$, $g : E \to \mathcal{L}(U, E)$, and $k : E \to U$ be arbitrary maps (no finite-dimension or Lipschitz regularity is assumed), and consider a classical trajectory of the closed loop with a disturbance in the input channel,

$$
\dot x = f(x) + g(x)\bigl(k(x) + d(t)\bigr), \qquad \|d\|_\infty \le \bar d,
$$

and write $\bar f(x) = f(x) + g(x)(k(x))$. Let $h : E \to \mathbb{R}$ be continuously differentiable on $D$ with $C = \{x \in D : h(x) \ge 0\}$, let $\alpha$ be an extended class-$\mathcal{K}_\infty$ function and $\iota$ a class-$\mathcal{K}$ function, and suppose that $h$ is an **input-to-state safe barrier function**: for all $x \in D$ and all $\mu \in U$ with $\|\mu\| \le \bar d$,

$$
Dh(x)(\bar f(x)) + Dh(x)(g(x)\,\mu) \ge -\alpha(h(x)) - \iota(\|\mu\|).
$$

Put $\beta(r) = -\alpha(-r)$ and $\gamma = \beta^{-1} \circ \iota$.

**Theorem (Kolathaya–Ames).** For every disturbance with $\|d\|_\infty \le \bar d$, along every existing classical trajectory in $D$ on $[0, T]$, the set $C_d = \{x \in D : h(x) + \gamma(\|d\|_\infty) \ge 0\}$ is forward invariant. In particular, for $\alpha(r) = \lambda r$ with $\lambda > 0$, $C_d = \{x \in D : h(x) + \frac{1}{\lambda}\iota(\|d\|_\infty) \ge 0\}$.

Here $\|d\|_\infty=\sup_{s\in\mathbb R}\|d(s)\|$ is the pointwise supremum. Forward invariance means that, on any interval $I$ containing $0$, every trajectory $x:I\to D$ satisfying the differential equation at every time in $I$ and starting in $C_d$ remains in $C_d$ for all $t\in I$ with $t\ge 0$.

## Expansion

Statement prerequisites:

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

Proof prerequisites:

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Background

- [Input-to-state stability and ISS-Lyapunov characterization](input-to-state-stability-and-iss-lyapunov-characterization.md): stability analogue of input-to-state safety.

## Sources

- S. Kolathaya and A. D. Ames, *Input-to-State Safety With Control Barrier Functions*, IEEE Control Systems Letters 3(1) (2019), 108–113, [doi:10.1109/lcsys.2018.2853698](https://doi.org/10.1109/lcsys.2018.2853698), Definition 4, Theorem 1 and Remark 4, numbering of arXiv:1803.03035v3.
- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961), robustness of zeroing control barrier functions.
