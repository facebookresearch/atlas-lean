# Elementary relations in the convex order

Let $\mu, \nu, \mu_i, \nu_i, \mu' \in \mathcal M$, in the notation of the page on [convex order for finite measures](convex-order-of-finite-measures.md).

1. If $\mu \preceq_C \nu$, then $\mu$ and $\nu$ have the same mass and the same first moment $\int x\,d\mu = \int x\,d\nu$.
2. If $\mu$ and $\nu$ have the same mass and first moment and $\int \varphi\,d\mu \le \int \varphi\,d\nu$ for every convex $\varphi$ with $|\varphi(x)| \le a|x| + b$ for some constants $a, b$, then $\mu \preceq_C \nu$.
3. For an atom $\delta = \alpha \delta_x$ with $\alpha > 0$, $\delta \preceq_C \nu$ if and only if $\nu$ has mass $\alpha$ and barycenter $x$.
4. If $\mu_i \preceq_C \nu_i$ for $i = 1, \dots, n$, then $\sum_i \mu_i \preceq_C \sum_i \nu_i$.
5. If $\mu$ and $\mu'$ have the same mass and barycenter, $a < b$, $\mu$ is concentrated on $[a, b]$ and $\mu'$ on $\mathbb R \setminus\, ]a, b[$, then $\mu \preceq_C \mu'$.
6. If $\mu$ and $\mu'$ have the same mass and barycenter, $a < b$, $\mu - (\mu \wedge \mu')$ is concentrated on $[a, b]$ and $\mu' - (\mu \wedge \mu')$ on $\mathbb R \setminus\, ]a, b[$, where $\mu \wedge \mu'$ is the largest measure below both, then $\mu \preceq_C \mu'$.

## Depends on

- [Convex order and martingale transport plans for finite measures](convex-order-of-finite-measures.md)

## Proof depends on

- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Proof

1. Apply the definition to the convex functions $\pm 1$ and $\pm x$.
2. Let $\varphi$ be convex and, for $n \ge 1$, let $\varphi_n$ equal $\varphi$ on $[-n, n]$ and continue it affinely outside with the one-sided derivatives $\varphi'_-(-n)$ and $\varphi'_+(n)$. Each $\varphi_n$ is convex with linear growth, $\varphi_1 \le \varphi_n \le \varphi_{n+1} \le \varphi$, because a convex function lies above its tangent lines, and $\varphi_n \to \varphi$ pointwise. Since $\varphi_1$ has linear growth it is integrable for $\mu$ and $\nu$, so monotone convergence applied to $\varphi_n - \varphi_1$ gives $\int \varphi_n\,d\mu \to \int \varphi\,d\mu$, and likewise for $\nu$.
3. One direction is part 1. Conversely, if $\nu$ has mass $\alpha$ and barycenter $x$, Jensen's inequality for the probability measure $\nu/\alpha$ gives $\int \varphi\,d\nu \ge \alpha \varphi(x) = \int \varphi\,d\delta$ for convex $\varphi$.
4. Integrals are additive in the measure.
5. For convex $\varphi$ let $\psi$ be the affine function with $\psi(a) = \varphi(a)$ and $\psi(b) = \varphi(b)$. By convexity $\varphi \le \psi$ on $[a, b]$ and $\varphi \ge \psi$ outside $]a, b[$. Since $\mu$ and $\mu'$ have the same mass and barycenter,

    $$\int \varphi\,d\mu \le \int \psi\,d\mu = \int \psi\,d\mu' \le \int \varphi\,d\mu'.$$

6. The measures $\mu - (\mu \wedge \mu')$ and $\mu' - (\mu \wedge \mu')$ lie in $\mathcal M$ and have the same mass and first moment, so part 5 applies to them (part 3 if they vanish), and part 4 adds $\mu \wedge \mu' \preceq_C \mu \wedge \mu'$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 2.2, the remarks after Definition 2.1 and Examples 2.2–2.5.
- J. Wiesel and E. Zhang, "An optimal transport-based characterization of convex order", *Dependence Modeling* 11(1), 2023, read from <https://arxiv.org/abs/2207.01235v3>: Corollary 3.2 and its proof, through Theorem 1.1 and Proposition 3.1, for part 2: for probability measures on $\mathbb R$ with finite first moment, the infimum of $\int f\,d\nu - \int f\,d\mu$ over convex Lipschitz $f$ equals the infimum over all convex $f$. On $\mathbb R$ a convex function with linear growth is Lipschitz, and measures of the same mass $k > 0$ reduce to this case by normalization.
