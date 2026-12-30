# Noiseless manifold sampling conditions

In the noiseless sampling model, $X_1,\ldots,X_n$ are independent observations with common Borel probability law $P$ on $\mathbb R^D$. Its support $M$ is a compact embedded manifold without boundary of known dimension $d\ge1$. It has positive reach: at sufficiently small distance from $M$ the nearest point in $M$ is unique.

For $x\in M$ and $t>0$ set

$$\rho_x(t)=\frac{P(\overline B(x,t/2))}{t^d},\qquad \rho_*(t)=\inf_{x\in M}\rho_x(t),\qquad \rho=\lim_{t\downarrow0}\rho_*(t),$$

with Euclidean balls and values at zero given by right limits. The local mass regularity condition is as follows:

- Each $\rho_x$ is bounded and continuous in $t$, differentiable on $(0,t_0)$ for some common $t_0>0$, and right differentiable at zero.
- There are finite constants $C_1,C_2$ with $\sup_{x\in M,\,0\le t\le t_0}|\rho_x'(t)|\le C_1$ and $\sup_{0\le t\le t_0}|\rho_*'(t)|\le C_2$.

The positive mass condition is $\rho>0$.

The source's Assumption A2 (arXiv:1303.7117v3, p. 9) also asks the derivative of $\rho_x$ to be bounded away from zero near zero. That requirement is left out here, because the laws the source says satisfy A2 do not meet it: the remark following A2 (p. 9) says a smooth density bounded away from zero satisfies A2, and for the uniform law on the unit circle, the law of Example 13 and Fig. 6 (p. 20), $\rho_x(t)=\frac{2}{\pi t}\arcsin\frac{t}{4}=\frac{1}{2\pi}+O(t^2)$, so $\rho_x'(t)\to0$ as $t\downarrow0$. Without that requirement both laws satisfy the condition, and the bounds $C_1$ and $C_2$ are unchanged.

## Depends on

- [Manifold without boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/manifold-without-boundary.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, notation and (1)–(2), p. 4, and §3, (6)–(8), A1 and A2, pp. 8–9, with the positivity hypothesis of Theorem 3, p. 11; the remark following A2, p. 9, and Example 13 with Fig. 6, p. 20.
