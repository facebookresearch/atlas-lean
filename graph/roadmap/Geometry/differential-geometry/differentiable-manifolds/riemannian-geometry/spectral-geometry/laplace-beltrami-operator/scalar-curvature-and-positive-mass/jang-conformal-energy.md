# Conformal energy estimate on the exterior Jang graph

On the [exterior Jang graph](exterior-jang-graph.md) $\Sigma$ in dimensions
$3\le n\le7$ with the hypotheses there, let $\bar g$ be the graph metric,
$h$ its second fundamental form for the downward normal, and $k$ the
restriction of the vertically extended tensor. Pull $\mu,J$ back from the
base, retaining the base norm of $J$. Write $c_n=(n-2)/(4(n-1))$ and
$dV=dV_{\bar g}$. For every real $\phi\in C_c^1(\Sigma)$,

$$
\begin{aligned}
\int_\Sigma (|d\phi|_{\bar g}^2+c_n R_{\bar g}\phi^2)\,dV
&\ge \frac{n}{2(n-1)}\int_\Sigma |d\phi|_{\bar g}^2\,dV\\
&\quad+c_n\int_\Sigma\big(2(\mu-|J|_g)+|h-k|_{\bar g}^2\big)\phi^2\,dV.
\end{aligned}
$$

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Weighted asymptotic flatness for initial data](weighted-flat-initial-data.md)
- [The Jang equation and its capillarity term](jang-operator.md)
- [Exterior Jang graph and its cylindrical ends](exterior-jang-graph.md)
- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Riemannian volume](../../../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Schoen–Yau scalar curvature identity on the Jang graph](schoen-yau-graph-identity.md)

## Sources

- M. Eichmair, [*The Jang equation reduction of the spacetime positive energy theorem in dimensions less than eight*](https://arxiv.org/abs/1206.2553v3), Comm. Math. Phys. 319 (2013), arXiv:1206.2553v3, §2, Proposition 9, compactly supported case of (9), and proof (10)–(11), p. 9.
