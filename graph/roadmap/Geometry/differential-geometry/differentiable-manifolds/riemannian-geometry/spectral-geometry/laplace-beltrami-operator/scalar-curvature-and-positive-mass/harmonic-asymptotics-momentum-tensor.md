# Harmonic asymptotics of the metric and momentum tensor

Let $(M^n,g,k)$ be asymptotically flat of type $(p,q,q_0,\alpha)$.
Harmonic asymptotics in the momentum-tensor convention mean that one can
choose a $C^{3,\alpha}$ exterior chart, a $C^{2,\alpha}$ function $u$ and
a $C^{2,\alpha}$ vector field $Y$ so that, on the end,

$$
\begin{aligned}
g_{ij}&=u^{4/(n-2)}\delta_{ij},\\
\pi_{ij}&=u^{2/(n-2)}\big(\partial_iY_j+\partial_jY_i
 -(\operatorname{div}_{\delta}Y)\delta_{ij}\big),\\
u&=1+a r^{2-n}+O^{2,\alpha}(r^{1-n}),\\
Y_i&=b_i r^{2-n}+O^{2,\alpha}(r^{1-n}).
\end{aligned}
$$

Here $r=|x|$, $a,b_1,\ldots,b_n$ are real constants, and $Y_i$ and the
divergence use the Euclidean metric $\delta$. It is $\pi=k-(\operatorname{tr}_g k)g$,
not $k$, that appears in the second line.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Weighted asymptotic flatness for initial data](weighted-flat-initial-data.md)
- [Conformal scaling](../../../conformal-classes-of-riemannian-metrics/conformal-scale.md)

## Proof depends on

None.

## Sources

- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, §2, Definitions 3–4, pp. 6–7; component formula in the proof of Lemma 5, p. 11.
