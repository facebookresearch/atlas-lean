# Zero–one law for the dimension of the SLE trace

Let $\gamma$ be chordal $\mathrm{SLE}_\kappa$ from $0$ to $\infty$ in $\mathbb H$, with $\kappa>0$. The Hausdorff dimension of $\gamma([0,\infty))$ is almost surely a constant. In particular for any fixed $d\in[0,2]$ the probability that this dimension equals $d$ is either zero or one.

## Depends on

- [Existence of the chordal SLE trace](rohde-schramm-existence-of-sle-trace.md)

## Proof depends on

- [Blumenthal's zero–one law](../../stochastic-calculus/blumenthal-zero-one-law/zero-one-natural-germ.md)

## Proof sketch

Write $D_j=\dim_{\mathrm H}(\gamma([0,2^j]))$ for integer $j$. These increase with $j$ and have the same distribution by Brownian driving scale invariance and invariance of Hausdorff dimension under a Euclidean dilation. Ordered real random variables with the same distribution agree almost surely. Thus, on one event of full probability, all the $D_j$ agree, and the dimension of the full trace agrees with their common value by countable stability of Hausdorff dimension. Each $D_j$ depends only on the initial segment of Brownian motion through $2^j$. The common dimension is consequently measurable with respect to the completed Brownian germ at zero, which is trivial by Blumenthal's zero–one law. No corresponding assertion about the dimension of a hull boundary follows from this argument, since the boundaries do not form an increasing family.

## Sources

- V. Beffara, [*Hausdorff dimensions for SLE6*](https://arxiv.org/abs/math/0204208v3), Ann. Probab. 32 (2004), 2606–2629, Lemma 3 and its proof (which uses scaling, not the locality specific to $\kappa=6$).
- V. Beffara, [*The dimension of the SLE curves*](https://doi.org/10.1214/07-AOP364), Ann. Probab. 36 (2008), 1421–1452, §1, Lemma 3.
