# Tightness of sequences of Euclidean-valued half-line Skorokhod laws

Let $d\ge1$ be an integer and let $(\mu_n)_{n\ge1}$ be Borel probability measures on $D^d=D([0,\infty),\mathbb R^d)$ with the local $J_1$ topology. Write $|\cdot|$ for the maximum norm, $\|x\|_S=\sup_{0\le t\le S}|x(t)|$, and $w'$ for the half-line oscillation modulus. The sequence is tight if and only if for every $S,\eta>0$,

$$
\lim_{K\to\infty}\limsup_{n\to\infty}\mu_n\{x:\|x\|_S\ge K\}=0,
\qquad
\lim_{\delta\downarrow0}\limsup_{n\to\infty}\mu_n\{x:w'(x,\delta,S)\ge\eta\}=0.
$$

In place of the first limit one may require, for each rational $t\in[0,S]$, that $\lim_{K\to\infty}\limsup_{n\to\infty}\mu_n\{x:|x(t)|\ge K\}=0$.

## Depends on

- [Local Skorokhod J1 topology on the half-line](local-j1-metric.md)
- [Half-line oscillation modulus for Euclidean-valued paths](half-line-oscillation-modulus.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Prokhorov’s theorem: tight sets of probability measures are relatively compact](../../prokhorov-theorem-on-a-polish-space.md) (the definition of tightness)

## Proof depends on

- [Half-line Skorokhod space with Euclidean values is Polish](local-j1-polish.md)
- [Vanishing and measurability of the Euclidean half-line oscillation modulus](half-line-modulus-regularity.md)
- [Relative compactness of Euclidean-valued path families on the half-line](half-line-path-relative-compactness.md)
- [Prokhorov’s theorem: tight sets of probability measures are relatively compact](../../prokhorov-theorem-on-a-polish-space.md)

## Expansion

State the compact-set construction from the asymptotic probability bounds, the treatment of a finite initial segment of the laws, and the compact-to-tight direction of Prokhorov’s theorem.

## Sources

- R. J. Williams, [*Summary of results on path spaces and convergence in distribution for stochastic processes*](https://mathweb.ucsd.edu/~williams/courses/m28917/pathspaceconv.pdf), October 2, 2017, §C.1, (4), p. 4, §D.1, Definition D.3 and Theorem D.4, p. 7, and §D.2, Theorem D.7 and its following remark, p. 8. Williams refers to Billingsley (1999), Theorem 16.8, for the proof; the displayed form here is Williams’s.
