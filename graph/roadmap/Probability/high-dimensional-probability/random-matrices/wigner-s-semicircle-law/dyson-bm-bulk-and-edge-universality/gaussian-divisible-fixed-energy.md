# Fixed-energy bulk tests after a short Gaussian flow

Consider the Gaussian-divisible case of the fixed-energy claim of Bourgade, Erdős,
Yau and Yin (not read; unverified). Fix $\beta\in\{1,2\}$, $0<\kappa\le 2$, an integer
$k\ge 1$ and a continuous compactly supported $O:\mathbb R^k\to\mathbb R$.

For $N\ge 2$ and $0<s<s_0<1$ let $X_N(s)$ be independent of a standard bulk-scaled
GOE ($\beta=1$) or GUE ($\beta=2$) matrix $G_N$. Use the row normalization of the
[reverse matching problem](reverse-flow-moment-matching.md):

$$
M_N(s)=\sqrt{1-s}\,X_N(s)+\sqrt{s}\,D_N,\qquad
D_N=\sqrt{\frac{N}{N+2/\beta-1}}\,G_N.
$$

Require both $X_N(s)$ and $M_N(s)$ to satisfy the generalized Wigner hypotheses of
Definition 2.1 and (2.1) (not read; unverified) uniformly in $N,s$: independent centered
entries on and above the diagonal, variance row sums one, variances comparable to $1/N$, a uniform bound
on a sufficiently high moment of the $\sqrt N$-scaled entries and, off the diagonal
in the complex case, comparable component variances with independent components or
isotropic law.

The short-flow target is to find $\delta>0$ and deterministic $0<s_N<s_0$ with
$s_N\le N^{-\delta}$ for all sufficiently large $N$, such that the
[fixed-energy tests](fixed-energy-correlation-test.md) satisfy

$$
\lim_{N\to\infty}\sup_{|E|\le 2-\kappa}
\bigl|T_N(M_N(s_N),E;O)-T_N(G_N,E;O)\bigr|=0.
$$

The same choice of $s_N$ is required throughout the energy interval.

## Depends on

- [Fixed-energy tests of eigenvalue correlation measures](fixed-energy-correlation-test.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)
- [Reverse moment matching with a Gaussian component for generalized Wigner matrices](reverse-flow-moment-matching.md)

## Proof depends on

- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Homogenization of coupled Dyson Brownian motion](dyson-bm-homogenization-and-fixed-energy-relaxation.md)

## Expansion

The relaxation estimate needs quantitative control of the random displacement from
the initial spectra after homogenization, at a fixed energy rather than after energy
averaging. Separate this estimate from the choice of flow time. Account for the
finite-moment hypothesis, the real diagonal normalization and the passage to compactly
supported continuous tests in both symmetry classes.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau and J. Yin, [*Fixed energy universality for generalized Wigner matrices*](https://doi.org/10.1002/cpa.21624), Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, Definition 2.1, (2.1), Theorem 2.2 and §4, Lemma 4.1 (not read; unverified). The row normalization specifies the comparison family here, not the notation of the lemma.
