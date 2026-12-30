# A weakly Gaussian-divisible Wigner family matching entry moments

Let $H_N$ be a [real symmetric Wigner family](subexponential-wigner-matrix-family.md). There are constants $C,c>0$ such that for $0<t<c$ (with $t<1$), there is a real symmetric Wigner matrix $\widetilde H_N$ and an independent real symmetric Wigner matrix $W_N$ with centered Gaussian entries such that

$$
M_N(t)=\sqrt{1-t}\,\widetilde H_N+\sqrt t\, W_N
$$

is a Wigner matrix and, for each upper-triangular entry,

$$
\mathbb E[M_{ij}(t)^k]=\mathbb E[H_{ij}^k]\quad (1\le k\le 3),\qquad
\bigl|\mathbb E[M_{ij}(t)^4]-\mathbb E[H_{ij}^4]\bigr|\le Ct N^{-2}.
$$

The small parameter $t$ may depend on $N$. This is a construction of a moment-matched comparison family, not the assertion that the original $H_N$ itself is Gaussian-divisible.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)

## Proof depends on

- [Layer-cake formula for powers](../../../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md) — uniform fourth-moment bound
- [Fourth moment of a centered Gaussian](../../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integral-pow-four-gaussian-real.md) — Gaussian contribution
- [Standard-normal upper-tail bound](../../../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-real-ioi-le-half-exp.md) — tails of the comparison entries

## Expansion

Link the scalar moment-matching lemma with uniform tails. For each $B\ge 1$ there must be constants $a,K>0$ and $0<t_0<1$ with the following property. Given real $m_3,m_4,t$ with $1+m_3^2\le m_4\le B$ and $0<t<t_0$, one can choose independent real random variables $X$ (centered with variance one) and $G$ (standard normal) so that $Y=\sqrt{1-t}\,X+\sqrt t\,G$ and $X$ satisfy

$$
\mathbb P(|X|>x)\le a^{-1}e^{-x^a}\quad(x>0),\qquad
\mathbb E[Y^3]=m_3,\qquad |\mathbb E[Y^4]-m_4|\le Kt.
$$

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §6, Lemma 6.1 and (6.1)–(6.2), p. 211. The lemma explicitly uses a Gaussian Wigner matrix independent of $\widetilde H_N$.
- [L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society, 2017 (Lemma 16.2)][erdosYau2017CLN28] (not read; unverified).

[erdosYau2017CLN28]: https://doi.org/10.1090/cln/028
