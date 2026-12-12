# Characterization of Archimedean copulas by d-monotone generators

A generator psi defines a d-dimensional Archimedean copula exactly when psi is d-monotone, and these copulas are the survival copulas of l1-norm symmetric distributions.

**Theorem (McNeil and Nešlehová).** Let $d\ge2$ and let $\psi:[0,\infty)\to[0,1]$ be continuous and nonincreasing with $\psi(0)=1$, $\lim_{x\to\infty}\psi(x)=0$, strictly decreasing on $[0,\inf\{x:\psi(x)=0\})$, and let $\psi^{-1}$ denote its pseudo-inverse on $[0,1]$. The function

$$
C_\psi(u_1,\dots,u_d)=\psi\big(\psi^{-1}(u_1)+\dots+\psi^{-1}(u_d)\big),\qquad u\in[0,1]^d,
$$

is a $d$-dimensional copula if and only if $\psi$ is $d$-monotone on $(0,\infty)$: $\psi$ is $d-2$ times differentiable with $(-1)^k\psi^{(k)}\ge0$ for $0\le k\le d-2$ and $(-1)^{d-2}\psi^{(d-2)}$ nonincreasing and convex. Moreover $C_\psi$ is a copula if and only if it is the survival copula of $R\,S$, where $S$ is uniform on the unit simplex $\{s\ge0:\sum s_i=1\}$ and $R>0$ is independent of $S$ with $\psi$ the Williamson $d$-transform of the law of $R$. In particular $C_\psi$ is a copula in every dimension if and only if $\psi$ is completely monotone.

## Expansion

One direction computes the survival function of $RS$: for $x\ge0$, $P(RS>x)=\int(1-\sum x_i/r)_+^{d-1}dF_R(r)$, which is the Williamson transform evaluated at $\sum x_i$, hence $C_\psi$ is its survival copula; Williamson's theorem identifies these transforms with the $d$-monotone functions. The other direction uses that the $C_\psi$-volume of boxes is a $d$-th order difference of $\psi$, nonnegative only under $d$-monotonicity. Pages needed: $d$-monotone functions, the Williamson transform and its inversion, and the complete monotonicity limit via Bernstein's theorem.

## Depends on

- [Archimedean construction from a function ψ](../distribution-functions/copulas/archimedean-copula.md)
- [Archimedean pseudo-inverse](../distribution-functions/copulas/generator-pseudo-inv.md)

## Proof depends on

- [Archimedean construction from a function ψ](../distribution-functions/copulas/archimedean-copula.md)
- [Archimedean pseudo-inverse](../distribution-functions/copulas/generator-pseudo-inv.md)
- [Bivariate copula](../distribution-functions/copulas/is-copula.md)

## Sources

- A. J. McNeil and J. Nešlehová, Multivariate Archimedean copulas, d-monotone functions and l1-norm symmetric distributions, Annals of Statistics 37(5B) (2009), 3059-3097, Theorem 2.2, <https://doi.org/10.1214/07-AOS556>
- C. H. Kimberling, A probabilistic interpretation of complete monotonicity, Aequationes Mathematicae 10 (1974), 152-164, main theorem, <https://doi.org/10.1007/BF01832852>
