# First nonlinear Taylor term of a holomorphic iterate

**Lemma (Lebl, proof of Theorem 1.5.1, §1.5, p. 38).** Let $U\subseteq\mathbb C^n$ be a domain containing $0$, and let $f:U\to U$ be holomorphic with $f(0)=0$ and complex differential $Df(0)=I$. Suppose the first nonzero homogeneous term of the Taylor series of $f$ at $0$ beyond the linear term is $P_k$, of degree $k\ge 2$. For every integer $j\ge 1$, the Taylor series at $0$ of the $j$-fold composition $f^{\circ j}$ has linear term $z$, no terms of degrees $2$ through $k-1$, and degree-$k$ term $jP_k$.

## Depends on

- [Taylor Homogeneous Part](../../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-homogeneous-part.md)

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): gives the Taylor expansions of the holomorphic iterates at $0$.

## Proof

Write $f(z)=z+P_k(z)+R(z)$ near $0$, where every Taylor monomial of $R$ has total degree at least $k+1$. The case $j=1$ follows from this expansion. For the induction step, put $g=f^{\circ j}$ and write $g(z)=z+jP_k(z)+R_j(z)$, where $R_j$ also has no terms of degree below $k+1$.

In each degree-$k$ monomial of $P_k$, substitute the coordinates of $g(z)$ for those of $z$. Taking the linear term from all $k$ factors gives the original monomial. Using a nonlinear term in even one factor gives total degree at least $2k-1\ge k+1$. Thus $P_k(g(z))$ agrees with $P_k(z)$ through degree $k$. Also, $R(g(z))$ has no term of degree below $k+1$, since $g(0)=0$ and each substituted factor has degree at least one. Therefore $f^{\circ(j+1)}(z)=g(z)+P_k(g(z))+R(g(z))$ agrees with $z+(j+1)P_k(z)$ through degree $k$, as required.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.5, Theorem 1.5.1 and proof, pp. 37–38: decomposition into homogeneous parts on p. 37 and the computation of the degree-$k$ term of the iterates on p. 38.
