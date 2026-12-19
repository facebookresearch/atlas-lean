# Right composition by a logarithmic Hasse–Schmidt sequence

**Lemma (Tirado Hernández, Lemma 1.15).** Let $A$ be a commutative algebra over a commutative ring $k$, let $I$ be an ideal of $A$, and let $D=(D_0,\ldots,D_n)$ and $E=(E_0,\ldots,E_n)$ be Hasse–Schmidt derivations of $A$ over $k$ of the same finite positive length $n$. Suppose $D_i(I)\subseteq I$ for every $0\le i<n$ and $E_j(I)\subseteq I$ for every $0\le j\le n$. Then $(D\circ E)_r(I)\subseteq I$ for every $0\le r<n$, and $(D\circ E)_n=D_n+H$ for a $k$-linear map $H\colon A\to A$ with $H(I)\subseteq I$.

## Depends on

- [Series maps and the group law for higher derivations](composition.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)

## Proof

For any integer $0\le r\le n$, the term with $j=0$ in the composition formula is $D_r$, since $E_0$ is the identity. Thus

$$
(D\circ E)_r=D_r+\sum_{\substack{i+j=r\\i\ge 0,\ j>0}}D_i\circ E_j.
$$

Every summand in the sum is $k$-linear and sends $I$ into $I$: $E_j$ sends $I$ into $I$ by assumption, and $i<r\le n$ ensures that $D_i$ does too. Since $I$ is closed under finite sums, the sum also sends $I$ into $I$. For $r<n$, the separate term $D_r$ sends $I$ into $I$ as well. For $r=n$, the sum is the required $k$-linear map $H$.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1.1, Lemma 1.15 and its proof, p. 5. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
