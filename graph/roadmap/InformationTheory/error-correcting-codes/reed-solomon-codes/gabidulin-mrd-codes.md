# Gabidulin maximum rank distance codes

Linear rank-metric codes over an extension field satisfy a Singleton-like bound, and Gabidulin codes built from linearized polynomials meet it for all parameters, giving maximum rank distance codes.

**Theorem (Delsarte, 1978; Gabidulin, 1985).** Let $q$ be a prime power and $n \le m$. Identify $\mathbb{F}_{q^m}^n$ with $m \times n$ matrices over $\mathbb{F}_q$ via a basis of $\mathbb{F}_{q^m}/\mathbb{F}_q$, and let the rank distance be $d_R(x, y) = \operatorname{rank}_{\mathbb{F}_q}(x - y)$. Every code $C \subseteq \mathbb{F}_{q^m}^n$ with minimum rank distance $d$ satisfies $|C| \le q^{m(n - d + 1)}$. For $1 \le k \le n$ and $g_1, \ldots, g_n \in \mathbb{F}_{q^m}$ linearly independent over $\mathbb{F}_q$, the Gabidulin code

$$
\mathcal{G}_k = \Bigl\{\bigl(f(g_1), \ldots, f(g_n)\bigr) : f(z) = \sum_{j=0}^{k-1} f_j z^{q^j},\ f_j \in \mathbb{F}_{q^m}\Bigr\}
$$

is an $\mathbb{F}_{q^m}$-linear code of dimension $k$ with minimum rank distance exactly $n - k + 1$, so it attains the bound (a maximum rank distance code).

## Expansion

The bound: deleting $d - 1$ columns of the matrix representation is injective on $C$, leaving $m(n - d + 1)$ free entries. For the construction, a nonzero linearized polynomial of $q$-degree below $k$ has an $\mathbb{F}_q$-linear root space of dimension at most $k - 1$; the rank of the codeword of $f$ equals the dimension of the image of the span of the $g_i$ under $f$, which is at least $n - (k - 1)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Rank metric on $\mathbb{F}_{q^m}^n$ and its matrix representation.
- Linearized ($q$-) polynomials and the dimension of their root spaces.

## Depends on

- [Singleton bound](../bounds-on-code-size/singleton-bound.md)
- [Reed-Solomon code](code.md)

## Proof depends on

- [Singleton bound](../bounds-on-code-size/singleton-bound.md)
- [Reed-Solomon code](code.md)
- [Reed-Solomon codes meet the Singleton bound](min-dist-code-eq-singleton.md)
- [Linear code](../linear-codes/linear-code.md)

## Sources

- P. Delsarte, "Bilinear forms over a finite field, with applications to coding theory", *Journal of Combinatorial Theory, Series A* 25(3) (1978), 226–241, [doi:10.1016/0097-3165(78)90015-8](https://doi.org/10.1016/0097-3165%2878%2990015-8) (Singleton-like bound for rank-metric codes and the construction of maximum rank distance codes).
- E. M. Gabidulin, "Theory of codes with maximum rank distance", *Problems of Information Transmission* 21(1) (1985), 1–12 (main theorems).
