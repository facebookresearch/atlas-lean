# Convergence of specialization in the resultant coefficient ring

Let $p$ be prime and let $K$ be either a finite extension of $\mathbb Q_p$ or a finite totally ramified extension of $W(k)[1/p]$, where $k$ is a perfect field of characteristic $p$ and $W(k)$ denotes its ring of $p$-typical Witt vectors. Write $\mathcal O_K$ for the valuation ring and $\mathfrak m_K$ for its maximal ideal. Fix an integer $n\ge 1$. For two disjoint families of distinct commuting indeterminates $F_i,G_i$ indexed by $i\ge 0$, use the resultant coefficient ring

$$
S_n=\mathbb Z[F_n,F_n^{-1},\{F_i:i>n\},\{G_i:i\ge 0\}][[F_0,\ldots,F_{n-1}]],
$$

where $F_n^{-1}$ is the inverse of $F_n$ in the localized coefficient ring. Take sequences $(f_i)_{i\ge 0}$ and $(g_i)_{i\ge 0}$ in $\mathcal O_K$, with $f_i\in\mathfrak m_K$ for $0\le i<n$ and $f_n$ a unit. For $H\in S_n$, write $H=\sum_\alpha b_\alpha\prod_{i=0}^{n-1}F_i^{\alpha_i}$, with $\alpha=(\alpha_0,\ldots,\alpha_{n-1})\in\mathbb Z_{\ge 0}^n$ and $b_\alpha\in\mathbb Z[F_n,F_n^{-1},\{F_i:i>n\},\{G_i:i\ge 0\}]$. Let $\bar b_\alpha$ be the value of this coefficient, which is Laurent polynomial in $F_n$, at $F_i=f_i$ for $i\ge n$, $F_n^{-1}=f_n^{-1}$, and $G_i=g_i$ for $i\ge 0$. Then the finite sums

$$
\sum_{\alpha_0+\cdots+\alpha_{n-1}<r}\bar b_\alpha\prod_{i=0}^{n-1} f_i^{\alpha_i}
$$

converge in $\mathcal O_K$ as the positive integer $r$ tends to infinity, for the topology with neighborhoods of zero given by the powers of $\mathfrak m_K$. Their limit is the coefficient specialization of $H$.

## Depends on

- [The localized formal coefficient ring for open-disk resultants](resultant-coefficient-ring.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)

## Proof depends on

- [Adically complete modules](../../../local-rings/adic-and-derived-completion/adic-completion/adically-complete-module.md)

## Sources

- Laurent Berger, "The Weierstrass preparation theorem and resultants of $p$-adic power series", Münster Journal of Mathematics 14 (2021), 155–163, doi:10.17879/59019521586; arXiv:1910.05319v2, introduction, convergence observation immediately after Theorem A, p. 2.
