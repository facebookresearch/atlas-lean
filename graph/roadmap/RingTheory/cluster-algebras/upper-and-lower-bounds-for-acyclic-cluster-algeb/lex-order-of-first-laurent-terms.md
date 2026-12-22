# Least Laurent exponents preserve the order of standard monomial labels

Let $\Sigma=(\mathbf x,\mathbf p,B)$ be a BFZ seed over its coefficient group ring $D=\mathbb Z[\mathbb P]$, with $n\ge 1$ exchange pairs $(x_j,x'_j)$ indexed by $1\le j\le n$. Suppose $b_{ij}\ge 0$ for $1\le j<i\le n$. For $m\in\mathbb Z^n$, write the standard monomial with label $m$ as $S(m)=\prod_{j=1}^n x_j^{\max(m_j,0)}(x'_j)^{\max(-m_j,0)}$. Let $\lambda(m)\in\mathbb Z^n$ be the least exponent vector with nonzero coefficient in the Laurent expansion of $S(m)$ over $D$ in $x_1,\ldots,x_n$. Use lexicographic order on both labels and exponents, comparing the integer entries at the first coordinate where the vectors differ. Then $m<_{\mathrm{lex}}\widetilde m$ implies $\lambda(m)<_{\mathrm{lex}}\lambda(\widetilde m)$.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [Standard monomials in exchange pairs](standard-monomials.md)

## Proof depends on

None.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, "Cluster algebras III: Upper bounds and double Bruhat cells", Duke Mathematical Journal 126 (2005), 1–52; arXiv:math/0305434v3, §5, (5.1)–(5.4), pp. 28–29.
