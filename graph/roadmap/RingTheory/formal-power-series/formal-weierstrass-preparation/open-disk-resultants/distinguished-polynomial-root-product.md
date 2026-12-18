# A universal root product for a distinguished polynomial

Fix an integer $n\ge 1$. Let $A_0,\ldots,A_{n-1}$ and $G_i$ for $i\ge 0$ be distinct commuting indeterminates. There is a single series $\Phi_n\in\mathbb Z[\{G_i:i\ge 0\}][[A_0,\ldots,A_{n-1}]]$ with the following property. Let $p$ be prime and let $K$ be either a finite extension of $\mathbb Q_p$ or a finite totally ramified extension of $W(k)[1/p]$, where $k$ is a perfect field of characteristic $p$ and $W(k)$ is its ring of $p$-typical Witt vectors. Write $\mathcal O_K$ for the valuation ring, $\mathfrak m_K$ for its maximal ideal, and $D=\{z\in\widehat{\overline K}:|z|<1\}$ for the open disk in the completed algebraic closure with the extended absolute value. Let $P(X)=X^n+\sum_{j=0}^{n-1}a_jX^j$ be distinguished at $\mathfrak m_K$ and let $g(X)=\sum_{i\ge 0}g_iX^i\in\mathcal O_K[[X]]$. List the roots of $P$ as $z_1,\ldots,z_n$, repeating each according to its multiplicity; all lie in $D$. Then

$$
\Phi_n(a_0,\ldots,a_{n-1},(g_i)_{i\ge 0})=\prod_{j=1}^n g(z_j).
$$

On the left, substitute $G_i=g_i$ into each polynomial coefficient and sum the terms in the $A_j=a_j$ by increasing total degree, in the topology given by powers of $\mathfrak m_K$. On the right, $g(z_j)$ is the value of the convergent series $\sum_{i\ge 0}g_i z_j^i$.

## Depends on

- [Polynomials distinguished at an ideal](../distinguished-polynomial.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)

## Proof depends on

- [An adic degree bound for symmetric root monomials](symmetric-root-degree-bound.md)
- [The fundamental theorem of symmetric polynomials](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/fundamental-theorem.md)
- [Adically complete modules](../../../local-rings/adic-and-derived-completion/adic-completion/adically-complete-module.md)
- [Power series identities over complete non-archimedean fields](../../../../NumberTheory/p-adic-numbers/power-series-identities-over-complete-nonarchimedean-fields.md)

## Sources

- Laurent Berger, "The Weierstrass preparation theorem and resultants of $p$-adic power series", Münster Journal of Mathematics 14 (2021), 155–163, doi:10.17879/59019521586; arXiv:1910.05319v2, Section 2 opening paragraph and Proposition 2.1 with proof, pp. 4–5.
