# A common unit monomial has zero exponent at the mutated position

Let $K=\mathbb Z$ or a field of characteristic zero, let $1\le n\le p\le m$ with $m>1$, and let $y_1,\ldots,y_m$ be indeterminates over $K$. Let $C=(c_{ij})$ be an integer $m\times n$ matrix whose first $n$ rows form a skew-symmetrizable matrix. Assume the undirected graph on $1,\ldots,m$ with edges $\{i,j\}$ for $1\le i\le m$, $1\le j\le n$, $i\ne j$, and $c_{ij}\ne0$ is connected. Fix $1\le k\le n$. In the fraction field of $K[y_1,\ldots,y_m]$, replace only $y_k$, by the nonzero element

$$
y_k'=y_k^{-1}\left(\prod_{\substack{1\le i\le m\\c_{ik}>0}}y_i^{c_{ik}}+\prod_{\substack{1\le i\le m\\c_{ik}<0}}y_i^{-c_{ik}}\right).
$$

Use $1$ for any empty product. If $\lambda$ and $\nu$ are units of $K$ and integers $a_1,\ldots,a_p,b_1,\ldots,b_p$ satisfy

$$
\lambda\prod_{i=1}^p y_i^{a_i}=\nu (y_k')^{b_k}\prod_{\substack{1\le i\le p\\i\ne k}}y_i^{b_i},
$$

then $a_k=0$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Skew-symmetrizable integer matrix](../seed-mutation-and-the-laurent-phenomenon/is-skew-symmetrizable.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [The two monomials in a connected exchange relation are distinct](distinct-exchange-monomials.md)
- [A positive power of an exchange binomial has multiple Laurent terms](exchange-power-laurent-terms.md)

## Sources

- C. Geiß, B. Leclerc and J. Schröer, "Factorial cluster algebras", Documenta Mathematica 18 (2013), 249–274, doi:10.4171/dm/396; arXiv:1110.1199v4, §2, proof of Theorem 2.2, adjacent-seed comparison including equation (2), p. 7.
