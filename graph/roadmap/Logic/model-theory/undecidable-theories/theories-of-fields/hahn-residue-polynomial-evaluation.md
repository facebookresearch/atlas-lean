# Total residue evaluates the polynomial encoded by a Hahn series

Let $k$ be a field, let $\Gamma$ be an abelian group with a translation-invariant total order, and fix $\gamma>0$ in $\Gamma$. In the Hahn field $K=k((t^\Gamma))$, addition is coefficientwise and the coefficient at $q$ of a product with factors having coefficients $(c_r)$ and $(d_s)$ is $\sum_{r+s=q}c_rd_s$. The monomial $t^q$ has coefficient $1$ at $q$ and $0$ elsewhere. Set $u=t^\gamma$, embed $k$ in $K$ by $y\mapsto yt^0$, and let $\operatorname{res}:K\to k$ extract the coefficient at exponent $0$. For $a\in K$, form $p_a$ using the chosen $\gamma$. Then for every $y\in k$,

$$
\operatorname{res}\!\left(\frac{a}{1-uy}\right)=p_a(y).
$$

The quotient is taken in $K$, and the denominator is nonzero because its coefficient at exponent $0$ is $1$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomial from the nonpositive integer-indexed Hahn coefficients](hahn-negative-coefficient-polynomial.md)

## Proof depends on

None.

## Sources

- K. Kartas, "Valued fields with a total residue map", Journal of Mathematical Logic 24(3) (2024), article 2450005, doi:10.1142/S0219061324500053; arXiv:2203.02374v2, Lemma 2.1.3, p. 10.
