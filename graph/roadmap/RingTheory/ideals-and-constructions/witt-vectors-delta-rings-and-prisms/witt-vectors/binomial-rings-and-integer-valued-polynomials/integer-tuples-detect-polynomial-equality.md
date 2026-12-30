# Integer tuples detect equality of integer-valued polynomials

Let $k$ be a nonnegative integer, and let $f,g\in\mathbb Q[X_1,\ldots,X_k]$ be polynomials taking integer values at every tuple in $\mathbb Z^k$. If $f(\mathbf z)=g(\mathbf z)$ for every $\mathbf z\in\mathbb Z^k$, then $f=g$ in $\mathbb Q[X_1,\ldots,X_k]$. For $k=0$, the ring is $\mathbb Q$ and evaluation at the empty tuple is the value of the constant itself.

## Depends on

- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)

## Proof depends on

- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)

## Proof

For $k\geq 1$, put $h=f-g$. The one-variable binomial polynomials $\binom{U}{n}$ for nonnegative integers $n$ span $\mathbb Q[U]$ over $\mathbb Q$: multiplying a rational polynomial by a common denominator produces a polynomial with integer coefficients, which is integer-valued and therefore expands in the integral binomial basis. Expanding the powers of each variable separately gives a finite expression

$$
h=\sum_{\alpha}c_{\alpha}\prod_{i=1}^k\binom{X_i}{\alpha_i},
$$

where $\alpha=(\alpha_1,\ldots,\alpha_k)$ ranges over tuples of nonnegative integers and only finitely many rational coefficients $c_{\alpha}$ are nonzero. If some coefficient is nonzero, choose such an index $\beta$ with minimal sum of coordinates. At the integer tuple $\beta$, any term with $\alpha_i>\beta_i$ for some $i$ vanishes. Every other index distinct from $\beta$ has strictly smaller coordinate sum and hence coefficient zero. The factor product for $\beta$ is $1$, so $h(\beta)=c_{\beta}\neq 0$, contradicting agreement on all integer tuples. Thus $h=0$.

## Remarks

The citation is to the arXiv preprint version.

## Sources

- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4 (2017), §3, binomial-polynomial expansion following Definition 3 (p. 9) and the zero-polynomial step in the proof of Theorem 5 (p. 10).
