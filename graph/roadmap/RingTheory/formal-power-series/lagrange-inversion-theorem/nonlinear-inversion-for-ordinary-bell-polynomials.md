# Two inverse transforms for ordinary Bell polynomials

For a complex sequence $z=(z_j)_{j\ge1}$ form the ordinary power series $Z(t)=\sum_{j\ge1}z_jt^j$. Write $B_{m,k}(z)=[t^m]Z(t)^k$: this is the **ordinary** partial Bell polynomial, with no factorials in the generating series. It depends only on $z_1,\ldots,z_{m-k+1}$ for $1\le k\le m$.

Fix $a,b\in\mathbb C$. For complex sequences $x$ and $y$ indexed by the positive integers, the following two systems are equivalent. The first computes $y$ from $x$:

$$
y_m=\sum_{k=1}^{m}\frac{(-1)^k}{k!}
\left(\prod_{j=1}^{k-1}(am+b+j)\right)B_{m,k}(x),\qquad m\ge1.
$$

The second recovers $x$ from $y$:

$$
x_m=\sum_{k=1}^{m}\frac{(-1)^k}{k!}
\left(\prod_{j=1}^{k-1}(am+1+jb)\right)B_{m,k}(y),\qquad m\ge1.
$$

At $k=1$ the empty product is $1$. Both weights are polynomials in $a,b$: no division by $b$, $am+b$, or $am+1$ is required, even when one of them vanishes.

## Depends on

- [Partial Bell polynomial](../../../Combinatorics/stirling-bell-eulerian/bell-fubini-numbers/partial-bell-polynomial.md) uses the **exponential** normalization. If its polynomial is denoted by $B^{\mathrm{exp}}_{m,k}$, the one used here is $(k!/m!)B^{\mathrm{exp}}_{m,k}(1!z_1,2!z_2,\ldots)$ (Wang, Definition 2 and Lemma 3, p. 2).

## Proof depends on

- [Lagrange–Bürmann formula, coefficient form](fps-lagrange-burmann-coeff-2.md), for extracting coefficients first from a compositional inverse and then from its inverse. Wang uses the expansion in Lemma 8 on p. 5 in these two directions.
- For positive integer $a,b$, Wang reverts $t(1+\sum_{j\ge1}x_jt^{aj})$, which has zero constant term and linear coefficient $1$. Lemma 1 (p. 2) supplies a two-sided compositional inverse; equations (13)–(18) (pp. 5–6) relate its coefficients to $y$.
- [Multiplicativity of formal binomial powers](../binomial-series-subst-mul.md), for its definition of $(1+U)^c$ by substituting a series with zero constant term into the binomial series. Its coefficients give the generalized binomial factors in Wang's two extractions (p. 6).
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), applied once in each parameter: after cancellation, a coefficient identity that holds at all positive integer pairs holds throughout $\mathbb C^2$.

## Related results

- [Substituting the constructed reverse into a series](https://github.com/facebookresearch/atlas-lean/blob/8fb5f9be9613bcb8c61f067a47beef2a0080578d/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/reverting-a-formal-power-series/a-right-inverse.md) constructs the inverse used in the first coefficient extraction.
- [An admissible right inverse is also a left inverse](https://github.com/facebookresearch/atlas-lean/blob/8fb5f9be9613bcb8c61f067a47beef2a0080578d/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/reverting-a-formal-power-series/the-other-composition.md) gives substitution in the opposite order. Neither reversion identity alone gives the Bell coefficients.

## Expansion

Formalize the ordinary coefficient extraction of Lemma 3 and the two applications of Lemma 8 in the proof of Theorem 5. Cancel the generalized binomial factors in (6) and (7) before specializing the parameters, as justified on pp. 5–7 and illustrated by Remark 9.

## Sources

- Jin Wang, [*Nonlinear Inverse Relations for Bell Polynomials via the Lagrange Inversion Formula*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Wang/wang53.pdf), *Journal of Integer Sequences* **22** (2019), Article 19.3.8. Theorem 5, equations (6)–(7), p. 4; proof, pp. 5–7, and Remark 9, p. 7. The ordinary Bell polynomial is defined in Definition 2 and identified with a coefficient in Lemma 3, p. 2.
