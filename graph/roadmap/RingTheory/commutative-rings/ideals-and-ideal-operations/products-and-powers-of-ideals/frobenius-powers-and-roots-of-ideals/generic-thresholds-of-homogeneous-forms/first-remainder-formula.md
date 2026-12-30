# The generic F-pure threshold when the degree is at least the number of variables

Let $k$ be algebraically closed of prime characteristic $p$, let $d\ge n\ge 1$ be integers, and write $R=k[x_1,\ldots,x_n]$ and $\mathfrak m=(x_1,\ldots,x_n)$. For a nonzero homogeneous form $f$ of degree $d$, its **F-pure threshold at the origin** is defined by

$$
\operatorname{fpt}_{\mathfrak m}(f)=\sup\left\{\frac{N}{p^e}: e\ge1,\ N\ge0,\ f^N\notin\mathfrak m^{[p^e]}\right\},\qquad \mathfrak m^{[p^e]}=(x_1^{p^e},\ldots,x_n^{p^e}).
$$

Both $e$ and $N$ are integers; the power of $f$ is ordinary. Equivalently one takes the infimum of $N/p^e$ over the membership condition $f^N\in\mathfrak m^{[p^e]}$ (Definition 2.1).

Set $\lambda=n/d$. Use the base-$p$ expansion $\lambda=\sum_{j\ge1} a_jp^{-j}$ with $0\le a_j<p$ and digits not eventually zero. Write $\langle\lambda\rangle_e=\sum_{j=1}^e a_jp^{-j}$. In particular, when $p^e\lambda$ is an integer the numerator of this truncation is $p^e\lambda-1$, not $p^e\lambda$.

**Theorem (Smith–Vraciu, 4.2).** Let $r_e$ be the least nonnegative remainder of $np^e$ upon division by $d$. The maximum of $\operatorname{fpt}_{\mathfrak m}(f)$ over the nonzero degree-$d$ forms in $R$ is $\lambda$ if there is no $e\ge1$ with $0<r_e<n$. Otherwise let $L$ be the least such $e$; the maximum is

$$
\langle\lambda\rangle_L=\frac{\lfloor np^L/d\rfloor}{p^L}.
$$

This maximum is the generic value: there is a finite family of homogeneous polynomials in the coefficients of $f$, not all identically zero, such that a nonzero form $f$ attains the maximum if and only if at least one of them does not vanish at the coefficients of $f$. The formula selects no index with zero remainder, and it does not specify the threshold of every individual form.

## Depends on

- [Characteristic of a field](../../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) specifies $p$. Here $k$ itself is algebraically closed, meaning every nonconstant polynomial in one variable over $k$ has a root in $k$; compare [Every field has an algebraic closure](../../../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md).
- In [Multivariate polynomials and their coefficients](../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md), restrict to monomials of total degree $d$; their coefficients give coordinates on the vector space $R_d$ of forms. Its [Projective space](../../../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md) identifies nonzero forms differing by a nonzero scalar, which does not affect the membership test above.
- [Frobenius power of an ideal](../bracket-power.md) and [Generators and iteration of Frobenius powers](../generators-and-iteration.md) give the pure-power generators of $\mathfrak m^{[p^e]}$. The polynomial ring satisfies the hypotheses of those pages: $k$ is perfect, and $R$ is regular and finite over its $p$th-power subring.

## Proof depends on

- [Degree tests before and after the first small remainder](degree-tests-for-the-truncated-ratio.md)
- [Surviving monomials from degree bounds on digit prefixes](surviving-monomials-from-digit-prefixes.md)
- [A finite test for a rational lower bound on the F-pure threshold](finite-test-for-a-rational-threshold-bound.md)
- A nonzero polynomial over an infinite field is nonzero at some point of that field's affine space.

- Corollary 3.6 (p. 7) stratifies the projective parameter space by finitely many threshold values, with the forms below the maximum cut out by polynomial equations in the coefficients as in Corollary 3.5. The finiteness comes from the ascending chain condition of K. Sato, *Ascending chain condition for F-pure thresholds on a fixed strongly F-regular germ*, Compos. Math. 155 (2019), no. 6, 1194–1223, Theorem 1.2 (not read; unverified).
- If $N_e=p^e\langle\lambda\rangle_e$ and $dN_e>n(p^e-1)$, each monomial of $f^{N_e}$ has some exponent at least $p^e$ and hence belongs to the [Frobenius power of an ideal](../bracket-power.md) for $\mathfrak m$, giving the upper bound $N_e/p^e$; by Lemma 2.5 the displayed degree inequality is equivalent to $0<r_e<n$ (pp. 4, 8, 11).
- Key Lemma 4.8 gives a form of threshold strictly above $N_e/p^e$ whenever the degree inequalities $dN_j\le n(p^j-1)$ hold at all levels $1\le j\le e$, by finding a nonvanishing coefficient of a monomial outside the bracket power (pp. 8–10).
- Lemma 4.12 (p. 11) restricts a maximum below $\lambda$ to a truncation. It starts from D. J. Hernández, L. Núñez-Betancourt, E. E. Witt and W. Zhang, *F-pure thresholds of homogeneous polynomials*, Michigan Math. J. 65 (2016), 57–87, Theorem 3.5 (not read; unverified): a form defining a smooth hypersurface has threshold $n/d$ or a smaller rational number whose denominator is a power of $p$, written $(N_e-E)/p^e$; Key Lemma 4.8 then forces $E=0$.
- The proof of Theorem 4.7 (pp. 8–11) combines the upper bound from the first failed degree test, Lemma 4.12 and the Key Lemma at level $L-1$; if no test fails, the truncations approach $\lambda$ from below.

## Expansion

Formalize the maximum on the space of homogeneous forms by comparing bracket-power membership with the degree tests, retaining the nonterminating expansion at indices with zero remainder.

Compare the first failed test with Theorem 4.2 and the coefficient conditions with Corollary
3.6. Check the finite test for the candidate maximum also when $n=d$ or some remainder is zero.

## Related results

- [The digit formula for a diagonal hypersurface’s F-pure threshold at the origin](https://github.com/facebookresearch/atlas-lean/blob/c58971a8d4e60f0512148f5659f1497fbc56320e/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/frobenius-powers-and-roots-of-ideals/thresholds-of-diagonal-hypersurfaces/first-carry-formula-for-the-local-threshold.md) uses the exponents of a specified diagonal form rather than maximizing over the parameter space.
- [The first bracket power determines the threshold of a Calabi–Yau cone](https://github.com/facebookresearch/atlas-lean/blob/546d4d9dd04dae30275ce5a96e40e66334fe12a7/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/frobenius-powers-and-roots-of-ideals/thresholds-of-calabi-yau-cones/threshold-from-the-first-bracket-power.md) concerns an individual form under a primary Jacobian ideal hypothesis.

## Sources

- Karen E. Smith and Adela Vraciu, *Values of the F-pure threshold for homogeneous polynomials*, *Journal of the London Mathematical Society* (2) **108** (2023), no. 3, 1004–1035, DOI `10.1112/jlms.12774`. Locators for [arXiv:2207.11800v1](https://arxiv.org/abs/2207.11800v1): Definition 2.1 p. 3; §2.3 and Lemmas 2.4–2.5 pp. 3–4; Corollary 3.6 and Theorem 4.2 p. 7; equivalent degree test, Key Lemma 4.8, Lemma 4.12 and proof pp. 8–11.
- K. Sato, *Ascending chain condition for F-pure thresholds on a fixed strongly F-regular germ*, *Compositio Mathematica* 155 (2019), no. 6, 1194–1223, Theorem 1.2 (not read; unverified).
- D. J. Hernández, L. Núñez-Betancourt, E. E. Witt and W. Zhang, *F-pure thresholds of homogeneous polynomials*, *Michigan Mathematical Journal* 65 (2016), 57–87, Theorem 3.5 (not read; unverified).
