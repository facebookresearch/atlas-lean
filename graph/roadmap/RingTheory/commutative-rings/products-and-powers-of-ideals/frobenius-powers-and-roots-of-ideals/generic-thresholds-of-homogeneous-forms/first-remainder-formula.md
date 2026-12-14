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

This maximum is the generic value: it holds on a Zariski-dense open subset of the projective space of forms. The formula selects no index with zero remainder, and it does not specify the threshold of every individual form.

## Depends on

- [Characteristic of a field](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) specifies $p$. Here $k$ itself is algebraically closed, meaning every nonconstant polynomial in one variable over $k$ has a root in $k$; compare [Every field has an algebraic closure](../../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md).
- In [Multivariate polynomials and their coefficients](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md), restrict to monomials of total degree $d$; their coefficients give coordinates on the vector space $R_d$ of forms. Its [Projective space](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/b-zout-s-theorem/proj-space.md) identifies nonzero forms differing by a nonzero scalar, which does not affect the membership test above.
- [Frobenius power of an ideal](../bracket-power.md) and [Generators and iteration of Frobenius powers](../generators-and-iteration.md) give the pure-power generators of $\mathfrak m^{[p^e]}$. The polynomial ring satisfies the hypotheses of those pages: $k$ is perfect, and $R$ is regular and finite over its $p$th-power subring.

## Proof depends on

- Corollary 3.6 stratifies the projective parameter space by finitely many threshold values, with the maximum attained on a dense open subset (p. 7).
- If $N_e=p^e\langle\lambda\rangle_e$ and $dN_e>n(p^e-1)$, each monomial of $f^{N_e}$ has some exponent at least $p^e$ and hence belongs to the [Frobenius power of an ideal](../bracket-power.md) for $\mathfrak m$, giving the upper bound $N_e/p^e$; by Lemma 2.5 the displayed degree inequality is equivalent to $0<r_e<n$ (pp. 4, 8, 11).
- Key Lemma 4.8 gives a form of threshold strictly above $N_e/p^e$ whenever the degree inequalities $dN_j\le n(p^j-1)$ hold at all levels $1\le j\le e$, by finding a nonvanishing coefficient of a monomial outside the bracket power (pp. 8–10).
- Lemma 4.12 restricts a maximum below $\lambda$ to a truncation: the first failed degree test supplies the upper bound and the previous levels rule out a smaller truncation, whereas if no test fails the truncations approach $\lambda$ from below (p. 11).

## Expansion

Formalize the maximum on the space of homogeneous forms by comparing bracket-power membership with the degree tests, retaining the nonterminating expansion at indices with zero remainder.

## Related results

- [The digit formula for a diagonal hypersurface’s F-pure threshold at the origin](https://github.com/facebookresearch/atlas-lean/blob/c58971a8d4e60f0512148f5659f1497fbc56320e/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/frobenius-powers-and-roots-of-ideals/thresholds-of-diagonal-hypersurfaces/first-carry-formula-for-the-local-threshold.md) uses the exponents of a specified diagonal form rather than maximizing over the parameter space.
- [The first bracket power determines the threshold of a Calabi–Yau cone](https://github.com/facebookresearch/atlas-lean/blob/546d4d9dd04dae30275ce5a96e40e66334fe12a7/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/frobenius-powers-and-roots-of-ideals/thresholds-of-calabi-yau-cones/threshold-from-the-first-bracket-power.md) concerns an individual form under a primary Jacobian ideal hypothesis.

## Sources

- Karen E. Smith and Adela Vraciu, *Values of the F-pure threshold for homogeneous polynomials*, *Journal of the London Mathematical Society* (2) **108** (2023), no. 3, 1004–1035, DOI `10.1112/jlms.12774`. Locators for [arXiv:2207.11800v1](https://arxiv.org/abs/2207.11800v1): Definition 2.1 p. 3; §2.3 and Lemmas 2.4–2.5 pp. 3–4; Corollary 3.6 and Theorem 4.2 p. 7; equivalent degree test, Key Lemma 4.8, Lemma 4.12 and proof pp. 8–11.
