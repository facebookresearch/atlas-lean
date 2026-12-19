# Ideal pairs for Heegner points

Let $N\ge 1$ be an integer and $K\subset\mathbb C$ an imaginary quadratic field of odd discriminant $D$
prime to $N$. Write $\mathcal O_K$ for its ring of integers and $\mathrm{Cl}_K$ for its ideal class group.
A Heegner point of discriminant $D$ on $X_0(N)$ is a cyclic $N$-isogeny between complex elliptic curves
both having endomorphism ring $\mathcal O_K$, up to isomorphism.

These points are in bijection with pairs $([\mathfrak a],\mathfrak n)$, where $[\mathfrak a]\in\mathrm{Cl}_K$
is the class of a nonzero fractional ideal and $\mathfrak n$ is an integral ideal with
$\mathcal O_K/\mathfrak n\cong\mathbb Z/N\mathbb Z$. The point of a pair is induced by the identity on $\mathbb C$:

$$
\mathbb C/\mathfrak a \longrightarrow \mathbb C/(\mathfrak a\mathfrak n^{-1}).
$$

Such pairs exist exactly when every prime dividing $N$ splits in $K$. In that case, writing
$N=\prod_{i=1}^s p_i^{r_i}$ with distinct primes $p_i$ and positive integer exponents $r_i$, there are $2^s$ choices
of $\mathfrak n$: the products $\prod_{i=1}^s\mathfrak p_i^{r_i}$ with one of the two primes $\mathfrak p_i$
above each $p_i$.

## Depends on

- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](complex-points-of-x0-n-as-cyclic-isogenies.md), for the moduli description of $X_0(N)$
- [Complex Lattice](../heegner-point-construction/complex-lattice.md), for the image of a fractional ideal under the chosen embedding

## Proof depends on

- [Complex uniformization of elliptic curves](../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/complex-uniformization.md)
- [Is ZLattice complex Lattice](../heegner-point-construction/is-zlattice-complex-lattice.md)
- [Quotient Equiv Complex Lattice Quotient](../heegner-point-construction/quotient-equiv-complex-lattice-quotient.md), for the quotient of the two lattices
- [Decomposition of rational primes in a quadratic field](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for the splitting criterion at primes dividing $N$
- [An ideal of index `N` under the Heegner hypothesis](../heegner-point-construction/exists-ideal-is-add-cyclic-quotient-of-h.md), for existence in the split case

## Expansion

Identify the two lattices up to simultaneous homothety, recover the ideal from their ratio, and classify the prime powers allowed by the cyclic quotient condition.

## Sources

- B. H. Gross and D. B. Zagier, [*Heegner points and derivatives of $L$-series*](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF01388809/fulltext.pdf), Invent. Math. 84 (1986), 225–320, Chapter I, §§1 and 3, pp. 226–227, and Chapter II, §1, p. 235, the ideal-pair correspondence and enumeration of primitive ideals.
