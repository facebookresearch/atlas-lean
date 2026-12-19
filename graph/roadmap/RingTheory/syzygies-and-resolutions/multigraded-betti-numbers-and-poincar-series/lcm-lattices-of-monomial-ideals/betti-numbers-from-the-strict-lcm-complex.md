# Multigraded Betti numbers from the strict-lcm complex

**Lemma (Gasharov–Peeva–Welker, proof of Theorem 2.1, p. 523).** Let $k$ be a field, let $S=k[x_1,\ldots,x_n]$ have the fine grading by exponent vectors, and let $I$ be a proper monomial ideal in $S$. Let $m\ne 1$ be the least common multiple of a subset of the minimal monomial generators of $I$. Write $X_{\prec m}$ for the simplicial complex of subsets of the minimal generators dividing $m$ whose least common multiple properly divides $m$, with the empty least common multiple taken to be $1$. For every $i\ge 1$,

$$\dim_k \operatorname{Tor}_i^S(S/I,k)_m=\dim_k\widetilde H_{i-2}(X_{\prec m};k).$$

On the left, $k$ is the residue field $S/(x_1,\ldots,x_n)$ and the subscript denotes the graded piece indexed by the exponent vector of $m$. On the right, reduced simplicial homology is computed with the augmentation in degree $-1$.

## Depends on

- [Strict-lcm complex](strict-lcm-complex.md)
- [Multigraded Betti number](../multigraded-betti-numbers-after-residue-field-ba/multigraded-betti-number.md)
- [Augmentation of the polynomial ring](../multigraded-betti-numbers-after-residue-field-ba/zero-eval.md)

## Sources

- Vesselin Gasharov, Irena Peeva and Volkmar Welker, [*The lcm-lattice in monomial resolutions*](https://doi.org/10.4310/MRL.1999.v6.n5.a5), *Mathematical Research Letters* **6** (1999), 521–532, §2, p. 522 (fine grading and multigraded Betti numbers) and proof of Theorem 2.1, p. 523 (the Betti number equality with $\widetilde H_{i-2}(X_{\prec m};k)$ before the crosscut comparison).
