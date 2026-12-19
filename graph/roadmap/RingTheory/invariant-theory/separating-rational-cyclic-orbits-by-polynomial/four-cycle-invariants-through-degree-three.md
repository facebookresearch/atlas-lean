# Invariants through degree three for the four-cycle

**Lemma (Domokos, §4, proof of Proposition 2, published p. 5; arXiv:2506.22889v1, Proposition 4.4, p. 7).** Let the cyclic group $C_4$ of order four act on $\mathbb Q^4$ by rotating the coordinates. Write $x_1,\ldots,x_4$ for the coordinate functions and set $x_5=x_1$. Define the five orbit sums

$$
\begin{aligned}
f_1&=\sum_{i=1}^4 x_i, & f_2&=\sum_{i=1}^4 x_i^2, & f_3&=\sum_{i=1}^4 x_ix_{i+1},\\
f_4&=\sum_{i=1}^4 x_i^3, & f_5&=\sum_{i=1}^4 x_ix_{i+1}^2.
\end{aligned}
$$

Every rational polynomial invariant under this rotation of total degree at most three is a rational linear combination of products of $f_1,\ldots,f_5$ of total degree at most three, including the empty product $1$.

The rotation permutes the monomials in each degree, so their orbit sums span the corresponding homogeneous invariant space. The seven homogeneous generators listed in Domokos’s proof consist of the five orbit sums above and two quartics. In an expression in those generators, take the homogeneous parts of degrees zero through three. Every product involving a quartic has degree at least four, so none contributes to those parts.

## Depends on

- [Cyclic Permutation](../../../RepresentationTheory/representations-of-groups/permutation-and-regular-representations/cyclic-permutation.md)
- [Invariant polynomial of a matrix group](../finiteness-of-rings-of-invariants/is-invariant.md), with rational rather than complex coefficients.

## Proof depends on

- [Orbit sums form a basis of the invariant subspace](../../../GroupTheory/characters-of-finite-groups/permutation-characters/orbits-and-double-transitivity/orbit-sums-basis-of-the-invariants.md), applied to the monomials of each degree.

## Sources

- Mátyás Domokos, [*Separating polynomial invariants over non-closed fields of finite abelian groups*](https://doi.org/10.1016/j.acha.2026.101877), *Applied and Computational Harmonic Analysis* **84** (2026), article 101877. Published §4, proof of Proposition 2, p. 5 (arXiv:2506.22889v1, proof of Proposition 4.4, p. 7), the list of seven homogeneous generators.
