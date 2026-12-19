# Relabeling a degree-zero map along an lcm-lattice map

**Definition (Gasharov–Peeva–Welker, Construction 3.2, pp. 525–526).** Let $I\subset S$ and $I'\subset S'$ be proper monomial ideals in finely graded polynomial rings over a common field $k$. Let $L_I$ and $L_{I'}$ be the lattices of least common multiples of subsets of the minimal generators, ordered by divisibility. Suppose $\varphi:L_I\to L_{I'}$ preserves finite joins, including the empty join, and is a bijection on the atoms.

For a multigraded free $S$-module $M$ with a chosen homogeneous basis of monomial degrees in $L_I$, let $\varphi(M)$ be the multigraded free $S'$-module with one basis vector of degree $\varphi(m)$ for each original basis vector of degree $m$. The indices of the basis vectors are unchanged, even when two image degrees coincide.

Let $A:F\to G$ be a degree-zero map between such based free modules, with source degrees $m_j$ and target degrees $\ell_i$. The relabeled map $\varphi(A):\varphi(F)\to\varphi(G)$ keeps each zero entry zero. If the entry in row $i$ and column $j$ is $c_{ij}(m_j/\ell_i)$ with $c_{ij}\in k$ nonzero and $\ell_i\mid m_j$, replace it by

$$
c_{ij}\frac{\varphi(m_j)}{\varphi(\ell_i)}.
$$

The new quotient is a monomial because join preservation implies order preservation. For a bounded multigraded free complex $C_\bullet$ with such bases and degree-zero differentials $d_i:C_i\to C_{i-1}$, the notation $\varphi(C_\bullet)$ uses the terms $\varphi(C_i)$ and maps $\varphi(d_i)$ in the same homological degrees.

## Depends on

- [Multigraded Betti numbers from open intervals](open-intervals-and-betti-numbers.md), for the lcm-lattice of a monomial ideal.
- [Degree-zero homomorphisms of multigraded modules](../multigraded-free-modules-and-graded-free-resolut/is-degree-zero.md), for the degree condition on matrix entries in homogeneous bases.

## Sources

- Vesselin Gasharov, Irena Peeva and Volkmar Welker, [*The lcm-lattice in monomial resolutions*](https://doi.org/10.4310/MRL.1999.v6.n5.a5), *Mathematical Research Letters* **6** (1999), 521–532, p. 522 and Construction 3.2, pp. 525–526.
