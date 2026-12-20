# Relabeling a minimal resolution along an lcm-lattice map

Let $S=k[x_1,\ldots,x_n]$ and $S'=k[y_1,\ldots,y_{n'}]$ be polynomial rings over the same field $k$. Take proper monomial ideals $I\subset S$ and $I'\subset S'$, each with the fine grading. In their lcm-lattices $L_I$ and $L_{I'}$, labels are lcms of subsets of minimal monomial generators, ordered by divisibility. Suppose $\varphi:L_I\to L_{I'}$ preserves finite joins, including the empty join $\varphi(1)=1$, and restricts to a bijection between the atoms.

Choose homogeneous bases in a minimal multigraded free resolution $F_\bullet$ of $S/I$; minimality means that every differential between free modules has entries in $(x_1,\ldots,x_n)$. Relabel the complex over $S'$ as follows:

- For each basis vector of monomial degree $m$, take a basis vector of degree $\varphi(m)$ in the same homological degree; retain separate basis vectors even if their new degrees agree.
- For a differential entry from a basis vector of degree $m$ to one of degree $\ell$, keep zero entries zero and replace a nonzero entry $c\,(m/\ell)$ by $c\,\bigl(\varphi(m)/\varphi(\ell)\bigr)$, using the same scalar $c\in k$. Here $\ell\mid m$ and the quotients are monomials in their respective rings.

The resulting complex $\varphi(F_\bullet)$ is well defined and is a multigraded free resolution of $S'/I'$. If $\varphi$ is a lattice isomorphism, this resolution is minimal. The first conclusion does not require an isomorphism.

## Depends on

- [Multigraded Betti numbers from open intervals](open-intervals-and-betti-numbers.md), for the lattice of subset lcms and the multidegrees that can occur in the minimal resolution.
- [Multigraded free resolution](../multigraded-free-modules-and-graded-free-resolut/multigraded-free-resolution.md) and [Degree-zero homomorphisms of multigraded modules](../multigraded-free-modules-and-graded-free-resolut/is-degree-zero.md), for homogeneous bases and the source and target degrees of a differential entry.
- Gasharov–Peeva–Welker, Construction 3.2 (pp. 525–526), for relabeling homogeneous maps while preserving the coefficients in the common field.

## Proof depends on

- Join preservation carries the subset labels and differential of the Taylor resolution for $I$ to those for $I'$ under the atom bijection (p. 526).
- The splitting into a minimal resolution and contractible two-term summands, credited to Eisenbud in the proof on p. 526, is preserved by relabeling the summands.
- For the minimality assertion, a lattice isomorphism keeps strictly different comparable labels distinct, so nonzero differential entries of positive degree remain of positive degree (p. 526).

## Expansion

Formalize Construction 3.2 on homogeneous maps and prove Theorem 3.3, treating exactness and the additional minimality assertion separately.

## Sources

- Vesselin Gasharov, Irena Peeva and Volkmar Welker, [*The lcm-lattice in monomial resolutions*](https://doi.org/10.4310/MRL.1999.v6.n5.a5), *Mathematical Research Letters* **6** (1999), 521–532, p. 522 (lattice labels), Construction 3.2 on pp. 525–526 and Theorem 3.3 with its proof on p. 526.
