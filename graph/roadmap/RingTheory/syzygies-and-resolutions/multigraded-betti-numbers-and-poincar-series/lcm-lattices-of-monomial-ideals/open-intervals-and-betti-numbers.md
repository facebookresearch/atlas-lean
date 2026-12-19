# Multigraded Betti numbers from open intervals

Let $k$ be a field and $I$ a proper monomial ideal in $S=k[x_1,\ldots,x_n]$. Order the distinct least common multiples of subsets of the minimal monomial generators by divisibility. This is the **lcm-lattice** $L_I$: its bottom is the empty lcm $1$, its atoms are the minimal generators, and its join operation is lcm.

Use the fine grading of $S$, so the degree of a monomial is its exponent vector. Write $\beta_{i,m}(S/I)$ for the $k$-dimension of the degree-$m$ part of $\operatorname{Tor}_i^S(S/I,k)$, with $k=S/(x_1,\ldots,x_n)$. For $m\in L_I$ different from $1$, form the open interval $(1,m)=\{u\in L_I:1<u<m\}$. Its order complex $\Delta(1,m)$ has the chains of that interval as faces; neither endpoint is a vertex.

For every $i\ge1$ and every such $m$,

$$\beta_{i,m}(S/I)=\dim_k\widetilde H_{i-2}\bigl(\Delta(1,m);k\bigr).$$

Here $\widetilde H$ is reduced simplicial homology with the augmentation in degree $-1$. In particular, for an atom the open interval has no vertices and $\widetilde H_{-1}=k$. The bottom is **not** an instance of this empty-interval rule: $\beta_{i,1}(S/I)=0$ for $i\ge1$. A monomial $m$ outside $L_I$ also has $\beta_{i,m}(S/I)=0$ for $i\ge1$.

## Depends on

- [Multigraded Betti number](../multigraded-betti-numbers-after-residue-field-ba/multigraded-betti-number.md) and [Augmentation of the polynomial ring](../multigraded-betti-numbers-after-residue-field-ba/zero-eval.md), for Betti numbers of the quotient in its fine grading.
- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md), applied to the finite complex of chains; the homology coefficients here are in $k$.
- Gasharov–Peeva–Welker, p. 522, for the labeled lcm-lattice and the open lower interval.

## Proof depends on

- The Taylor resolution has a basis indexed by subsets of the minimal generators, each labeled by its lcm (pp. 522, 526).
- The proof on p. 523 uses the Bruns–Herzog formula and a simplicial comparison to compute the Betti number from subsets of the generators dividing $m$ whose lcm is strictly below $m$.
- Björner’s crosscut theorem, as invoked on pp. 523–524, identifies the homotopy type of that subcomplex with the order complex of the open interval.
- [Strict-lcm complex](strict-lcm-complex.md)
- [Multigraded Betti numbers from the strict-lcm complex](betti-numbers-from-the-strict-lcm-complex.md)
- [Homotopy comparison for the strict-lcm complex](strict-lcm-complex-open-interval-homotopy.md)

## Expansion


For a nonbottom multidegree, compute the Betti number using the strict-lcm complex, then compare that complex with the order complex of the open interval. The remaining steps are to give the augmented-chain derivation of the strict-lcm Betti formula and to justify vanishing in the bottom and nonlattice multidegrees using the Taylor resolution.

## Sources

- Vesselin Gasharov, Irena Peeva and Volkmar Welker, [*The lcm-lattice in monomial resolutions*](https://doi.org/10.4310/MRL.1999.v6.n5.a5), *Mathematical Research Letters* **6** (1999), 521–532, p. 522 (grading, lattice and vanishing outside it), Theorem 2.1 and the sum over nonbottom elements on p. 523, and proof on pp. 523–524.
