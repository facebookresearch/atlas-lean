# Vanishing of continuous bounded cohomology for products of locally compact groups

For a product $G = G_1 \times \cdots \times G_\ell$ of lcsc groups and a semi-separable coefficient $G$-module $V$ with $V^{G_i} = 0$ for every factor $G_i$, the continuous bounded cohomology vanishes below degree $2\ell$: $H^n_{\mathrm{cb}}(G; V) = 0$ for all $n < 2\ell$.

**Theorem (Monod, 2010; degree 2: Burger–Monod, 2002).** Let $G = G_1 \times \cdots \times G_\ell$ be a direct product of $\ell \ge 1$ locally compact second countable groups, and let $V$ be a semi-separable coefficient $G$-module. If $V$ contains no nonzero vectors invariant under any factor $G_i$ (that is, $V^{G_i} = 0$ for all $1 \le i \le \ell$), then

$$
H^n_{\mathrm{cb}}(G; V) = 0 \qquad \text{for all } 0 \le n < 2\ell.
$$

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)

## Proof depends on

- [Burger-Monod computation of continuous bounded cohomology via amenable spaces](burger-monod-amenable-space-resolution-theorem.md)
- [The Poisson-Furstenberg boundary is a G-boundary](poisson-boundary-is-a-strong-boundary.md)
- [Ergodicity with coefficients](ergodicity-with-coefficients.md)
- [Augmented bounded cochain complex of a finite join](augmented-bounded-join-complex.md)
- [Exactness below the top degree of the bounded join complex](bounded-join-complex-exactness.md)

## Expansion

1. The join construction and exactness below the top degree are stated separately. Establish that the differentials are adjoints (Monod, Remark 5.1), prove closed range for the top differential (Lemma 5.3), and use the quotient of the top cochain space by that image to complete the dual exact sequence (Remark 3.3). Establish the dimension-shifting criterion (Proposition 3.2), whose proof uses successive long exact sequences; a spectral sequence gives an alternative to that induction.
2. For each $1\le i\le\ell$, justify the choice of amenable $G_i$-spaces $B_i,B_{i+\ell}$ with a diagonal action ergodic with coefficients (Theorem 5.7). These can be taken to be the Poisson boundaries of a spread-out, non-degenerate random walk on $G_i$ and its backward walk, as explained after Theorem 5.7. For each nonempty $I\subseteq\{1,\ldots,2\ell\}$, show that the product $G_I$ of factors $G_i$ for which $i\in I$ or $i+\ell\in I$ acts amenably and ergodically with coefficients on $B_I=\prod_{j\in I}B_j$, checking ergodicity one factor at a time as in §5.C. Prove the identification of invariant bounded weak-$*$ measurable maps with fixed vectors for semi-separable coefficients (Lemma 5.5), and the resulting cohomology reduction for an amenable action ergodic with coefficients (Proposition 5.6). Apply the reduction to the face module: its cohomology is computed using $V^{G_I}$ as coefficients for the product of the remaining factors, and $V^{G_I}=0$ because $I$ represents at least one factor with $V^{G_i}=0$ (equation (5.iii)).
3. Pass from the face modules to their finite direct sums in each degree and apply Proposition 3.2 to the completed join sequence with $r=2\ell$ to obtain vanishing for $0\le n<2\ell$ (proof of Theorem 1.9, §5.C). The induction in Proposition 3.2 is on cohomological degree. Proposition 4.2 instead inducts on the number of factors to propagate a fixed vanishing range for modules with no global fixed vectors; it does not establish the increasing range of Theorem 1.9.

## Sources

- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Theorem 1.9 and Section 5 (Remark 5.9 and Section 5.C).
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9); [author PDF](https://www.epfl.ch/labs/egg/wp-content/uploads/2020/06/gafa.pdf), Theorem 14 (degree 2), p. 224.
- Nicolas Monod, "On the bounded cohomology of semi-simple groups, S-arithmetic groups and products", J. Reine Angew. Math. 640 (2010), 167–202, doi:10.1515/CRELLE.2010.024, arXiv:0710.5361v1, Proposition 3.2, Remark 3.3, and §§5.A–5.C.
