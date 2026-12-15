# Undecidability of linear graph homomorphism density inequalities

Given a positive integer $m$, finite simple graphs $H_1,\ldots,H_m$, and integers $a_1,\ldots,a_m$, no algorithm decides whether

$$
\sum_{j=1}^{m} a_j\,t(H_j;G)\ge 0
$$

holds for every nonempty finite simple graph $G$. Here $t(H;G)$ is the probability that a uniformly random map $V(H)\to V(G)$ sends edges to edges; the map need not be injective. Equivalently, it is the [number of homomorphisms divided by the number of maps](../../../random-graphs/graph-limits/hom-density-adj-weight.md).

## Proof sketch

Given an integer polynomial in $k\ge 6$ variables, construct its quantum graph and read off the graphs and integer coefficients in the sum. The resulting inequality is valid for every $G$ exactly when the polynomial is nonnegative everywhere on the reciprocal grid. A decision algorithm for the inequality would therefore decide the grid problem of Lemma 5.1.

## Remarks

Under the [homomorphism density convention](../../../random-graphs/graph-limits/hom-density.md) for a target without vertices, $t(H;\varnothing)$ is $1$ when $H$ has no vertices and $0$ otherwise. Admitting this target adds only the test on the sum of the coefficients of the empty source graphs; the reduction uses nonempty source graphs and has nonempty counterexamples.

Products of densities are densities of disjoint unions, so polynomial inequalities in graph homomorphism densities can also be written as linear inequalities. Hatami and Norine note after Theorem 2.12 that the analogous problem for linear inequalities in homomorphism *numbers* is undecidable as well, as observed by Kopparty and Rossman following Ioannidis and Ramakrishnan. In contrast, nonnegativity of a rational-coefficient polynomial on all real tuples is decidable.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Homomorphism density](../../../random-graphs/graph-limits/hom-density.md)
- [Edge weight of a simple graph](../../../random-graphs/graph-limits/adj-weight.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of polynomial nonnegativity on the reciprocal grid](reciprocal-grid-nonnegativity.md)
- [Encoding a polynomial by a quantum graph](polynomial-quantum-graph-encoding.md)

## Sources

- H. Hatami and S. Norine, “Undecidability of linear inequalities in graph homomorphism densities”, *J. Amer. Math. Soc.* 24 (2011), 547–565, [doi:10.1090/S0894-0347-2010-00687-X](https://doi.org/10.1090/S0894-0347-2010-00687-X). [arXiv:1005.2382v3](https://arxiv.org/abs/1005.2382v3), §2, p. 3 (density and disjoint unions), §2.4, pp. 6–7 (Theorem 2.12, the comparison with real polynomials, and the remark on homomorphism numbers); §5, p. 15 (proof of Theorem 2.12).
