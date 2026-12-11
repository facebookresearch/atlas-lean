# Kauffman-Murasugi-Thistlethwaite crossing-number theorem (First Tait Conjecture)

Every reduced alternating diagram of a link realizes the minimal crossing number of that link, settling the first Tait conjecture.

**Theorem (Kauffman 1987; Murasugi 1987; Thistlethwaite 1987).** Let $L$ be a smooth link in $\mathbb{R}^3$ represented by a reduced alternating link diagram $D$ with $c(D)$ crossings. Then:

1. The crossing number of $L$ equals the crossing count of $D$:

$$
c(L) = c(D).
$$

2. If $D$ is connected, then $\operatorname{span}_t V_L(t) = c(D) = c(L)$. More generally, if $D$ is a disjoint union of $r \ge 1$ connected reduced alternating components $D_1, \dots, D_r$, then $\operatorname{span}_t V_L(t) = c(D) + r - 1$, and every diagram $D'$ of $L$ satisfies $c(D') \ge c(D)$.
3. If $L$ is a prime alternating link, then any non-alternating diagram $D'$ of $L$ satisfies the strict inequality $c(D') > c(L)$.

More generally, every adequate diagram $D$ (not necessarily alternating) satisfies $\operatorname{span}_A \langle D \rangle_A = 2c(D) + 2(k(\mathbf{0}) + k(\mathbf{1}) - 2)$ (Lickorish-Thistlethwaite 1988) and realizes the crossing number of its link, $c(L) = c(D)$ (Thistlethwaite 1988, Corollary 3.4; Khovanov 2000, Section 7.7).

## Depends on

- [Crossing number of a link](../knot-diagrams/crossing-number.md)
- [Links admitting an alternating diagram](../knot-diagrams/admits-alternating-diagram.md)
- [Reduced alternating diagrams and adequate link diagrams](reduced-alternating-diagram-and-adequate-states.md)
- [Kauffman bracket span inequality and alternating equality](kauffman-bracket-span-bound.md)

## Proof depends on

- [The crossing number is an isotopy invariant](../knot-diagrams/crossing-number-eq-of-isotopic.md)
- [Jones polynomial of an oriented link](jones-polynomial.md)
- [Kauffman bracket span inequality and alternating equality](kauffman-bracket-span-bound.md)

## Sources

- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Theorem 2.10, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
- K. Murasugi, *Jones polynomials and classical conjectures in knot theory*, Topology 26 (1987), no. 2, 187-194, Theorem A and Theorem B, [doi:10.1016/0040-9383(87)90058-9](https://doi.org/10.1016/0040-9383(87)90058-9).
- M. B. Thistlethwaite, *A spanning tree expansion of the Jones polynomial*, Topology 26 (1987), no. 3, 297-309, Theorem 1 and Corollary, [doi:10.1016/0040-9383(87)90003-6](https://doi.org/10.1016/0040-9383(87)90003-6).
- W. B. R. Lickorish and M. B. Thistlethwaite, *Some links with non-trivial polynomials and their crossing-numbers*, Comment. Math. Helv. 63 (1988), no. 4, 527-539, [doi:10.1007/BF02566777](https://doi.org/10.1007/BF02566777).
- M. B. Thistlethwaite, *On the Kauffman polynomial of an adequate link*, Invent. Math. 93 (1988), no. 2, 285-296, Corollary 3.4, [doi:10.1007/BF01394334](https://doi.org/10.1007/BF01394334).
- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 7.7, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 5, Theorem 5.13, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
