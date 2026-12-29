# Archimedean Gelfand–Kazhdan criterion

Let $G$ be a [real reductive group](schwartz-functions-on-a-real-reductive-group.md), let $S_1$ and $S_2$ be closed subgroups of $G$ with continuous characters $\chi_i : S_i \to \mathbb{C}^{\times}$, and let $\sigma$ be an anti-automorphism of $G$ that is continuous, written $x \mapsto x^{\sigma}$. Suppose that every [tempered generalized function](tempered-generalized-functions-on-a-real-reductive-group.md) $f$ on $G$ that is an eigenvector of the algebra $\mathrm{U}(\mathfrak{g}_{\mathbb{C}})^{G}$ of bi-invariant differential operators and satisfies $f(sx) = \chi_1(s) f(x)$ for $s \in S_1$ and $f(xs) = \chi_2(s)^{-1} f(x)$ for $s \in S_2$ also satisfies $f(x^{\sigma}) = f(x)$, these equalities being equalities of tempered generalized functions. Then for every pair of irreducible [Casselman–Wallach representations](casselman-wallach-representations-of-a-real-reductive-group.md) $U^{\infty}$ and $V^{\infty}$ of $G$ that are [contragredient to each other](casselman-wallach-representations-of-a-real-reductive-group.md),

$$
\dim \mathrm{Hom}_{S_1}(U^{\infty}, \mathbb{C}_{\chi_1}) \cdot \dim \mathrm{Hom}_{S_2}(V^{\infty}, \mathbb{C}_{\chi_2}) \le 1,
$$

where $\mathbb{C}_{\chi_i}$ is the one-dimensional representation of $S_i$ given by $\chi_i$ and $\mathrm{Hom}_{S_i}$ denotes the space of continuous $S_i$-homomorphisms.

## Expansion

Pages needed, for real reductive groups in Sun and Zhu's sense: the quotient of a smooth Fréchet representation of moderate growth by the kernel of a map into a Casselman–Wallach representation (the source's Lemma 3.7); the comparison, through $\sigma$, of how Schwartz densities act on two nonzero equivariant functionals, one on each representation (Lemma 4.1); and Schur's lemma for irreducible Casselman–Wallach representations.

## Remarks

The source's claims beyond the statement above. If, under the same conditions, every such $f$ vanishes, then the product of the two dimensions is $0$ (Theorem 2.3 (b), p. 6). For a reductive closed subgroup $G'$ of $G$ with $\sigma(G') = G'$ such that every tempered generalized function on $G$ invariant under conjugation by $G'$ is invariant under $x \mapsto x^{\sigma}$, the $G'$-invariant continuous bilinear functionals on $V \times V'$ form a space of dimension at most one for every irreducible Casselman–Wallach representation $V$ of $G$ and $V'$ of $G'$ (Corollary 2.5, p. 7). The source credits the original criterion to Gelfand and Kazhdan in the non-archimedean case and lists earlier versions for real reductive groups by Shalika, Kostant, Yamashita, and Aizenbud, Gourevitch and Sayag (Remark 2.4, p. 6).

## Depends on

- [Schwartz functions and densities on a real reductive group](schwartz-functions-on-a-real-reductive-group.md)
- [Tempered generalized functions on a real reductive group](tempered-generalized-functions-on-a-real-reductive-group.md)
- [Casselman–Wallach representations of a real reductive group](casselman-wallach-representations-of-a-real-reductive-group.md)

## Proof depends on

- [Matrix coefficients of distributional vectors](matrix-coefficients-of-distributional-vectors.md)
- [Casselman–Wallach globalization theorem](casselman-wallach-globalization.md): through the source's Lemma 3.7 and Schur's lemma, listed under Expansion

## Sources

- B. Sun and C.-B. Zhu, *A general form of Gelfand–Kazhdan criterion*, Manuscripta Mathematica 136 (2011), 185–197, doi:[10.1007/s00229-011-0437-x](https://doi.org/10.1007/s00229-011-0437-x) (not read; unverified); read in arXiv:0903.1409v6: Theorem 2.3 (a), pp. 5–6, with the conventions that follow it and Remark 2.4, p. 6; Theorem 2.3 (b), p. 6; Corollary 2.5, p. 7; the proof of Theorem 2.3, §4, pp. 11–13. <https://arxiv.org/abs/0903.1409v6>
