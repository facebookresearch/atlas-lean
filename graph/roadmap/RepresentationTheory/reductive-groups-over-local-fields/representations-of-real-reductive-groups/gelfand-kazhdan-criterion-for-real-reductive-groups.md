# Gelfand–Kazhdan criterion for real reductive groups

Let $G$ be a real reductive group, $S_1, S_2$ closed subgroups with continuous characters $\chi_i \colon S_i \to \mathbb{C}^\times$, and $\sigma$ a continuous anti-automorphism of $G$, written $x \mapsto x^\sigma$. Suppose that every tempered generalized function $f$ on $G$ that is an eigenvector of $\mathrm{U}(\mathfrak{g}_{\mathbb{C}})^G$ and satisfies $f(sx) = \chi_1(s) f(x)$ for $s \in S_1$ and $f(xs) = \chi_2(s)^{-1} f(x)$ for $s \in S_2$ also satisfies $f(x^\sigma) = f(x)$. Then for every pair of mutually contragredient irreducible Casselman–Wallach representations $U^\infty$ and $V^\infty$ of $G$,

$$\dim \mathrm{Hom}_{S_1}(U^\infty, \mathbb{C}_{\chi_1}) \cdot \dim \mathrm{Hom}_{S_2}(V^\infty, \mathbb{C}_{\chi_2}) \le 1,$$

the homomorphisms being continuous. Here the eigenvector condition is simultaneous for the $G$-invariant enveloping algebra acting as bi-invariant differential operators; the displayed transformation laws for $f$ are distributional pullbacks, not assertions of pointwise evaluation.

The inverse in the right translation law matters. In $\mathrm{U}(2)$ take both subgroups to be the centre, $\chi_1(zI)=z$ and $\chi_2(zI)=z^{-1}$. Without the inverse, centrality and $z\ne z^{-1}$ force every function satisfying both laws to be zero. But for the standard representation and its dual the two equivariant Hom spaces each have dimension two.

## Depends on

- [Schwartz functions and tempered generalized functions on a real reductive group](schwartz-functions-and-tempered-generalized-functions-on-real-reductive-groups.md)
- [Casselman–Wallach globalization theorem](casselman-wallach-globalization.md), for Casselman–Wallach representations

- [Generalized matrix coefficients of Casselman–Wallach representations](generalized-matrix-coefficients-of-casselman-wallach-representations.md)

## Proof depends on

See Expansion for the remaining steps.

## Expansion

If both Hom spaces are nonzero, fix one functional from each and apply the hypothesis to their generalized matrix coefficient; infinitesimal bi-invariance and the two translation laws are verified in §4. Invariance identifies the kernel of convolution against one vector with the kernel of a transformed density acting on the other (Lemma 4.1). Fixing the latter vector shows that all nonzero choices of the former give the same kernel. The convolution quotient is Casselman–Wallach (Lemma 3.7), so Schur’s lemma makes the quotient maps proportional. Repeat for the other Hom space. Separate the convolution quotient, annihilator comparison and Casselman–Wallach form of Schur’s lemma into prerequisites. If either Hom space is zero the bound is immediate.

## Sources

- B. Sun and C.-B. Zhu, "A general form of Gelfand–Kazhdan criterion", [arXiv:0903.1409v6](https://arxiv.org/abs/0903.1409v6): Theorem 2.3 (a), pp. 5–6, Remark 2.4, and §4, pp. 11–13 (its proof).
