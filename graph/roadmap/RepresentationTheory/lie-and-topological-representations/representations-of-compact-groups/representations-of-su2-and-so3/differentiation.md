# From continuous SU(2) representations to complex sl₂-modules

Differentiation at the identity followed by complex-linear extension gives an equivalence between finite-dimensional continuous complex representations of $\mathrm{SU}(2)$ and finite-dimensional complex representations of $\mathfrak{sl}_2(\mathbb C)$. Here $\mathfrak{sl}_2(\mathbb C)$, the Lie algebra of traceless complex $2\times2$ matrices, is identified with the complexification of the Lie algebra of $\mathrm{SU}(2)$. On morphisms the correspondence keeps the same intertwining linear map.

## Depends on

- [Characterization of $\mathrm{SU}(2)$](../../../../GroupTheory/linear-groups/the-special-unitary-group-su-2/mem-special-unitary-group-fin-two-iff.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Lie Module Cat](../../the-linear-category-of-lie-modules/lie-module-cat.md)
- [Hom](../../the-linear-category-of-lie-modules/hom.md)
- [Equivalence of categories](../../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

## Proof depends on

- [Low-dimensional isomorphism Spin(3) ≅ SU(2)](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/pin-spin-and-spin-c-groups/low-dimensional-isomorphism-spin3-su2.md)
- [Simply Connected Space sphere](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected-space-sphere.md)

## Expansion

- Prove that $\mathrm{SU}(2)$ is isomorphic as a Lie group to the group of unit quaternions under multiplication, whose underlying manifold is the $3$-sphere $S^3$ ([Low-dimensional isomorphism $\operatorname{Spin}(3) \cong \mathrm{SU}(2)$](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/pin-spin-and-spin-c-groups/low-dimensional-isomorphism-spin3-su2.md)).
- Prove that the $3$-sphere $S^3$ (the unit sphere in the ambient real vector space $\mathbb{R}^4$ of dimension $4>2$) is simply connected ([Simply Connected Space sphere](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected-space-sphere.md)).
- Prove that every continuous group homomorphism between Lie groups is smooth (used without proof in Hall, 2000, arXiv:math-ph/0005032v1, Chapter 2, Proposition 2.16, p. 22, citing Bröcker and tom Dieck, 1985, *Representations of Compact Lie Groups*).
- Prove that if $G_1$ and $G_2$ are Lie groups with Lie algebras $\mathfrak{g}_1$ and $\mathfrak{g}_2$ and $G_1$ is connected and simply connected, then differentiation gives a bijection $\operatorname{Hom}(G_1, G_2) \to \operatorname{Hom}(\mathfrak{g}_1, \mathfrak{g}_2)$ (Kirillov, 2007, Section 3.8, Theorem 3.41, pp. 40–41).
- Prove that if $G$ is a connected, simply connected Lie group with Lie algebra $\mathfrak{g}$, then every finite-dimensional smooth complex representation $\mathfrak{g} \to \mathfrak{gl}(V)$ lifts uniquely to a smooth representation $G \to \mathrm{GL}(V)$ (Kirillov, 2007, Section 4.1, Theorem 4.3(2), p. 50).
- Prove that for finite-dimensional smooth complex representations $V$ and $W$ of a Lie group $G$ with Lie algebra $\mathfrak{g}$, every complex-linear map $V \to W$ that intertwines the $G$-actions intertwines the differentiated $\mathfrak{g}$-actions (Kirillov, 2007, Section 4.1, Theorem 4.3(1), p. 50).
- Prove that if moreover $G$ is connected and simply connected, every complex-linear map $V \to W$ that intertwines the differentiated $\mathfrak{g}$-actions intertwines the $G$-actions (stated without proof in Kirillov, 2007, Section 4.1, Theorem 4.3(2), p. 50).
- Prove that the inclusion of the Lie algebra $\mathfrak{su}(2)$ of $\mathrm{SU}(2)$ (traceless skew-Hermitian $2 \times 2$ complex matrices) into $\mathfrak{sl}_2(\mathbb{C})$ induces a complex Lie algebra isomorphism $\mathfrak{su}(2)_{\mathbb{C}} \cong \mathfrak{sl}_2(\mathbb{C})$ (stated without proof in Kirillov, 2007, Section 3.10, p. 45).
- Let $\mathfrak g$ be a finite-dimensional real Lie algebra and $V,W$ two finite-dimensional complex representations of $\mathfrak g$. For each action $\rho$, Kirillov (2007, §4.1, Lemma 4.4, p. 50) gives the extension $\rho_{\mathbb C}(X+iY)=\rho(X)+i\rho(Y)$ on $\mathfrak g_{\mathbb C}$. Supply the remaining checks: complex linearity, preservation of brackets, uniqueness and $\operatorname{Hom}_{\mathfrak g}(V,W)=\operatorname{Hom}_{\mathfrak g_{\mathbb C}}(V,W)$ for complex-linear intertwiners. The last equality follows by applying the formula in one direction and restricting to $\mathfrak g$ in the other.

## Sources

Source: A. Kirillov Jr., [*Introduction to Lie Groups and Lie Algebras*](https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf), §4.1, Theorem 4.3(1–2), Lemma 4.4 and Example 4.5, p. 50 (differentiation, complexification and the intertwining maps); §4.8, proof of Theorem 4.52, p. 62 (the finite-dimensional case for $\mathrm{SU}(2)$).

Source: B. C. Hall, [*An Elementary Introduction to Groups and Representations*](https://arxiv.org/pdf/math-ph/0005032v1), arXiv:math-ph/0005032v1, Definition 2.13, p. 19, and Proposition 2.16, p. 22 (continuous homomorphisms); Propositions 5.4–5.5, p. 68 (derivative and complex-linear extension); discussion before Proposition 6.2, p. 102 (the simply connected group $\mathrm{SU}(2)$ and $\mathfrak{sl}_2(\mathbb C)$).

Source: A. Kirillov Jr., *Introduction to Lie Groups and Lie Algebras*, author's lecture-notes PDF dated 3 October 2007 (SHA-256 `0d67678c971b449045524c6c5572a7c10f40a330edea15af79fc1361b6a71351`), read; the Expansion locators (§3.8, Theorem 3.41, pp. 40–41; §3.10, p. 45; §4.1, Theorem 4.3 and Lemma 4.4, p. 50) follow this copy.
