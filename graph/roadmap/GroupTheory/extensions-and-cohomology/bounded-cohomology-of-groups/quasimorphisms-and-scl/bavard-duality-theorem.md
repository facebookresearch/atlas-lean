# Bavard's duality theorem

For every group $G$ and every element $g \in [G, G]$, the stable commutator length equals the supremum over non-homomorphism homogeneous quasimorphisms of $|\phi(g)| / (2 D(\phi))$.

**Theorem (Bavard, 1991).** Let $G$ be a group and let $g \in [G, G]$. Then

$$
\mathrm{scl}_G(g) = \sup_{\phi \in Q^h(G) \setminus \mathrm{Hom}(G, \mathbb{R})} \frac{|\phi(g)|}{2\,D(\phi)},
$$

where the denominator satisfies $D(\phi) > 0$ for every $\phi \in Q^h(G) \setminus \mathrm{Hom}(G, \mathbb{R})$, and the supremum over an empty index set (when $Q^h(G) = \mathrm{Hom}(G, \mathbb{R})$) is $0$. Moreover, if $\mathrm{scl}_G(g) > 0$, the supremum is attained by an extremal homogeneous quasimorphism $\phi \in Q^h(G) \setminus \mathrm{Hom}(G, \mathbb{R})$.

## Depends on

- [Homogeneous quasimorphism](homogeneous-quasimorphism.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)

## Proof depends on

- [Bavard's commutator identity for the defect of a homogeneous quasimorphism](bavard-commutator-defect-identity.md)
- [Conjugacy invariance and abelian additivity of homogeneous quasimorphisms](conjugacy-invariance-and-commutator-bounds.md)
- [Hahn–Banach extension with the same norm](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)

## Expansion

Split out: (1) easy inequality $\mathrm{scl}_G(g) \ge |\phi(g)| / (2 D(\phi))$ for every $\phi \in Q^h(G) \setminus \mathrm{Hom}(G, \mathbb{R})$, proved from $g^n = \prod_{i=1}^k [a_i, b_i]$ giving $n|\phi(g)| = |\phi(g^n)| \le (2k - 1)D(\phi) \le 2k\,D(\phi)$ via Bavard's commutator defect identity; (2) extension of $\mathrm{scl}$ to a seminorm on the real space $B_1^H(G)$ of homogenized $1$-boundaries $\ker(\partial \colon C_1(G; \mathbb{R}) \to C_0(G; \mathbb{R})) / H$ (Calegari Section 2.6, Lemma 2.69); (3) isometric identification of the topological dual of $(B_1^H(G), \mathrm{scl})$ with $(Q^h(G) / \mathrm{Hom}(G, \mathbb{R}), 2 D(\cdot))$; and (4) application of the Hahn–Banach norm-preserving extension theorem to produce a dual functional $\phi \in Q^h(G)$ with $2 D(\phi) = 1$ and $\phi(g) = \mathrm{scl}_G(g)$ (Calegari Theorem 2.70; Bavard Section 3).

## Sources

- Christophe Bavard, *Longueur stable des commutateurs*, Enseign. Math. (2) 37 (1991), 109–150, [DOI 10.5169/seals-58734](https://doi.org/10.5169/seals-58734), Section 3, Theorem.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Theorem 2.70 and Proposition 2.88.
