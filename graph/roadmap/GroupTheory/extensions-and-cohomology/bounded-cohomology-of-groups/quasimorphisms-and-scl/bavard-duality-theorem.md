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

- [Gersten boundary norm](gersten-boundary-norm.md)
- [Dual of boundaries and quasimorphisms](dual-of-boundaries-is-quasimorphisms.md)
- [Gersten boundary norm duality](gersten-norm-duality.md)
- [Stable commutator length equals one quarter of the filling norm](scl-equals-quarter-filling-norm.md)
- [Homogenization of a quasimorphism](homogenization-of-a-quasimorphism.md)
- [Bavard's commutator identity for the defect of a homogeneous quasimorphism](bavard-commutator-defect-identity.md)
- [Conjugacy invariance and abelian additivity of homogeneous quasimorphisms](conjugacy-invariance-and-commutator-bounds.md)
- [Hahn–Banach extension with the same norm](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)
- [When an indexed supremum is strictly above the least element](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/suprema-of-families-in-complete-lattices/bot-lt-isup.md)
- [The real supremum of the empty set in Mathlib](../../../../SetTheory/number-systems/order-completeness-and-the-archimedean-property/real-ssup-empty.md)

## Expansion

- Prove that $\|g^n\|_B=\sup\{|\phi(g^n)|:\phi\in\widehat Q(G),\ D(\phi)\le 1\}$ for every $n\ge1$ ([Gersten boundary norm duality](gersten-norm-duality.md)).
- Prove that $\mathrm{scl}_G(g)=\tfrac14\lim_{n\to\infty}\tfrac1n\sup\{|\phi(g^n)|:\phi\in\widehat Q(G),\ D(\phi)\le 1\}$ (Calegari, 2009, proof of Theorem 2.70, p. 35).
- Prove that $|\phi(h)-\bar\phi(h)|\le D(\phi)$ for every quasimorphism $\phi$ on $G$ with homogenization $\bar\phi$ and every $h\in G$ ([Homogenization of a quasimorphism](homogenization-of-a-quasimorphism.md)).
- Prove that $\mathrm{scl}_G(g)=\tfrac14\sup\{|\bar\phi(g)|:\phi\in\widehat Q(G),\ D(\phi)\le 1\}$, using the previous estimate, $\bar\phi(g^n)=n\bar\phi(g)$ and a diagonal subsequence (Calegari, 2009, proof of Theorem 2.70, pp. 35–36).
- Prove that $D(\bar\phi)\le 2D(\phi)$ for every quasimorphism $\phi$ on $G$ ([Homogenization of a quasimorphism](homogenization-of-a-quasimorphism.md)).
- Prove that $|\phi(g^n)|\le 2mD(\phi)$ for every homogeneous quasimorphism $\phi$ whenever $g^n$ is a product of $m$ commutators (stated without proof in Calegari, 2009, proof of Theorem 2.70, p. 36).
- Prove that for every $g\in[G,G]$ the homogeneous quasimorphisms extremal for $g$, together with $0$, form a nontrivial convex cone closed in the defect and weak-$*$ topologies (Calegari, 2009, Proposition 2.88, pp. 41–42).

## Sources

- Christophe Bavard, *Longueur stable des commutateurs*, Enseign. Math. (2) 37 (1991), 109–150, [DOI 10.5169/seals-58734](https://doi.org/10.5169/seals-58734), Section 3, Theorem.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Theorem 2.70 and Proposition 2.88.
