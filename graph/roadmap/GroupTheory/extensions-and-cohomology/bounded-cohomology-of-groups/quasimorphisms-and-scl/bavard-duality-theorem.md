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

## Expansion

- Prove the passage from the limiting suprema over quasimorphisms to the supremum of their homogenized evaluations, using the uniform approximation estimate and diagonal subsequence in Calegari, Theorem 2.70.
- Prove attainment by an extremal homogeneous quasimorphism when $\mathrm{scl}_G(g)>0$, using Calegari, Proposition 2.88.

## Sources

- Christophe Bavard, *Longueur stable des commutateurs*, Enseign. Math. (2) 37 (1991), 109–150, [DOI 10.5169/seals-58734](https://doi.org/10.5169/seals-58734), Section 3, Theorem.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Theorem 2.70 and Proposition 2.88.
