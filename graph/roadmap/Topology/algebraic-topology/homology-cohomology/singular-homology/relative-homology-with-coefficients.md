# Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$

Let $X$ be a topological space, $A \subseteq X$ a subspace, and $G$ an abelian group. Let $C_n(X)$ be the singular chain group of $X$, the free abelian group on the singular $n$-simplices $\sigma\colon \Delta^n \to X$, with singular boundary map $\partial_n\colon C_n(X) \to C_{n-1}(X)$. The singular chain group $C_n(A)$ is the subgroup spanned by the simplices with image in $A$, and $\partial_n$ carries it into $C_{n-1}(A)$. So $\partial_n$ induces a boundary map on the quotients $C_n(X, A) = C_n(X)/C_n(A)$, which form the relative singular chain complex of $(X, A)$.

The *relative singular chain complex with coefficients in $G$* is the chain complex with groups $C_n(X, A; G) = (C_n(X)/C_n(A)) \otimes_{\mathbb{Z}} G$ and boundary maps $\partial_n \otimes \mathrm{id}_G\colon C_n(X, A; G) \to C_{n-1}(X, A; G)$. The *relative singular homology of $(X, A)$ with coefficients in $G$* is its homology:

$$H_n(X, A; G) = \ker(\partial_n \otimes \mathrm{id}_G) \,/\, \operatorname{im}(\partial_{n+1} \otimes \mathrm{id}_G)$$

for each integer $n \ge 0$.

## Expansion

A good expansion of this node links each result it uses: Chain complex of modules over a ring $R$ (of abelian groups when $R = \mathbb{Z}$); Tensor product $f \otimes g\colon M \otimes_R N \to M' \otimes_R N'$ of homomorphisms of modules over a commutative ring, determined by $m \otimes n \mapsto f(m) \otimes g(n)$; Tensor product M ⊗_R N of modules over a commutative ring: the module through which every R-bilinear map from M × N factors uniquely.

## Depends on

- [Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries](../../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md)
- [Relative singular homology of a pair of spaces](relative-homology.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
