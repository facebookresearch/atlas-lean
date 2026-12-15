# Universal coefficient theorem for homology of pairs

Let $(X, A)$ be a pair of spaces, let $G$ be an [abelian group](../../../GroupTheory/group-basics/abelian-group.md), and let $n$ be an integer. Let $H_n(X, A)$ denote integral [relative singular homology](../homology-cohomology/singular-homology/relative-homology.md), $H_n(X, A; G)$ [relative singular homology with coefficients](../homology-cohomology/singular-homology/relative-homology-with-coefficients.md) in $G$, $\otimes$ the [tensor product](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) of abelian groups (over $\mathbb{Z}$), and $\mathrm{Tor}(H, G)$ the [Tor group](../../../Algebra/not-yet-classified/serre-positivity-conjecture/tor-module.md) of abelian groups $H$ and $G$, the first Tor module over $\mathbb{Z}$. Then

$$0 \to H_n(X, A) \otimes G \to H_n(X, A; G) \to \mathrm{Tor}(H_{n-1}(X, A), G) \to 0$$

is a split [short exact sequence](../../../Algebra/not-yet-classified/short-exact-sequences/short-exact-sequences.md) for every $n$, natural with respect to maps $(X, A) \to (Y, B)$, where $(Y, B)$ is another pair of spaces.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Relative singular homology of a pair of spaces](../homology-cohomology/singular-homology/relative-homology.md)
- [Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$](../homology-cohomology/singular-homology/relative-homology-with-coefficients.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Tor Module](../../../Algebra/not-yet-classified/serre-positivity-conjecture/tor-module.md)
- [Short Exact Sequences](../../../Algebra/not-yet-classified/short-exact-sequences/short-exact-sequences.md)

## Expansion

- Define pairs of spaces, maps of pairs, and split short exact sequences.

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.A, Theorem 3A.3, pp. 264-265 and Corollary 3A.4, p. 265](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=274).
