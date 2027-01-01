# Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex

Let $X$ be a nonempty topological space with singular chain complex $(C_\bullet(X), \partial)$. The *augmentation* is the homomorphism $\varepsilon\colon C_0(X) \to \mathbb{Z}$ with $\varepsilon\big(\sum_i n_i \sigma_i\big) = \sum_i n_i$. Since $\varepsilon \circ \partial_1 = 0$, the sequence $\cdots \to C_2(X) \xrightarrow{\partial_2} C_1(X) \xrightarrow{\partial_1} C_0(X) \xrightarrow{\varepsilon} \mathbb{Z} \to 0$, with $\mathbb{Z}$ in degree $-1$, is a chain complex, the *augmented singular chain complex* of $X$. The *reduced homology groups* $\tilde H_n(X)$, for $n \in \mathbb{Z}$, are the homology groups of this augmented chain complex.

## Expansion

A good expansion of this node links each result it uses: The augmentation $\varepsilon\colon C_0(X) \to \mathbb{Z}$, $\varepsilon(\sum_i n_i\sigma_i) = \sum_i n_i$, of the singular chain complex of a topological space satisfies $\varepsilon \circ \partial_1 = 0$.

## Depends on

- [Chain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/chain-complex.md)
- [Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries](../../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)

## Proof depends on

- [The component map on simplicial zero-chains](../../../simplicial-homotopy-theory/simplicial-homology/component-map-on-simplicial-zero-chains.md)
- [Image of a vertex summand in the component coproduct](../../../simplicial-homotopy-theory/simplicial-homology/vertex-summand-in-the-component-coproduct.md)
- [The component map kills simplicial boundaries](../../../simplicial-homotopy-theory/simplicial-homology/component-map-kills-simplicial-boundaries.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
