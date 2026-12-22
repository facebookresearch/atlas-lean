# Long exact sequence of reduced homology of a pair: for a nonempty subspace $A$ of $X$, $\cdots \to \tilde H_n(A) \to \tilde H_n(X) \to H_n(X, A) \to \tilde H_{n-1}(A) \to \cdots$ is exact

Let $X$ be a topological space and $A \subseteq X$ a nonempty subspace. In integral singular homology, the sequence

$$\cdots \to \tilde H_n(A) \to \tilde H_n(X) \to H_n(X, A) \xrightarrow{\ \partial\ } \tilde H_{n-1}(A) \to \tilde H_{n-1}(X) \to \cdots \to \tilde H_0(X) \to H_0(X, A) \to 0$$

is exact. The first two maps in each degree are induced by the inclusions $A \to X$ and $(X, \varnothing) \to (X, A)$, and $\partial$ sends the class of a relative cycle to the class of its boundary.

## Proof sketch

Augment $C_*(A)$ and $C_*(X)$ by $\mathbb{Z}$ in degree $-1$, using the augmentation $\varepsilon$. The inclusion is the identity on the added $\mathbb{Z}$, so the quotient is still $C_*(X, A)$. This gives a short exact sequence of chain complexes $0 \to \tilde C_*(A) \to \tilde C_*(X) \to C_*(X, A) \to 0$. Since $A$ and $X$ are nonempty, $\varepsilon$ is surjective, and the homology of each augmented complex is its reduced homology, zero in degree $-1$. The long exact sequence in homology of a short exact sequence of chain complexes is then the stated sequence.

## Expansion

A good expansion of this node links each result it uses: Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex.

## Depends on

- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Relative singular homology of a pair of spaces](relative-homology.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)
- [Short exact sequence of chain complexes of $R$-modules](../../../../Algebra/modules/short-exact-sequence-chain-complexes.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
