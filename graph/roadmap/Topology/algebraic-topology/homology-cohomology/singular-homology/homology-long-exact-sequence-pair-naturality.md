# Naturality of the long exact sequence of a pair in singular homology: a map of pairs $f\colon (X, A) \to (Y, B)$ induces a commutative ladder between the long exact sequences, so the connecting homomorphisms satisfy $\partial \circ f_* = (f|_A)_* \circ \partial$

Let $f\colon (X, A) \to (Y, B)$ be a map of pairs of topological spaces, that is, a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$. The homomorphisms $(f|_A)_*\colon H_n(A) \to H_n(B)$, $f_*\colon H_n(X) \to H_n(Y)$ and $f_*\colon H_n(X, A) \to H_n(Y, B)$ induced on integral singular homology carry the long exact sequence of the pair $(X, A)$ to that of $(Y, B)$, and every square of the resulting ladder commutes. In particular, the connecting homomorphisms satisfy $\partial \circ f_* = (f|_A)_* \circ \partial$ as maps $H_n(X, A) \to H_{n-1}(B)$ for every $n$.

## Proof sketch

The chain map $f_\sharp\colon C_*(X) \to C_*(Y)$ induced on singular chains carries $C_*(A)$ into $C_*(B)$. It therefore gives a map from the short exact sequence of chain complexes $0 \to C_*(A) \to C_*(X) \to C_*(X, A) \to 0$ to the corresponding sequence for $(Y, B)$. The squares involving maps induced by inclusions and quotients commute already at the chain level. The square with $\partial$ commutes by naturality of the connecting homomorphism for a map of short exact sequences of chain complexes. The rows are the long exact sequences of the pairs.

## Expansion

A good expansion of this node links each result it uses: Map of pairs of topological spaces $f\colon (X, A) \to (Y, B)$: a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$; Naturality of the long exact homology sequence: a morphism of short exact sequences of chain complexes of $R$-modules induces a commutative ladder between their long exact homology sequences, commuting with the connecting homomorphisms.

## Depends on

- [Long exact sequence of a pair in singular homology](homology-long-exact-sequence-pair.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Relative singular homology of a pair of spaces](relative-homology.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
