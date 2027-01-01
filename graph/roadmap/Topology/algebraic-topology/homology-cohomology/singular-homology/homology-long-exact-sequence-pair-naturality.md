# Naturality of the long exact sequence of a pair in singular homology: a map of pairs $f\colon (X, A) \to (Y, B)$ induces a commutative ladder between the long exact sequences, so the connecting homomorphisms satisfy $\partial \circ f_* = (f|_A)_* \circ \partial$

Let $f\colon (X, A) \to (Y, B)$ be a map of pairs of topological spaces, that is, a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$. The homomorphisms $(f|_A)_*\colon H_n(A) \to H_n(B)$, $f_*\colon H_n(X) \to H_n(Y)$ and $f_*\colon H_n(X, A) \to H_n(Y, B)$ induced on integral singular homology carry the long exact sequence of the pair $(X, A)$ to that of $(Y, B)$, and every square of the resulting ladder commutes. In particular, the connecting homomorphisms satisfy $\partial \circ f_* = (f|_A)_* \circ \partial$ as maps $H_n(X, A) \to H_{n-1}(B)$ for every $n$.

## Proof sketch

The chain map $f_\sharp\colon C_*(X) \to C_*(Y)$ induced on singular chains carries $C_*(A)$ into $C_*(B)$. It therefore gives a map from the short exact sequence of chain complexes $0 \to C_*(A) \to C_*(X) \to C_*(X, A) \to 0$ to the corresponding sequence for $(Y, B)$. The squares involving maps induced by inclusions and quotients commute already at the chain level. The square with $\partial$ commutes by naturality of the connecting homomorphism for a map of short exact sequences of chain complexes. The rows are the long exact sequences of the pairs.

## Depends on

- [Maps of pairs of topological spaces](map-of-pairs.md)
- [Long exact sequence of a pair in singular homology](homology-long-exact-sequence-pair.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Relative singular homology of a pair of spaces](relative-homology.md)
- [Singular homology functor](../singular-homology-functor.md)
- [Maps induced on relative singular homology](relative-homology-induced-homomorphism.md)

## Proof depends on

- [The functorial sequence of singular chains of a pair](../../../not-yet-classified/relative-homology/singular-pair-cokernel-sequence-functor.md)
- [Naturality of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/functorial-exact-six-term-homology-sequences/exact-sequence-functor.md)
- [Naturality of the connecting homomorphism](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/functorial-exact-six-term-homology-sequences/nat-trans.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
