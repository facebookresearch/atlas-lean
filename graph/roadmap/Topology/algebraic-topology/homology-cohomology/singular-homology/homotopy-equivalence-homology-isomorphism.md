# A homotopy equivalence between topological spaces induces isomorphisms on all singular homology groups

Let $f\colon X \to Y$ be a homotopy equivalence of topological spaces. Then for every integer $n$ the induced homomorphism $f_*\colon H_n(X) \to H_n(Y)$ on singular homology with integer coefficients is an isomorphism.

## Proof sketch

Choose a homotopy inverse $g\colon Y \to X$, so that $g \circ f \simeq \mathrm{id}_X$ and $f \circ g \simeq \mathrm{id}_Y$. Homotopic maps induce equal homomorphisms on singular homology, and induced homomorphisms are functorial, so $g_* f_* = (g f)_* = (\mathrm{id}_X)_* = \mathrm{id}$ and likewise $f_* g_* = \mathrm{id}$. Hence $f_*$ is an isomorphism with inverse $g_*$.

## Depends on

- [Homotopy equivalence](../../homotopy-theory/mapping-cylinders/homotopy-equivalence.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Singular homology functor](../singular-homology-functor.md)

## Proof depends on

- [Homotopic maps induce the same maps on singular homology](homology-homotopy-invariance.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (author's online edition, PDF dated 26 October 2022; §2.1, Corollary 2.11, p. 111, with induced homomorphisms, functoriality, and Theorem 2.10 on pp. 110–111)][hatcher2022online].

[hatcher2022online]: https://pi.math.cornell.edu/~hatcher/AT/AT.pdf
