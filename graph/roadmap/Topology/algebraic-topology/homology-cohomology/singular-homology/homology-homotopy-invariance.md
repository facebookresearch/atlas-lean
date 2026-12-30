# Homotopic maps induce the same maps on singular homology

Let $X$ and $Y$ be topological spaces and let $f, g\colon X \to Y$ be continuous maps that are homotopic. Then for every integer $n$ the induced homomorphisms on singular homology agree: $f_* = g_*\colon H_n(X) \to H_n(Y)$.

## Proof sketch

Let $I=[0,1]$ and let $F\colon X \times I \to Y$ be a homotopy from $f$ to $g$. For $n\ge 0$ and each singular simplex $\sigma\colon\Delta^n\to X$, subdividing the prism $\Delta^n \times I$ into $(n+1)$-simplices and composing with $F \circ (\sigma \times \mathrm{id}_I)$ gives the prism operator $P\colon C_n(X) \to C_{n+1}(Y)$, which satisfies $\partial P + P \partial = g_\# - f_\#$ for the chain maps induced by $f$ and $g$. So $f_\#$ and $g_\#$ are chain homotopic, and chain-homotopic chain maps induce equal maps on homology. Extending the integral singular chains by zero preserves this equality in nonnegative degrees. In negative degrees both homology groups vanish.

## Depends on

- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Homotopy of continuous maps](../../homotopy-theory/homotopy.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Integral coefficients](../../../not-yet-classified/integral/singular-integral-coefficients.md)
- [Singular chains extended by zero in negative degrees](../../../not-yet-classified/integer-grading/singular-chain-int-functor.md)
- [Integer-graded singular homology](../../../not-yet-classified/integer-grading/singular-homology-int-functor.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Proof depends on

- [The prism operator on singular chains](singular-chain-prism.md)
- [Homotopic complex maps induce equal homology maps](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homotopies-and-cones-of-chain-maps/homotopic-complex-maps-induce-equal-homology-maps.md)
- [Agreement with ordinary singular homology in nonnegative degrees](../../../not-yet-classified/integer-grading/singular-homology-nat-to-int-iso.md)
- [Vanishing of homology in negative degrees after extension by zero](../../../../CategoryTheory/homological-algebra/complexes-and-homology/embeddings-truncations-and-shapes/down-nat-to-int/is-zero-homology-extend-down-nat-to-int.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 (not read; unverified). [Online edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), PDF dated 26 October 2022, §2.1, Theorem 2.10, pp. 111–113 (not read; unverified).
