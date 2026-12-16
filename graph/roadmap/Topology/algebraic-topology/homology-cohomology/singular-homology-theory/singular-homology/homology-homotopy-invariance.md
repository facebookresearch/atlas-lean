# Homotopic maps induce the same maps on singular homology

Let $X$ and $Y$ be topological spaces and let $f, g\colon X \to Y$ be continuous maps that are homotopic. Then for every integer $n$ the induced homomorphisms on singular homology agree: $f_* = g_*\colon H_n(X) \to H_n(Y)$.

## Proof sketch

Let $F\colon X \times I \to Y$ be a homotopy from $f$ to $g$. Subdividing each prism $\Delta^n \times I$ into $(n+1)$-simplices and composing with $F \circ (\sigma \times \mathrm{id}_I)$ gives the prism operator $P\colon C_n(X) \to C_{n+1}(Y)$, which satisfies $\partial P + P \partial = g_\# - f_\#$ for the chain maps induced by $f$ and $g$. So $f_\#$ and $g_\#$ are chain homotopic, and chain-homotopic chain maps induce equal maps on homology.

## Expansion

A good expansion of this node links each result it uses: Homotopy of continuous maps; Chain-homotopic chain maps between chain complexes of $R$-modules induce equal homomorphisms on homology; Prism operator: a homotopy $F\colon X \times I \to Y$ from $f$ to $g$ gives homomorphisms $P\colon C_n(X) \to C_{n+1}(Y)$ on singular chains with $\partial P + P\partial = g_\# - f_\#$.

## Depends on

- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Topological space](../../../../topological-spaces/topological-space.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
