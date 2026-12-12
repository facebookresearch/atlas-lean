# A simply connected covering space covers every path-connected covering space

Let $X$ be a path-connected and locally path-connected space, let $p\colon \widetilde X \to X$ be a covering space with $\widetilde X$ simply connected, and let $q\colon X' \to X$ be a covering space with $X'$ path-connected. Here a path-connected space is nonempty and any two of its points are joined by a path, and a simply connected space is in particular path-connected, so $\widetilde X$ and $X'$ are nonempty. Then there is a map $r\colon \widetilde X \to X'$ with $q \circ r = p$, and $r$ is a covering map.

## Depends on

- [Covering map](covering-map.md)
- [Simply connected space](../simply-connected-spaces/simply-connected.md)
- [Path in a topological space](../homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Path-connected space](../../general-topology/connectedness/path-connected-space.md)
- [Locally path-connected space](../../general-topology/connectedness/locally-path-connected-space.md)

## Proof depends on

- [Surjectivity of a covering map over a preconnected base](surjective.md)
- [A covering space of a locally path-connected space is locally path-connected](covering-of-locally-path-connected-space.md)
- [A sufficient condition for a unique based lift](lifting-criterion.md): it lifts $p$ through $q$.

## Expansion

Supply the covering-factor result: over a locally path-connected base, a continuous factor between two covering spaces is itself a covering map (Hatcher, §1.3, Exercise 16, first assertion, p. 80). This project's Lean proves it, over a locally connected base, as `IsCoveringMap.of_comp_of_locallyConnectedSpace`; once that declaration has its page, list the page under Proof depends on and remove this section.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=77), the author's online edition, §1.3, p. 68 (paragraph after Theorem 1.38, a consequence of the lifting criterion).
