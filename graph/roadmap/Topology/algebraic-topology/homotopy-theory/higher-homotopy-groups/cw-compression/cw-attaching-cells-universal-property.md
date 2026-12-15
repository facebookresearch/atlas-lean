# Universal property of attaching cells

Let $X$ and $Y$ be [topological spaces](../../../../topological-spaces/topological-space.md), let $n \ge 0$ be an integer, and let $X'$ be obtained from $X$ by attaching a family of $n$-cells $D^n_\alpha$ ($\alpha \in J$) via [continuous attaching maps](../../../../topological-spaces/continuous-map.md) $\varphi_\alpha \colon S^{n-1} \to X$ as the [quotient space](../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-map-topological.md) of $X \sqcup \bigsqcup_{\alpha \in J} D^n_\alpha$ identifying each $x \in S^{n-1} = \partial D^n_\alpha$ with $\varphi_\alpha(x) \in X$. Then for every continuous map $g \colon X \to Y$ and every family of continuous maps $h_\alpha \colon D^n_\alpha \to Y$ satisfying $h_\alpha|_{S^{n-1}} = g \circ \varphi_\alpha$ for all $\alpha \in J$, there is a unique continuous map $F \colon X' \to Y$ extending $g$ on $X$ and factoring $h_\alpha$ through the characteristic map of $D^n_\alpha$ for every $\alpha \in J$.

## Depends on

- [Topological space](../../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)
- [Quotient map](../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-map-topological.md)

## Proof depends on

- [A function on the target of a quotient map is continuous iff its composite with the quotient map is continuous](../../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md)

## Expansion

- Define the disjoint-union topology on a disjoint union of topological spaces (used without definition in Hatcher, *Algebraic Topology*, Chapter 0, p. 5, and Appendix, p. 520).
- Define the closed $n$-disk $D^n$ (used without definition in Hatcher, *Algebraic Topology*, Chapter 0, p. 5).
- Define the unit $(n-1)$-sphere $S^{n-1} = \partial D^n$ (used without definition in Hatcher, *Algebraic Topology*, Chapter 0, p. 5).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, p. 5 (<https://pi.math.cornell.edu/~hatcher/AT/ATch0.pdf>), and Appendix, p. 520 (<https://pi.math.cornell.edu/~hatcher/AT/ATapp.pdf>).
