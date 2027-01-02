# Continuous coinduction from the trivial group

Let $G$ be a topological group and $R$ a ring with a topology. Let $V$ be an $R$-module whose
additive group is a topological group and whose scalar multiplication is continuous. Let $\pi$ be
a representation of $G$ on $V$ by continuous $R$-linear maps, with $(g,v) \mapsto \pi(g)v$ jointly
continuous.

On the space $C(G,V)$ of continuous maps with the compact-open topology, consider the two actions
given for $g,x \in G$ and $f \in C(G,V)$ by

$$
(g \cdot f)(x) = f(xg), \qquad (g \star f)(x) = \pi(g)f(g^{-1}x).
$$

The first is coinduction of the trivial representation of the trivial group on $V$. The map
$T$ given by $(Tf)(x) = \pi(x)f(x^{-1})$ is a continuous $R$-linear isomorphism from the first
representation to the second: $T(g \cdot f) = g \star T(f)$. Its inverse is given by the same formula.

## Sources

- Mathlib, `Mathlib/RepresentationTheory/Continuous/Basic.lean`, `ContRepresentation.coindEquivCoind₁`
  (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, lines 669–676).
