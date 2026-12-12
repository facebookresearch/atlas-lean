# The mapping cylinder $M_f$ of a map $f\colon X \to Y$ deformation retracts onto $Y$, by a retraction $r\colon M_f \to Y$ with $r \circ i = f$ for the inclusion $i\colon X \to M_f$

Let $f\colon X \to Y$ be a continuous map of topological spaces. Let $M_f$ be its mapping cylinder, the quotient space of $(X \times I) \sqcup Y$ by the identifications $(x,1) \sim f(x)$ for $x \in X$. Let $i\colon X \to M_f$ be the map $x \mapsto [(x,0)]$. Then the image of $Y$ in $M_f$ is a subspace homeomorphic to $Y$, and it is a deformation retract of $M_f$. The retraction can be taken to be the map $r\colon M_f \to Y$ given by $r[(x,s)] = f(x)$ and $r[y] = y$. This retraction satisfies $r \circ i = f$.

## Proof sketch

Define $H\colon M_f \times I \to M_f$ by $H([(x,s)], t) = [(x, (1-t)s + t)]$ and $H([y], t) = [y]$. This formula respects the identifications $(x,1) \sim f(x)$. The quotient map $(X \times I) \sqcup Y \to M_f$, multiplied by the locally compact Hausdorff space $I$, is again a quotient map, so $H$ is continuous by the universal property of the quotient topology. Then $H_0$ is the identity, $H_1$ is the composite of $r$ with the inclusion of $Y$, and each $H_t$ fixes $Y$. The map $r$ is continuous by the same universal property. Since $r$ restricted to the image of $Y$ inverts the continuous injection $Y \to M_f$, that injection is an embedding. Finally, $r \circ i = f$ holds by the formula for $r$.

## Expansion

A good expansion of this node links each result it uses: Deformation retraction of a topological space $X$ onto a subspace $A$: a homotopy $X \times [0,1] \to X$ from the identity of $X$ to a retraction onto $A$ that fixes $A$ pointwise; Mapping cylinder M_f of a map f: X → Y: the quotient of (X × [0, 1]) ⊔ Y identifying (x, 1) with f(x); Universal property of the quotient topology: for a quotient map $q\colon X \to Y$, a continuous map $X \to Z$ constant on the fibres of $q$ factors uniquely through a continuous map $Y \to Z$.

## Depends on

- [Homeomorphism](../../topological-spaces/homeomorphism.md)

## Proof depends on

- [Prod Map left](../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
