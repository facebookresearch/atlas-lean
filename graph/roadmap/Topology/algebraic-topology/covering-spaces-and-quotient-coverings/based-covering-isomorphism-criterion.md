# Based path-connected covering spaces with the same subgroup are isomorphic

Let $X$ be a locally path-connected space: for every point $x \in X$, every neighbourhood of $x$ contains a path-connected neighbourhood of $x$. Let $p\colon E \to X$ and $q\colon F \to X$ be [covering maps](covering-map.md) whose total spaces $E$ and $F$ are path-connected, that is, nonempty with any two points joined by a path. Let $x \in X$, $e \in p^{-1}(x)$ and $f \in q^{-1}(x)$. There is a homeomorphism $H\colon E \to F$ with $H(e) = f$ and $q \circ H = p$, that is, an [isomorphism of covering spaces](covering-space-isomorphism.md) taking $e$ to $f$, if and only if

$$
p_*\bigl(\pi_1(E, e)\bigr) = q_*\bigl(\pi_1(F, f)\bigr)
$$

as subgroups of $\pi_1(X, x)$, where $p_*\colon \pi_1(E, e) \to \pi_1(X, x)$ and $q_*\colon \pi_1(F, f) \to \pi_1(X, x)$ are the homomorphisms induced by $p$ and $q$. The base $X$ need not be path-connected.

## Remarks

Hatcher states this criterion for a base $X$ that is path-connected as well as locally path-connected (Proposition 1.37, p. 67).

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), the author's online edition, §1.3, Proposition 1.37, p. 67.
