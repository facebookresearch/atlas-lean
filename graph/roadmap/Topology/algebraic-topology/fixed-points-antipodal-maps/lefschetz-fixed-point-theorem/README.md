# Lefschetz fixed-point theorem

Let $f$ be a continuous self-map of a space $X$ whose integral homology groups are finitely generated and are zero above some degree. For each $j$, take the trace of $f_*$ on the free abelian group obtained from $H_j(X;\mathbb Z)$ by dividing out its torsion. The integral Lefschetz number is the alternating sum of these traces:

$$
\tau(f)=\sum_{j\ge0}(-1)^j\operatorname{tr}\bigl(f_*\mid H_j(X;\mathbb Z)/\mathrm{torsion}\bigr).
$$

Hatcher’s Theorem 2C.3 says that $\tau(f)\ne0$ forces a fixed point if $X$ is a retract of a finite simplicial complex. This includes a finite simplicial complex itself. Homotopic maps have the same number; for a map homotopic to the identity it equals $\chi(X)$.

With real coefficients, assume instead that $H_j(X;\mathbb R)$ is finite dimensional for each $j$ and nonzero for only finitely many $j$. Paulin uses

$$
L(f)=\sum_{j\ge0}(-1)^j\operatorname{tr}\bigl(f_*\mid H_j(X;\mathbb R)\bigr).
$$

This number is homotopy invariant. For a cellular self-map of a finite CW complex it can also be computed by taking the alternating sum of traces on the real cellular chain groups.

## Consequences

- A self-map of $S^n$, $n\ge1$, of degree $d$ has Lefschetz number $1+(-1)^n d$. If its degree is different from that of the antipodal map, it must have a fixed point (Hatcher, [§2.2, degree properties (f) and (g), pp. 134–135](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143)).
- On a **closed**, connected, orientable surface of genus $g\ge2$, any self-map homotopic to the identity has a fixed point. Its Lefschetz number is $2-2g$.

## Worked example

- [A fixed-point-free homeomorphism with Lefschetz number one](compact-double-limit-spiral.md)

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=188), §2.C, printed pp. 179–181, Theorem 2C.3 (integral trace and fixed-point criterion).
- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178), ENS 2009–10, E.85(1), (2), (4) and (5), pp. 178–179; [solutions on pp. 192–194](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=192) (real trace, cellular chains, spheres and surfaces).
