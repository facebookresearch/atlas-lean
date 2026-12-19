# Bending along arcs and across joints

Two arcs can meet on the same tangent line and still reverse direction. Keep the one-sided **forward** directions: a straight continuation costs nothing and turning back costs half a revolution. For a compact regular smooth piece $c:[a,b]\to\mathbb R^n$ ($n\ge1$), let $s$ be increasing arclength, $T=dc/ds$ and $\kappa=\|dT/ds\|$. Its unsigned bend is $\int\kappa\,ds=\int_a^b\kappa(t)\|c'(t)\|\,dt$. The parameter interval, not just the image in space, determines which joints to count.

## Expansion


- At a joint of two regular smooth pieces in Euclidean space, with unit terminal and initial velocities $u,v$, respectively, the unsigned corner angle is $\arccos\langle u,v\rangle\in[0,\pi]$. In particular it is $\pi$ when $v=-u$.
- For a finite concatenation of compact regular smooth arcs, add the integrals $\int\kappa\,ds$ on its pieces and the angles at its interior joints. Splitting a smooth piece adds a zero angle, so the result is independent of the chosen subdivision.
- Identifying the ends of an interval traversal with equal endpoint positions adds the angle between the last and first forward tangents. It is not part of the interval total, and vanishes for a smooth regular traversal of a circle domain.
- For an ordered polygonal chain suppress consecutive coincident vertices (also across the seam for cyclic data). Each remaining edge has constant direction, so only successive edge directions contribute; include the last-to-first pair exactly in the cyclic case. A segment followed by its reverse has one reversal as an interval and two as a cycle.
- Refining a chain by inserting ordered sample points cannot decrease this sum. For a nonzero edge split into two nonzero vectors, the old unit direction lies between their directions on a shortest circular arc (or equals one of them for opposite vectors); the triangle inequality for angles pays for the change at the neighbouring joints. This also covers the cyclic seam. If the coarse edge had coincident ends $p,p$, inserting $x\ne p$ instead restores a detour $p,x,p$: its reversal alone costs $\pi$, at least the old angle at $p$. Inserting another copy of $p$ changes nothing.
- The [planar cusp example](planar-cusp-bend.md) computes the regular-arc contributions and the reversal at one joint; subdivision, cyclic seams, and polygonal refinement require separate arguments.

## Depends on

- [Spatial specialisation: curvature from velocity and acceleration](../f-ry-milnor-theorem/curvature.md)
- [The curvature integral over one fixed parameter period](../f-ry-milnor-theorem/total-curvature.md)
- [Unsigned corner angle at a joint](unsigned-corner-angle.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §3E, p. 31 (the smooth integral); §§4A–C, pp. 40–43, especially Exercise 4.4 and its hint on p. 190 (joints, polygons and refinement).