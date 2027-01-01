# Sums of the angles of the three-polygon construction

The two small angles of the three-polygon construction are never multiples of $\pi/(2n)$, alone or in pairs, and a sum of
at most three of them determines how many terms it has.

Let $n$ be an odd integer; an angle is *clean* when it equals $k\pi/(2n)$ for some integer $k$. Let
$\alpha = 3\pi/8$ and $\beta = 7\pi/16$, as for the [wheel, the staple and the shuriken](wheel-staple-and-shuriken.md).

**Lemma (Demaine and Langerman).**

1. Clean angles add up to a clean angle, and clean angles together with exactly one angle that is not clean add up to an
   angle that is not clean.
2. For $\theta_1, \theta_2 \in \{\alpha, \beta\}$, neither $\theta_1$ nor $\theta_1 + \theta_2$ is clean.
3. For $\theta_1, \theta_2, \theta_3 \in \{\alpha, \beta\}$,
   $\theta_1 \in [\tfrac{3}{8}\pi, \tfrac{7}{16}\pi]$, $\theta_1 + \theta_2 \in [\tfrac{3}{4}\pi, \tfrac{7}{8}\pi]$ and
   $\theta_1 + \theta_2 + \theta_3 \in [\tfrac{9}{8}\pi, \tfrac{21}{16}\pi]$. These three intervals do not overlap; hence the
   value of a sum of at most three angles from $\{\alpha, \beta\}$ determines how many terms it has.

## Depends on

- [The wheel, the staple and the shuriken built from signed free Wang tiles](wheel-staple-and-shuriken.md), for $\alpha$ and $\beta$

## Proof depends on

None.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): the definition of clean angles, Property 1 with its proof and Lemma 3.2 (Section 3.2, p. 39:7). The source prints the intervals of Lemma 3.2 as open; since the sums attain all six endpoints, the page states them closed.
