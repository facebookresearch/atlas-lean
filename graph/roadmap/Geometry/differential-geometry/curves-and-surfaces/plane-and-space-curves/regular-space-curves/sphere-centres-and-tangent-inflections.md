# Finding a sphere from the moving frame

For a smooth unit-speed space curve with nowhere-zero curvature $\kappa$ and torsion $\tau$, write $\rho=1/\kappa$ and choose $B'=-\tau N$. Uribe-Vargas gives the spherical-curve criterion $(\rho'/\tau)'=-\rho\tau$ on an interval. The centre of the osculating sphere is $r+\rho N+(\rho'/\tau)B$; its radius is $\sqrt{\rho^2+(\rho'/\tau)^2}$. Constant osculating radius alone is not the criterion for the curve to lie on a fixed sphere.

Ghomi’s closed-curve bound uses the number $P^+$ of pairs of distinct parameter values with matching unit tangent, the number $I$ of inflections and the number $V$ of vertices (zeros of the torsion determinant). For a regular $C^3$ closed space curve it gives $2(P^++I)+V\ge4$. For a locally injective $C^2$ parametrisation $\gamma:S^1\to S^2$ whose image has the origin in its convex hull, the corresponding bound is $2(D^++S)+J\ge4$, where $D^+$ counts pairs with the same image, $S$ counts singular parameter values, and $J$ counts inflections.

With positive curvature, the geodesic curvature of the tangent indicatrix, with the Frenet orientation, is $\tau/\kappa$ (Ghomi, §1, p. 2). In particular, a regular closed space curve with no inflections or vertices has repeated tangent directions of the same orientation. Petrunin and Zamora Barrera’s semisolution to Exercise 5.13 also records $\int \tau/\kappa\,ds=0$ over a closed smooth spherical curve; the integral does not require division by torsion.

## Expansion

Separate the pointwise contact sphere, the criterion for a fixed sphere, and the global bounds for a closed tangent indicatrix. Keep the hypotheses at torsion zeros distinct.

## Depends on

- [The frame and its torsion sign](frame.md)
- [Closure from the mean of the tangent](prescribed-tangent.md)
- [Circular helices with given constant invariants](fixed-slopes.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§5C,E, Exs. 5.8 and 5.13, pp. 50–51; §7F, Ex. 7.23, p. 73; hints pp. 191, 193. These exercises concern spherical curves and closed tangent indicatrices.
- Ricardo Uribe-Vargas, [*On vertices, focal curvatures and differential geometry of space curves*](https://doi.org/10.1007/s00574-005-0040-4), Bull. Braz. Math. Soc. 36 (2005), 285–307; [open author version](https://arxiv.org/pdf/math/0504132), §1, Cor. 1 and Ex. 4, p. 7 (sphere criterion away from torsion zeros; circular-helix counterexample to constant osculating radius).
- Luiz C. B. da Silva, [*Characterization of spherical and plane curves using rotation minimizing frames*](https://doi.org/10.5269/bspm.49075), Bol. Soc. Paran. Mat. (3) 41 (2023), 1–6: §2, p. 2 (Frenet sign), and §3, Eq. (3.1) and footnote 2, p. 2 (centre, radius and contact condition); [open version, arXiv v5](https://arxiv.org/pdf/1706.01577v5), with the same numbering on pp. 2–3.
- Mohammad Ghomi, *Tangent lines, inflections, and vertices of closed curves*, [Duke Math. J. 162 (2013), 2691–2730](https://doi.org/10.1215/00127094-2381038); [open author version, v4](https://arxiv.org/pdf/1201.1515v4), §1, pp. 2–3, Th. 1.1, inequality (2), and Th. 1.2, inequality (4), with the locally injective parametrisation in §2.1, p. 5. The closed-curve and spherical inequalities are stated there in terms of concordant tangent pairs and repeated points, respectively.
