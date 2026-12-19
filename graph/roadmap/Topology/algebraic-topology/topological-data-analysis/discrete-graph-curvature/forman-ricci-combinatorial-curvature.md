# Forman–Ricci combinatorial curvature of graphs

Forman's combinatorial Ricci curvature assigns to every edge of a weighted simple graph a local degree- and weight-based curvature $F(e)$, specializing for unit weights to $F(e) = 4 - \deg(u) - \deg(v)$ and with triangle $2$-cells to the augmented Forman–Ricci curvature $F^{\#}(e) = 4 - \deg(u) - \deg(v) + 3\,\#(e)$.

Let $G = (V, E, w)$ be a finite simple graph equipped with strictly positive vertex weights $w_v > 0$ ($v \in V$) and edge weights $w_e > 0$ ($e \in E$). Writing $e_u \sim u$ for an edge incident to $u$, the *Forman–Ricci curvature* of an edge $e = \{u, v\} \in E$ (with no $2$-cells) is

$$F(e) = w_e\left(\frac{w_u}{w_e} + \frac{w_v}{w_e} - \sum_{e_u \sim u,\, e_u \ne e} \frac{w_u}{\sqrt{w_e w_{e_u}}} - \sum_{e_v \sim v,\, e_v \ne e} \frac{w_v}{\sqrt{w_e w_{e_v}}}\right).$$

**Unweighted and triangle-augmented specializations.** For unit weights ($w_v = w_e = 1$), the formula reduces to $F(e) = 4 - \deg(u) - \deg(v)$. Including all triangles as unit-weight $2$-cells gives the *augmented Forman–Ricci curvature*

$$F^{\#}(e) = 4 - \deg(u) - \deg(v) + 3\,\#(e),$$

where $\#(e) = |N(u) \cap N(v)|$ is the number of triangles containing $e$ (Samal et al., 2018, Theory section, Equations (7), (8), and (10)).

## Depends on

- [Weighted Laplacian of a multigraph](../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)

## Proof depends on

None.

## Sources

- R. Forman, [Bochner's method for cell complexes and combinatorial Ricci curvature](https://doi.org/10.1007/s00454-002-0743-x), *Discrete & Computational Geometry* 29 (2003), 323–374, §3.
- R. P. Sreejith, K. Mohanraj, J. Jost, E. Saucan, and A. Samal, [Forman curvature for complex networks](https://doi.org/10.1088/1742-5468/2016/06/063206), *Journal of Statistical Mechanics: Theory and Experiment* 2016 (2016), 063206, §2 (Equation (1) in arXiv:1603.00386v1).
- A. Samal, R. P. Sreejith, J. Gu, S. Liu, E. Saucan, and J. Jost, [Comparative analysis of two discretizations of Ricci curvature for complex networks](https://doi.org/10.1038/s41598-018-27001-3), *Scientific Reports* 8 (2018), 8650, Theory section, Equations (7), (8), and (10).
