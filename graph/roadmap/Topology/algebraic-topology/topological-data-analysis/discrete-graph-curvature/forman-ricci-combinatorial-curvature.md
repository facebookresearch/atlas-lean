# Forman–Ricci combinatorial curvature of cell complexes and graphs

Forman's combinatorial Ricci curvature arises from a discrete Bochner–Weitzenböck decomposition of the combinatorial Hodge Laplacian on a weighted CW complex, specializing on an unweighted graph to $F(e) = 4 - \deg(u) - \deg(v)$ and with triangle $2$-cells to the augmented Forman curvature $F^{\#}(e) = 4 - \deg(u) - \deg(v) + 3\,\#(e)$.

Let $K$ be a regular finite CW cell complex equipped with strictly positive cell weights $w(\alpha) > 0$ for every cell $\alpha \in K$. For a $p$-cell $\alpha$, write $\beta > \alpha$ if $\alpha$ is a codimension-$1$ face of $\beta$ ($\dim \beta = p + 1$), $\gamma < \alpha$ if $\gamma$ is a codimension-$1$ face of $\alpha$ ($\dim \gamma = p - 1$), and say two $p$-cells $\alpha, \tilde{\alpha}$ are *parallel neighbors* ($\alpha \parallel \tilde{\alpha}$) if they share either a common $(p+1)$-coface or a common $(p-1)$-face, but not both. Forman's *combinatorial Ricci curvature* $\mathcal{F}_p(\alpha)$ of a $p$-cell $\alpha$ is

$$\mathcal{F}_p(\alpha) = w(\alpha)\left[\sum_{\beta > \alpha} \frac{w(\alpha)}{w(\beta)} + \sum_{\gamma < \alpha} \frac{w(\gamma)}{w(\alpha)} - \sum_{\tilde{\alpha} \parallel \alpha} \left|\sum_{\substack{\beta > \alpha \\ \beta > \tilde{\alpha}}} \frac{\sqrt{w(\alpha) w(\tilde{\alpha})}}{w(\beta)} - \sum_{\substack{\gamma < \alpha \\ \gamma < \tilde{\alpha}}} \frac{w(\gamma)}{\sqrt{w(\alpha) w(\tilde{\alpha})}}\right|\right].$$

**Graph specializations ($p = 1$).** On a weighted simple graph $G = (V, E, w)$ with positive vertex weights $w_v > 0$ and edge weights $w_e > 0$ and no $2$-cells, the formula for an edge $e = \{u, v\}$ reduces to

$$F(e) = w_e\left(\frac{w_u}{w_e} + \frac{w_v}{w_e} - \sum_{e_u \sim u,\, e_u \ne e} \frac{w_u}{\sqrt{w_e w_{e_u}}} - \sum_{e_v \sim v,\, e_v \ne e} \frac{w_v}{\sqrt{w_e w_{e_v}}}\right).$$

For unit weights ($w_v = w_e = 1$), $F(e) = 4 - \deg(u) - \deg(v)$. Including all triangles ($2$-cells of unit weight) removes each triangle's two parallel edges from the sum and adds $1$ for each triangle coface, giving the *augmented Forman–Ricci curvature* $F^{\#}(e) = 4 - \deg(u) - \deg(v) + 3\,\#(e)$, where $\#(e) = |N(u) \cap N(v)|$.

## Depends on

- [Weighted Laplacian of a multigraph](../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)

## Proof depends on

- [Weighted Laplacian of a multigraph](../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)

## Sources

- R. Forman, [Bochner's method for cell complexes and combinatorial Ricci curvature](https://doi.org/10.1007/s00454-002-0743-x), *Discrete & Computational Geometry* 29 (2003), 323–374, Theorem 2.6 and §3 (pp. 331–339).
- R. P. Sreejith, K. Mohanraj, J. Jost, E. Saucan, and A. Samal, [Forman curvature for complex networks](https://doi.org/10.1088/1742-5468/2016/06/063206), *Journal of Statistical Mechanics: Theory and Experiment* 2016 (2016), 063206, Equation (5).
- A. Samal, R. P. Sreejith, J. Gu, S. Liu, E. Saucan, and J. Jost, [Comparative analysis of two discretizations of Ricci curvature for complex networks](https://doi.org/10.1038/s41598-018-27001-3), *Scientific Reports* 8 (2018), 8650, Theory section, Equations (7), (8), and (10).
