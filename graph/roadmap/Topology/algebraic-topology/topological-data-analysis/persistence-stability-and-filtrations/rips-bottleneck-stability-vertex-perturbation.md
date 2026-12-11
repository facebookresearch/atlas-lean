# Vietoris–Rips bottleneck stability under bounded vertex perturbations

Perturbing each point of a finite indexed sample $(x_1, \dots, x_n)$ in a metric space $(Z, d)$ by at most $\varepsilon \ge 0$ changes every pairwise distance by at most $2\varepsilon$, bounds the Gromov–Hausdorff distance by $\varepsilon$, and shifts every Vietoris–Rips persistence diagram by at most $2\varepsilon$ in bottleneck distance.

Let $(Z, d)$ be a metric space, let $x_1, \dots, x_n \in Z$ and $x'_1, \dots, x'_n \in Z$ ($n \ge 1$) satisfy $d(x_i, x'_i) \le \varepsilon$ for every $i \in \{1, \dots, n\}$ and some $\varepsilon \ge 0$, and put $X = \{x_1, \dots, x_n\}$ and $X' = \{x'_1, \dots, x'_n\}$. By two applications of the triangle inequality, for all $i, j \in \{1, \dots, n\}$,

$$\bigl|d(x_i, x_j) - d(x'_i, x'_j)\bigr| \le d(x_i, x'_i) + d(x_j, x'_j) \le 2\varepsilon.$$

Hence the relation $R = \{(x_i, x'_i) : 1 \le i \le n\} \subseteq X \times X'$ is a correspondence between $X$ and $X'$ (even if distinct indices collide in $X$ or $X'$) with distortion $\operatorname{dis}(R) \le 2\varepsilon$, so $d_{\mathrm{GH}}(X, X') \le \varepsilon$ by the [correspondence characterization of Gromov–Hausdorff distance](gromov-hausdorff-correspondence-characterization.md). Applying [Gromov–Hausdorff bottleneck stability](gromov-hausdorff-bottleneck-stability.md), for every degree $k \ge 0$ and coefficient field $\mathbb{F}$,

$$d_B\bigl(\mathrm{Dgm}_k(\mathrm{VR}(X)), \mathrm{Dgm}_k(\mathrm{VR}(X'))\bigr) \le 2\, d_{\mathrm{GH}}(X, X') \le 2\varepsilon.$$

## Depends on

- [Vietoris–Rips complex](../simplicial-complexes-from-point-clouds/rips-complex.md)
- [Correspondence characterization of Gromov–Hausdorff distance](gromov-hausdorff-correspondence-characterization.md)
- [Gromov–Hausdorff bottleneck stability of Vietoris–Rips and Čech persistence](gromov-hausdorff-bottleneck-stability.md)

## Proof depends on

- [The Vietoris–Rips complex is a filtration](../simplicial-complexes-from-point-clouds/rips-complex-mono.md)
- [Correspondence characterization of Gromov–Hausdorff distance](gromov-hausdorff-correspondence-characterization.md)
- [Gromov–Hausdorff bottleneck stability of Vietoris–Rips and Čech persistence](gromov-hausdorff-bottleneck-stability.md)

## Sources

- F. Chazal, V. de Silva, and S. Oudot, [Persistence stability for geometric complexes](https://doi.org/10.1007/s10711-013-9937-z), *Geometriae Dedicata* 173 (2014), 193–214, Theorem 5.2 (p. 207).
- H. Edelsbrunner and J. L. Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010, Chapter VIII, §VIII.2.
