# Strongly connected and quasi-isometric blueprints

A blueprint is strongly connected when every model graph is, and two strongly connected blueprints are quasi-isometric when every model graph of one is quasi-isometric to every model graph of the other, for the distance along directed paths.

**Quasi-metrics.** A *quasi-metric* on a set $X$ is a map $\rho\colon X \times X \to \mathbb{R}_{\ge 0}$ that satisfies the axioms of a metric except symmetry, so $\rho(x, y)$ is the distance from $x$ to $y$. A directed graph $(V, E)$ is *strongly connected* if there is a directed path from each vertex to each other vertex; then

$$
\rho(x, y) = \min\{ n \in \mathbb{N} : \text{there are } v_0 = x, v_1, \dots, v_n = y \text{ with } (v_i, v_{i+1}) \in E \text{ for all } i < n \}
$$

is a quasi-metric on $V$, its *path quasi-metric*.

**Quasi-isometries.** A map $f\colon X \to Y$ between quasi-metric spaces $(X, \rho_X)$ and $(Y, \rho_Y)$ is a *quasi-isometry* if there are constants $C, D \ge 0$ and $\lambda \ge 1$ such that

1. $f$ is a *quasi-isometric embedding*: $\frac{1}{\lambda}\rho_X(x, y) - C \le \rho_Y(f(x), f(y)) \le \lambda \rho_X(x, y) + C$ for all $x, y \in X$;
2. $f$ is *relatively dense*: for every $z \in Y$ there is $x \in X$ with $\max\{\rho_Y(z, f(x)), \rho_Y(f(x), z)\} \le D$.

The space $X$ is *quasi-isometric to* $Y$ if there is a quasi-isometry $X \to Y$.

**Blueprints.** A [blueprint](blueprints-and-their-models.md) $\Gamma$ is *strongly connected* if the model graph $G(\Gamma, \varphi)$ of every model $\varphi \in \mathcal{M}(\Gamma)$ is strongly connected; its model graphs then carry their path quasi-metrics. Two strongly connected blueprints $\Gamma_1$ and $\Gamma_2$ are *quasi-isometric* if $G(\Gamma_1, \varphi_1)$ is quasi-isometric to $G(\Gamma_2, \varphi_2)$ for all models $\varphi_1 \in \mathcal{M}(\Gamma_1)$ and $\varphi_2 \in \mathcal{M}(\Gamma_2)$.

## Depends on

- [Blueprints, their models and model graphs](blueprints-and-their-models.md)

## Proof depends on

None.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Section 4.1 (Quasi-metrics and quasi-isometries), the path quasi-metric of Example 4.1, strongly connected blueprints, quasi-isometries of quasi-metric spaces and Definition 4.3.
