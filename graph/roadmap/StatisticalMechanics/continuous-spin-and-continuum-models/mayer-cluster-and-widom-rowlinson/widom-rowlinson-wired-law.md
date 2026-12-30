# Poisson exterior and wired point configurations

Fix $R,z>0$ and a bounded box $\Lambda\subset\mathbb R^2$. For both laws
below first sample a Poisson process $Y_{\mathrm{out}}$ of intensity $z$ per
unit area on $\Lambda^c$.

**Coloured law.** The law $G_\Lambda^A$ puts species $A$ at every exterior
point, no $B$ outside, and uses the Widom–Rowlinson kernel
$G_\Lambda(\cdot\mid(Y_{\mathrm{out}},\varnothing))$ inside.

**Wired law.** The law $\chi_\Lambda$ is a law on uncoloured point sets
$Y=Y_{\mathrm{in}}\cup Y_{\mathrm{out}}$. Join distinct points at distance
strictly less than $R$ and also join every pair of exterior points. Let $k(Y)$
count the connected components of this graph, including the exterior component.
Conditional on $Y_{\mathrm{out}}$ the density for $Y_{\mathrm{in}}$ relative to
the Poisson law $\Pi^z_\Lambda$ of intensity $z$ in $\Lambda$ is

$$
\frac{2^{k(Y)}}{\displaystyle\int 2^{k(W\cup Y_{\mathrm{out}})}\,\Pi^z_\Lambda(dW)}.
$$

In particular the normalization is conditional: it does not reweight the
exterior Poisson sample. For a box $D\subseteq\Lambda$ write $M_\Lambda(D)$
for the number of points in $Y\cap D$ connected by a path to $Y_{\mathrm{out}}$.

## Depends on

- [Widom–Rowlinson Gibbs measures](widom-rowlinson-gibbs-measures.md): the conditional kernel.
- [Poisson random measure with σ-finite intensity](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md): exterior points.
- [Finite Poisson point process](../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md): interior reference law.

## Sources

- H.-O. Georgii, [*Phase transition and percolation in Gibbsian particle models*](https://arxiv.org/pdf/math/9910005v1), survey (1999), §4.1, pp. 15–16, (18)–(20), with $1-e^{-J(x)}=\mathbf 1_{\{\|x\|_2<R\}}$.
