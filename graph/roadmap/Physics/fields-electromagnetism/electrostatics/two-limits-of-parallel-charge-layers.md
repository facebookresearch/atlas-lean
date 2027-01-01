# Transporting charge or copying density in a double-layer limit

Let $\Sigma$ be the smooth compact boundary of a bounded open set in $\mathbb R^3$, with outward unit normal $n$, surface area $dS$, and continuous density $g\colon\Sigma\to\mathbb R$. Write $H(y)=\operatorname{tr}(dn_y|_{T_y\Sigma})$. This is the negative of the trace of the shape operator $S=-dn$, with no division by two.

For small $\varepsilon>0$, let $F_\varepsilon(y)=y+\varepsilon n(y)$, let $\Sigma_\varepsilon=F_\varepsilon(\Sigma)$ and let $J_\varepsilon$ be the positive area factor of $F_\varepsilon$. Use $K(x,y)=1/(4\pi|x-y|)$, the fundamental solution for $-\Delta$. A surface charge contributes the integral of $K$ against that charge in the second variable.

Put density $-g/\varepsilon$ on $\Sigma$. Write $U_{b,\varepsilon}$ for the combined potential off both surfaces, with the outer density at $F_\varepsilon(y)$ given by

- $g(y)/(\varepsilon J_\varepsilon(y))$ for $b=0$ (transporting charge),
- $g(y)/\varepsilon$ for $b=1$ (copying density).

For $x\notin\Sigma$ put

$$
\begin{aligned}
D_g(x)&=\int_\Sigma g(y)n(y)\cdot\nabla_y K(x,y)\,dS(y),\\
S_{Hg}(x)&=\int_\Sigma K(x,y)H(y)g(y)\,dS(y).
\end{aligned}
$$

As $\varepsilon$ decreases to zero, transporting charge gives the limit $D_g(x)$. Copying density gives $D_g(x)+S_{Hg}(x)$.

For every compact $E\subset\mathbb R^3\setminus\Sigma$ and integer $k\ge0$, both errors are $O(\varepsilon)$ in $C^k$ on $E$. Explicitly, there are $C\ge0$ and $\delta>0$ such that for $0<\varepsilon<\delta$ the outer surface misses $E$ and

$$
\left|\partial_x^\alpha\bigl(U_{b,\varepsilon}-D_g-bS_{Hg}\bigr)(x)\right|
\le C\varepsilon
$$

for $b\in\{0,1\}$, $x\in E$ and every triple $\alpha$ of nonnegative coordinate derivative orders with sum at most $k$. No boundary trace is asserted.

## Depends on

- [Pulling back charge from a parallel surface](charge-pullback-on-a-parallel-surface.md)
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [How a changing tangent space determines the shape operator](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/normal-derivative.md)

## Proof depends on

- [Uniform Taylor bound for a displaced Coulomb source](uniform-taylor-bound-for-a-displaced-coulomb-source.md)
- [Differentiating Coulomb layers away from the surface](differentiation-of-coulomb-layers-off-the-surface.md)

## Expansion

Check the surface substitution in each convention and the resulting power of $J_\varepsilon$. Verify that the uniform Taylor remainder still gives the stated bound after division by $\varepsilon$, differentiation under the integral, and integration against a possibly signed density.

## Related topics

- [A constant double layer vanishes outside the region](constant-double-layer-in-the-exterior.md)
- [Exterior limits for a pair of charged spheres](exterior-limits-of-two-charged-spheres.md), where the two limits differ
- [Potential and field of an electric dipole](electric-dipole-potential.md), for the sign convention when the positive charge is displaced along the dipole direction

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=264), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2, (7.2.9), Definition 7.2.2 and Remark 7.2.2, printed p. 254, for the single and double layers and the idea of a pair of parallel charge layers. The main result is derived here.
