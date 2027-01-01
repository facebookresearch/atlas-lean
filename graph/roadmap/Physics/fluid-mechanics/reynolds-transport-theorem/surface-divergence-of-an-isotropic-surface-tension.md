# Surface divergence of an isotropic surface tension

Let $d\ge1$, let $V\subseteq\mathbb R^d$ be open, and let $F:V\to\mathbb R$ be of class $C^2$ with $\nabla F\ne0$ on $V$. Through each point of $V$ passes one level set of $F$, with unit normal $n=\nabla F/|\nabla F|$. Let $P=\mathrm{Id}-n\otimes n$ be the orthogonal projection onto the hyperplane normal to $n$, where $\mathrm{Id}$ is the identity matrix. Write $\nabla_s=P\nabla$ for the tangential gradient, and

$$
(\operatorname{div}_s A)_i=\sum_{j=1}^d(\nabla_s)_jA_{ij}\qquad(i=1,\dots,d)
$$

for the row-wise surface divergence of a $C^1$ matrix field $A$ on $V$. Let $\kappa$ be the mean curvature of the level set with respect to $n$, that is, the sum of its principal curvatures:

$$
\kappa=\frac{\Delta F-D^2F(n,n)}{|\nabla F|}=\sum_{j=1}^d(\nabla_s)_jn_j .
$$

On a sphere of radius $R$ with outward normal it is $(d-1)/R$, which is positive for $d\ge2$ and zero for $d=1$. Then for every $C^1$ function $\gamma:V\to\mathbb R$, at every point of $V$,

$$
\operatorname{div}_s(\gamma P)=\nabla_s\gamma-\gamma\kappa n .
$$

So an isotropic tension $\gamma P$ in a surface exerts, per unit area, a tangential force $\nabla_s\gamma$ and a normal force $-\gamma\kappa n$.

## Depends on

- [Regularity on a domain](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Spatial gradient](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Surface divergence](../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/surface-divergence.md), applied to each row
- [Level-set curvature](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-mean-curvature.md)

## Proof depends on

- [Fréchet derivative of the norm at a nonzero point](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-fderiv-at-norm.md), for the derivative of $|\nabla F|$
- [Product rule in coordinates](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Differentiating sums](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md)

## Expansion

A good expansion states the identity at one point, for $F$ twice and $\gamma$ once differentiable there, and separates the formula for $\kappa$ as a tangential trace of the derivative of $n$ from the product rule for $\gamma P$.

## Sources

- Harishankar Manikantan and Todd M. Squires, [*Surfactant dynamics: hidden variables controlling fluid flows*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/surfactant-dynamics-hidden-variables-controlling-fluid-flows/7303EA9FF056B9B0D1EE12EE4D6D3A53), *J. Fluid Mech.* 892 (2020), P1, §3.1, (3.2)–(3.8), pp. P1-25–P1-26: orientation of the interface and surface momentum balance only.

The identity is derived here.
