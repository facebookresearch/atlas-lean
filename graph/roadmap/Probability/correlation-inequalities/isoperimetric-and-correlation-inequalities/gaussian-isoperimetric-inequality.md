# Gaussian isoperimetric inequality

Among all sets of given Gaussian measure, half-spaces have the smallest Gaussian measure of their r-enlargements, for every r: the Gaussian isoperimetric inequality of Borell and of Sudakov and Tsirelson.

**Theorem (Borell; Sudakov and Tsirelson).** Let $\gamma_n$ be the standard Gaussian measure on $\mathbb{R}^n$, extended to its completion, $\Phi$ the standard normal distribution function and $B$ the closed Euclidean unit ball. For every Borel set $A\subset\mathbb{R}^n$ with $\gamma_n(A)=\Phi(a)$, $a\in[-\infty,\infty]$, and every $r\ge0$, the Minkowski sum $A+rB$ is analytic, hence measurable for the completion, and

$$
\gamma_n(A+rB)\ge\Phi(a+r),
$$

with equality when $A$ is a half-space $\{x:\langle x,u\rangle\le a\}$, $|u|=1$. Equivalently, the Gaussian boundary measure satisfies $\gamma_n^+(A)=\liminf_{r\downarrow0}(\gamma_n(A+rB)-\gamma_n(A))/r\ge\varphi(\Phi^{-1}(\gamma_n(A)))$, where $\varphi=\Phi'$. Consequently every $1$-Lipschitz $f:\mathbb{R}^n\to\mathbb{R}$ with median $M$ satisfies

$$
\gamma_n\big(f>M+r\big)\le1-\Phi(r)\qquad\text{for all }r\ge0 .
$$

## Expansion

One route is Poincaré's limit: the uniform measure on the sphere of radius $\sqrt N$ in $\mathbb{R}^N$ projects to $\gamma_n$ as $N\to\infty$, and Lévy's spherical isoperimetric inequality (caps are extremal) passes to the limit, caps becoming half-spaces. Alternatively Ehrhard symmetrization, or Bobkov's functional inequality on the two-point space combined with the central limit theorem, gives the result. For the Lipschitz consequence apply the inequality to $A=\{f\le M\}$, which has $\gamma_n(A)\ge1/2$ and $A+rB\subset\{f\le M+r\}$. Pages needed: Poincaré's limit of spherical measures and Lévy's isoperimetric inequality on the sphere.

## Depends on

- [Gaussian surface area](../../high-dimensional-probability/gaussian-surface-area-of-ellipsoids/gaussian-surface-area.md)

## Proof depends on

- [Gaussian surface area](../../high-dimensional-probability/gaussian-surface-area-of-ellipsoids/gaussian-surface-area.md)
- [Standard Gaussian measure via its density](../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)

## Sources

- C. Borell, The Brunn-Minkowski inequality in Gauss space, Inventiones Mathematicae 30 (1975), 207-216, main theorem, <https://doi.org/10.1007/BF01425510>
- V. N. Sudakov and B. S. Tsirel'son, Extremal properties of half-spaces for spherically invariant measures, Journal of Soviet Mathematics 9 (1978), 9-18, main theorem, <https://doi.org/10.1007/BF01086099>
