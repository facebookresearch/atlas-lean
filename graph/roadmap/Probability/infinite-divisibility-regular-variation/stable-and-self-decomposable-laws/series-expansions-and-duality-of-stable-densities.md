# Series expansions and duality of stable densities

Nondegenerate stable laws have smooth densities; in Zolotarev's unit-scale parameterization strictly stable densities are convergent series, at infinity for index below one and everywhere for index above one, linked by duality between alpha and 1/alpha.

**Theorem.** Every nondegenerate stable distribution on $\mathbb{R}$ is absolutely continuous with an infinitely differentiable density. For $\alpha\in(0,2]$, $\alpha\ne1$, and $\rho$ in the admissible range ($\rho\in[0,1]$ if $\alpha<1$; $\rho\in[1-1/\alpha,1/\alpha]$ if $1<\alpha\le2$), let $p(\cdot;\alpha,\rho)$ be the density of the strictly stable law with characteristic function

$$
\int e^{itx}p(x;\alpha,\rho)\,dx=\exp\Big(-|t|^\alpha e^{i\pi\alpha(1/2-\rho)\operatorname{sgn}(t)}\Big),
$$

for which $\rho=P(X>0)$. Then, for $x>0$:

1. if $0<\alpha<1$, $\displaystyle p(x;\alpha,\rho)=\frac{1}{\pi}\sum_{k=1}^{\infty}\frac{(-1)^{k+1}}{k!}\,\Gamma(k\alpha+1)\sin(k\pi\rho\alpha)\,x^{-k\alpha-1}$;
2. if $1<\alpha\le2$, $\displaystyle p(x;\alpha,\rho)=\frac{1}{\pi}\sum_{k=1}^{\infty}\frac{(-1)^{k+1}}{k!}\,\Gamma\Big(\frac k\alpha+1\Big)\sin(k\pi\rho)\,x^{k-1}$, the series converging for all real $x$;
3. (Zolotarev's duality) if $1<\alpha\le2$, $p(x;\alpha,\rho)=x^{-1-\alpha}\,p\big(x^{-\alpha};1/\alpha,\alpha\rho\big)$.

For $x<0$ one uses $p(x;\alpha,\rho)=p(-x;\alpha,1-\rho)$, and a strictly stable law of scale $\sigma>0$ (characteristic function with $|t|^\alpha$ replaced by $\sigma^\alpha|t|^\alpha$) has density $\sigma^{-1}p(x/\sigma;\alpha,\rho)$.

## Expansion

Absolute continuity and smoothness follow because $|\phi(t)|=e^{-c|t|^\alpha}$ is integrable against every power of $t$. The series come from Fourier inversion along rotated rays, expanding the characteristic exponential for $\alpha<1$ and the Fourier phase for $\alpha>1$ and integrating termwise with Gamma integrals; convergence at infinity for $\alpha<1$ and everywhere for $\alpha>1$ follows from Stirling's formula. Duality follows by comparing the two series termwise (with $\alpha'=1/\alpha$, $\rho'\alpha'=\rho$), and the case $\alpha=2$, $\rho=1/2$ of item 2 returns the $N(0,2)$ density. Pages needed: Fourier inversion for integrable characteristic functions and termwise Gamma-integral evaluation.

## Depends on

- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [Characteristic function of a measure](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Proof depends on

- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [Characteristic function of a measure](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Inversion formula for characteristic functions](../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md)

## Sources

- V. M. Zolotarev, One-Dimensional Stable Distributions, Translations of Mathematical Monographs 65, American Mathematical Society (1986), Chapter 2 (analytic properties, series expansions and duality), <https://doi.org/10.1090/mmono/065>
