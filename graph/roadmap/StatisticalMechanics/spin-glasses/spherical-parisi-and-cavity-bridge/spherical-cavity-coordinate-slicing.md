# Slicing spherical measure into cavity coordinates

For each positive integer $n$, let $\lambda_n$ be normalized surface measure on $S_n=\{x\in\mathbb R^n:\|x\|=\sqrt n\}$, uniform on $\{-1,1\}$ for $n=1$. Fix positive integers $M,N$. For $1\le j\le M$ set $d_j=M+N+1-j$ and put

$$
A_{M,N}=\prod_{j=1}^M[-\sqrt{d_j},\sqrt{d_j}],\qquad
a_\ell(\varepsilon)=\prod_{j=1}^{\ell-1}\left(\frac{d_j-\varepsilon_j^2}{d_j-1}\right)^{1/2}
\quad (1\le\ell\le M+1),
$$

with $a_1=1$. On the interior of $A_{M,N}$ let

$$
F_{M,N}(\varepsilon)=b_{M,N}\prod_{j=1}^M\left(1-\frac{\varepsilon_j^2}{d_j}\right)^{(d_j-3)/2},
$$

where $b_{M,N}$ normalizes the Lebesgue integral to one. Set the density to zero elsewhere, including the boundary where the last factor can be singular for $N=1$.

**Chen, Lemma 2.4, (2.13), stated without proof.** For every nonnegative measurable function $f$ on $S_{M+N}$,

$$
\begin{aligned}
\int_{S_{M+N}}f(\rho)\,d\lambda_{M+N}(\rho)
&=\int_{A_{M,N}}F_{M,N}(\varepsilon)\int_{S_N}
 f\bigl(a_{M+1}(\varepsilon)\sigma,\varepsilon_1 a_1(\varepsilon),\ldots,\varepsilon_M a_M(\varepsilon)\bigr)
 \,d\lambda_N(\sigma)\,d\varepsilon.
\end{aligned}
$$

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): measurability for the Borel sets of the sphere.
- [Surface measure of the unit sphere as a cone measure](../../../MeasureTheory/haar-measure/surface-measure-of-the-unit-sphere-as-a-cone-measure.md): surface measure in dimensions $n\ge 2$.

## Proof depends on

- [Slicing spherical measure along one coordinate](../../../MeasureTheory/haar-measure/slicing-spherical-measure-along-one-coordinate.md): the joint law of a single coordinate and the direction of the remaining coordinates.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Changing variables for a nonnegative integrand](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/the-jacobian-change-of-variables-formula/changing-variables-for-a-nonnegative-integrand.md)

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, Lemma 2.4, (2.13).
