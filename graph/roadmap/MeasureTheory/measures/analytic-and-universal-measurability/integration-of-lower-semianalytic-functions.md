# Integrating a lower semianalytic function against a stochastic kernel

Let $X$ and $Y$ be Polish spaces, let $f : X \times Y \to [-\infty, \infty]$ be [lower semianalytic](semianalytic-functions.md), and let $q(dy \mid x)$ be a Borel-measurable [stochastic kernel](universally-measurable-stochastic-kernels.md) on $Y$ given $X$. Then the function $\lambda : X \to [-\infty, \infty]$,

$$\lambda(x) = \int f(x, y) \, q(dy \mid x),$$

is lower semianalytic, where each integral is taken through the completion of $q(\cdot \mid x)$ with the convention $\int f = \int f^+ - \int f^-$ and $\infty - \infty = \infty$.

## Depends on

- [Lower and upper semianalytic functions](semianalytic-functions.md)
- [Universally measurable stochastic kernels](universally-measurable-stochastic-kernels.md)

## Proof depends on

- [Projection theorem for semianalytic functions](projection-theorem-for-semianalytic-functions.md)
- [Analytic sets are universally measurable](analytic-sets-are-universally-measurable.md)
- [Borel images and preimages of analytic sets](borel-images-and-preimages-of-analytic-sets.md)
- [Analyticity of measure superlevel sets of analytic sets](analyticity-of-measure-superlevel-sets.md)
- [Closure properties of lower semianalytic functions](closure-properties-of-lower-semianalytic-functions.md)
- [Lower semianalyticity of the integral functional on probability measures](lower-semianalyticity-of-integral-functional.md)

## Expansion

- Prove that for a Borel-measurable stochastic kernel $q(dy \mid x)$ on $Y$ given $X$, the map $x \mapsto q(dy \mid x) \otimes \delta_x$ from $X$ to $\mathcal P(X \times Y)$ is Borel-measurable (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that for a lower semianalytic function $f : X \times Y \to [-\infty, \infty]$, both $f^+$ and $-f^-$ are lower semianalytic (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).
- Prove that $\int f(x, y)\, q(dy \mid x) = \int f^+(x, y)\, q(dy \mid x) + \int (-f^-(x, y))\, q(dy \mid x)$ under the convention $\infty - \infty = \infty$ (Bertsekas and Shreve, 1978, Section 7.7, p. 173).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, Proposition 7.48 and its proof (book pp. 180–181), with the integral convention of Section 7.7 (book p. 173). The source states this for Borel spaces; this page states it for Polish spaces.
