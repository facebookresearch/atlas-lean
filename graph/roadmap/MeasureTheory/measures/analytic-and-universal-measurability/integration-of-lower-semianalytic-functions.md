# Integrating a lower semianalytic function against a stochastic kernel

Let $X$ and $Y$ be Polish spaces, let $f : X \times Y \to [-\infty, \infty]$ be [lower semianalytic](../semianalytic-functions/lower-semianalytic-functions.md), and let $q(dy \mid x)$ be a Borel-measurable [stochastic kernel](universally-measurable-stochastic-kernels.md) on $Y$ given $X$. Then the function $\lambda : X \to [-\infty, \infty]$,

$$\lambda(x) = \int f(x, y) \, q(dy \mid x),$$

is lower semianalytic, where each integral is taken through the completion of $q(\cdot \mid x)$ with the convention $\int f = \int f^+ - \int f^-$ and $\infty - \infty = \infty$.

## Depends on

- [Lower semianalytic functions](../semianalytic-functions/lower-semianalytic-functions.md)
- [Universally measurable stochastic kernels](universally-measurable-stochastic-kernels.md)
- [Analytic sets are universally measurable](analytic-sets-are-universally-measurable.md)

## Proof depends on

- [Projection theorem for semianalytic functions](projection-theorem-for-semianalytic-functions.md)
- [Borel images and preimages of analytic sets](borel-images-and-preimages-of-analytic-sets.md)
- [Analyticity of measure superlevel sets of analytic sets](analyticity-of-measure-superlevel-sets.md)
- [Closure properties of lower semianalytic functions](closure-properties-of-lower-semianalytic-functions.md)
- [Lower semianalyticity of the integral functional of a sign-definite lower semianalytic function](lower-semianalyticity-of-integral-functional.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Expansion

The proof first treats $f \ge 0$, approximating $f$ from below by $f_n = \min\{n, f\}$ and those by lower semianalytic functions taking finitely many values, whose integrals are expressed through the measures of analytic sets $\{p : p(A) \ge c\}$; it then splits a general $f$ into positive and negative parts.

- Prove that for a Borel-measurable stochastic kernel $q(dy \mid x)$ on $Y$ given $X$, the map $x \mapsto \delta_x \otimes q(dy \mid x)$ from $X$ to $\mathcal P(X \times Y)$ is [Borel-measurable](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) (Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181, using Corollary 7.21.1 and Lemma 7.12).
- Prove that for a lower semianalytic function $f : X \times Y \to [-\infty, \infty]$ with $f \ge 0$ or $f \le 0$ and every $x \in X$, $\int f(x, y)\, q(dy \mid x) = \int_{X \times Y} f \, d\bigl(\delta_x \otimes q(dy \mid x)\bigr)$, both integrals taken through completions (stated without proof in Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, pp. 180–181).
- Prove that for a lower semianalytic function $f : X \times Y \to [-\infty, \infty]$, both $f^+$ and $-f^-$ are lower semianalytic (stated without proof in Bertsekas and Shreve, 1978, Section 7.7, proof of Proposition 7.48, p. 181).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, Proposition 7.48 and its proof (book pp. 180–181), with the integral convention of Section 7.7 (book p. 173). The source states this for Borel spaces; this page states it for Polish spaces.
