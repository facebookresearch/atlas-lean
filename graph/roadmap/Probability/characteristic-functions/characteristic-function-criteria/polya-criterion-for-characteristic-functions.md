# Pólya's criterion for characteristic functions

Every even continuous function that equals one at zero, is convex on the positive half-line and tends to zero at infinity is the characteristic function of an absolutely continuous symmetric distribution.

**Theorem (Pólya's criterion).** Let $\phi:\mathbb{R}\to\mathbb{R}$ be continuous and even with $\phi(0)=1$, convex on $(0,\infty)$, and $\lim_{t\to\infty}\phi(t)=0$. Then there is a symmetric probability measure $\mu$ on $\mathbb{R}$, absolutely continuous with respect to Lebesgue measure, such that

$$
\phi(t)=\int_{\mathbb{R}}e^{itx}\,\mu(dx)\quad\text{for every }t\in\mathbb{R}.
$$

In particular $e^{-|t|^\alpha}$ for $0<\alpha\le1$ and $(1-|t|)^+$ are characteristic functions, and distinct probability measures can have characteristic functions that agree on a neighbourhood of $0$.

## Expansion

Convexity and the limit at infinity imply that $\phi$ is nonincreasing on $(0,\infty)$ with a right derivative $\phi'_+$ that is nondecreasing and nonpositive, so $\phi(t)=\int_{(0,\infty)}(1-|t|/s)^+\,s\,d\phi'_+(s)$ is a mixture of triangle functions with a probability mixing measure. Each triangle function $(1-|t|/s)^+$ is the characteristic function of the density $(1-\cos sx)/(\pi sx^2)$, so $\phi$ is the characteristic function of the corresponding mixture of densities. Pages needed: the triangle-function Fourier pair and the mixture representation of convex functions.

## Depends on

- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Proof depends on

- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Lévy's continuity theorem](../levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Sources

- R. Durrett, Probability: Theory and Examples, 5th ed., Cambridge Series in Statistical and Probabilistic Mathematics 49, Cambridge University Press (2019), Section 3.3 (Characteristic Functions), <https://doi.org/10.1017/9781108591034>
- A. Gut, Probability: A Graduate Course, 2nd ed., Springer Texts in Statistics, Springer (2013), Chapter 4 (Characteristic Functions), <https://doi.org/10.1007/978-1-4614-4708-5>
