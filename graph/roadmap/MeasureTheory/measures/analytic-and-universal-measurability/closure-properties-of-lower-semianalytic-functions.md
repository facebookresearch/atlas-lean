# Closure properties of lower semianalytic functions

Let $X$ and $Y$ be Polish spaces and let $D \subseteq X$ be an [analytic set](analytic-set.md).

1. A function $f : D \to [-\infty, \infty]$ is [lower semianalytic](semianalytic-functions.md) if and only if $\{x \in D : f(x) \le c\}$ is analytic for every $c \in \mathbb R$, and equivalently if and only if $\{x \in D : f(x) < c\}$ is analytic for every $c \in [-\infty, \infty]$, and if and only if $\{x \in D : f(x) \le c\}$ is analytic for every $c \in [-\infty, \infty]$.
2. If $(f_n)_{n=1}^{\infty}$ is a sequence of lower semianalytic functions $f_n : D \to [-\infty, \infty]$, then $\inf_n f_n$, $\sup_n f_n$, $\liminf_{n \to \infty} f_n$, and $\limsup_{n \to \infty} f_n$ are lower semianalytic.
3. If $g : X \to Y$ is Borel-measurable and $f : g(X) \to [-\infty, \infty]$ is lower semianalytic, then $f \circ g : X \to [-\infty, \infty]$ is lower semianalytic.
4. If $f, g : D \to [-\infty, \infty]$ are lower semianalytic, then $f + g$ (with $\infty - \infty = \infty$) is lower semianalytic; if in addition $g \ge 0$ is Borel-measurable or $f \ge 0$ and $g \ge 0$, then $fg$ (with $0 \cdot (\pm \infty) = 0$) is lower semianalytic.

## Depends on

- [Analytic sets](analytic-set.md)
- [Lower and upper semianalytic functions](semianalytic-functions.md)

## Proof depends on

- [Borel images and preimages of analytic sets](borel-images-and-preimages-of-analytic-sets.md)

## Expansion

- Prove that countable unions and countable intersections of analytic subsets of a Polish space are analytic (Bertsekas and Shreve, 1978, Section 7.6.1, Corollary 7.35.2, p. 160).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/SOC_1978.pdf> (PDF SHA-256 `e9b792a9e70d769073cb7ae9be5867df1ae0562c9c4fbde218e15e11977d202c`): Section 7.7, Lemma 7.30(1)–(4), Equations (101)–(102), pp. 177–179.
