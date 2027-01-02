# Projection theorem for semianalytic functions

Let $X$ and $Y$ be Polish spaces, let $D \subseteq X \times Y$ be [analytic](analytic-set.md), and let $f : D \to [-\infty, \infty]$ be [lower semianalytic](../semianalytic-functions/lower-semianalytic-functions.md). For $x$ in the projection $\mathrm{proj}_X(D)$ let $D_x = \{y : (x, y) \in D\}$. Then the function $f^* : \mathrm{proj}_X(D) \to [-\infty, \infty]$,

$$f^*(x) = \inf_{y \in D_x} f(x, y),$$

is lower semianalytic.

## Depends on

- [Analytic sets](analytic-set.md)
- [Lower semianalytic functions](../semianalytic-functions/lower-semianalytic-functions.md)

## Proof depends on

- [Borel images and preimages of analytic sets](borel-images-and-preimages-of-analytic-sets.md)

## Proof

Fix $c \in \mathbb R$. For $x \in \mathrm{proj}_X(D)$, $f^*(x) < c$ holds exactly when $f(x, y) < c$ for some $y \in D_x$, so

$$\{x \in \mathrm{proj}_X(D) : f^*(x) < c\} = \mathrm{proj}_X\bigl(\{(x, y) \in D : f(x, y) < c\}\bigr).$$

The set $\{(x, y) \in D : f(x, y) < c\}$ is analytic because $f$ is lower semianalytic, and the projection $X \times Y \to X$ is continuous, hence Borel-measurable, so its image is analytic by the page on Borel images. The same argument with $D$ in place of $\{f < c\}$ shows that the domain $\mathrm{proj}_X(D)$ of $f^*$ is analytic.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, Proposition 7.47, first part, and its proof (book pp. 179–180). The source states this for Borel spaces; this page states it for Polish spaces. The source also proves a converse, which this page does not state.
