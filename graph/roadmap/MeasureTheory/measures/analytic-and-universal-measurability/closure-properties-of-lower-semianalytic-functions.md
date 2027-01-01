# Closure properties of lower semianalytic functions

Let $X$ and $Y$ be Polish spaces and let $D \subseteq X$ be an [analytic set](analytic-set.md).

1. A function $f : D \to [-\infty, \infty]$ is [lower semianalytic](../semianalytic-functions/lower-semianalytic-functions.md) if and only if $\{x \in D : f(x) \le c\}$ is analytic for every $c \in \mathbb R$, and equivalently if and only if $\{x \in D : f(x) < c\}$ is analytic for every $c \in [-\infty, \infty]$, and if and only if $\{x \in D : f(x) \le c\}$ is analytic for every $c \in [-\infty, \infty]$.
2. Lower semianalyticity is preserved by pointwise countable infima, suprema, limits inferior and limits superior: for lower semianalytic $f_n : D \to [-\infty, \infty]$, $n \ge 1$, each of $\inf_n f_n$, $\sup_n f_n$, $\liminf_{n \to \infty} f_n$, $\limsup_{n \to \infty} f_n$ has this property.
3. Precomposing with a Borel map preserves lower semianalyticity: for a [Borel-measurable](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) $g : X \to Y$ and a lower semianalytic $f : g(X) \to [-\infty, \infty]$, the composite $f \circ g : X \to [-\infty, \infty]$ has this property.
4. For lower semianalytic $f, g : D \to [-\infty, \infty]$, the sum $f + g$, formed with $\infty - \infty = \infty$, is again lower semianalytic. The product $fg$, formed with $0 \cdot (\pm\infty) = 0$, is lower semianalytic when $g$ is moreover Borel-measurable and nonnegative, and also when both $f$ and $g$ are nonnegative.

## Depends on

- [Polish spaces](../../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [Analytic sets](analytic-set.md)
- [Lower semianalytic functions](../semianalytic-functions/lower-semianalytic-functions.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Countable unions of analytic sets are analytic](../../../Topology/descriptive-set-theory/countable-unions-of-analytic-sets.md)
- [Countable intersections of analytic sets are analytic](../../../Topology/descriptive-set-theory/countable-intersections-of-analytic-sets.md)
- [Measurable images of measurable sets are analytic](borel-images-of-borel-sets-are-analytic.md), for Borel subsets of $X$
- [Borel images and preimages of analytic sets](borel-images-and-preimages-of-analytic-sets.md)
- [Rational density in an Archimedean ordered field](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md)

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/SOC_1978.pdf> (PDF SHA-256 `e9b792a9e70d769073cb7ae9be5867df1ae0562c9c4fbde218e15e11977d202c`): Section 7.7, Lemma 7.30(1)–(4), Equations (101)–(102), pp. 177–179. (Bertsekas and Shreve define analytic sets by Suslin schemes of closed sets, Definition 7.16, p. 160; by Proposition 7.37, p. 164, and Proposition 7.35(d), p. 160, this agrees with the linked definition.)
