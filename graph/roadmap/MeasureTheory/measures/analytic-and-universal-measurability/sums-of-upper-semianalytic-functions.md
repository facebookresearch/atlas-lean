# Sums of upper semianalytic functions

Let $X$ be a Polish space and let $D \subseteq X$ be an [analytic set](analytic-set.md).

1. Every [Borel](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)-measurable $b : X \to \mathbb R$ is [upper semianalytic](../semianalytic-functions/upper-semianalytic-functions.md).
2. If $f, g : D \to \mathbb R$ are upper semianalytic, then $f + g$ is upper semianalytic.

## Depends on

- [Upper semianalytic functions](../semianalytic-functions/upper-semianalytic-functions.md)
- [Analytic sets](analytic-set.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Measurable images of measurable sets are analytic](borel-images-of-borel-sets-are-analytic.md)

## Proof

1. For $c \in \mathbb R$, the set $\{b > c\}$ is a Borel subset of $X$, hence analytic: it is its own image under the identity map, which is measurable, so the linked page applies (Mathlib: `MeasurableSet.analyticSet`).
2. For $c \in \mathbb R$ and $x \in D$, $f(x) + g(x) > c$ holds exactly when there is a rational $r$ with $f(x) > r$ and $g(x) > c - r$: if $f(x) > c - g(x)$, take a rational $r$ strictly between them; the converse is immediate. So

    $$\{x \in D : f(x) + g(x) > c\} = \bigcup_{r \in \mathbb Q} \bigl(\{x \in D : f(x) > r\} \cap \{x \in D : g(x) > c - r\}\bigr).$$

    The sets on the right are analytic, and countable unions and countable intersections of analytic sets are analytic (Mathlib: `MeasureTheory.AnalyticSet.iUnion`, `MeasureTheory.AnalyticSet.iInter`), so the left side is analytic.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, Lemma 7.30(4), first part, and its proof (book pp. 178–179), stated there for lower semianalytic functions with values in $[-\infty, \infty]$ on Borel spaces. This page states the upper semianalytic form for real-valued functions, which is that statement applied to $-f$ and $-g$, and adds part 1, which the source notes before Definition 7.21 and Bouchard and Nutz state in their Section 1.1.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `MeasurableSet.analyticSet`, `MeasureTheory.AnalyticSet.iUnion` and `MeasureTheory.AnalyticSet.iInter`, in `Mathlib.MeasureTheory.Constructions.Polish.Basic`.
