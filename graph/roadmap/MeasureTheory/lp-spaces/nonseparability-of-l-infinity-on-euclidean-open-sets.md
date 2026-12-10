# Nonseparability of $L^\infty$ on a Euclidean open set

Let $n\geq 1$, let $\Omega$ be a nonempty open subset of $\mathbb R^n$ with Lebesgue measure restricted to $\Omega$, and let $\mathbb K=\mathbb R$ or $\mathbb C$. Then $L^\infty(\Omega;\mathbb K)$, the space of essentially bounded measurable functions modulo equality almost everywhere, has no countable dense subset for the essential-supremum norm.

## Expansion

Derived here, not stated by the cited sources: the following proof, and its comparison with $1\leq p<\infty$.

Choose a bounded half-open box $Q=\prod_{j=1}^n[a_j,b_j)$ with $a_j<b_j$ and $\overline Q\subset\Omega$. For each $t\in(a_1,b_1)$ let $f_t$ be the indicator of $Q\cap\{x:x_1<t\}$, extended by zero to the rest of $\Omega$. These measurable functions take only the values $0$ and $1$. If $s<t$, then $|f_t-f_s|$ is the indicator of the slab

$$[s,t)\times\prod_{j=2}^n[a_j,b_j),$$

itself a half-open box. Lebesgue measure on $\mathbb R^n$ is the product of $n$ copies of Lebesgue measure on the real line, and it gives a half-open box the product of its side lengths. So the slab has measure $(t-s)\prod_{j=2}^n(b_j-a_j)>0$, with the empty product equal to $1$ for $n=1$. Thus $f_s$ and $f_t$ represent distinct almost-everywhere classes and $\|f_t-f_s\|_\infty=1$. Since $\|f_t-f_s\|_\infty=1>2/3$ whenever $s\neq t$, the triangle inequality makes the open balls of radius $1/3$ about these classes pairwise disjoint, and there is one such ball for each of the uncountably many $t\in(a_1,b_1)$. A dense set must meet every one of these balls and hence cannot be countable.

All the representatives vanish outside the same compact set $\overline Q$. For $1\leq p<\infty$, their $L^p$ distance is the slab's measure to the power $1/p$ and tends to zero as the cuts approach each other. At $p=\infty$, shrinking the slab does not reduce the distance as long as its measure is positive.

## Depends on

- [The space $L^p$ of a measure](normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Separable space](../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Lebesgue measure on the real line](../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lebesgue measure on $\mathbb R^n$](../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)

## Proof depends on

- [Lebesgue measure of a half-open box](../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md)
- [Open ball in a pseudometric space](../../Topology/metric-spaces/metric-open-ball.md)
- [A dense set meets every nonempty basis element](../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)

## Sources

- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS third-year licence course, preliminary version, 2008–09, [§1.6, p. 32](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=32) and [§6.1, p. 182](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=182).
