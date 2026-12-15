# Identification of weak and almost-everywhere limits in $L^p$

Let $1\le p<\infty$ and $n\ge1$. Suppose a sequence of real $L^p(\mathbb R^n)$ classes converges weakly to $f$, and that representatives $f_j$ converge pointwise to $g$ Lebesgue-almost everywhere. Then $g=f$ almost everywhere. Here weak convergence means convergence against every bounded linear functional on $L^p$.

In particular, $g$ represents the same $L^p$ class without having to assume this beforehand. The statement includes $p=1$: it identifies a weak limit that already exists, rather than deducing weak convergence from a norm bound.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md): tests for weak convergence are continuous linear functionals.
- [Almost everywhere](../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof sketch

By Mazur’s lemma, for each $i\ge1$ there are $m_i\ge i$ and weights $a_{ij}\ge0$ for $i\le j\le m_i$, with $\sum_{j=i}^{m_i}a_{ij}=1$, such that

$$
u_i=\sum_{j=i}^{m_i} a_{ij}f_j,\qquad \|u_i-f\|_p<1/i.
$$

Take the displayed sums as representatives. At every $x$ where $f_j(x)\to g(x)$,

$$
|u_i(x)-g(x)|\le \sup_{j\ge i}|f_j(x)-g(x)|\longrightarrow 0.
$$

The lower index matters: convex combinations allowed to keep the first term could keep all their weight on it. On the other hand, norm convergence of $u_i$ gives a subsequence converging almost everywhere to $f$. Indeed, choose $i_k$ strictly increasing so that $\|u_{i_k}-f\|_p^p\le2^{-k}$. The sum $\sum_k |u_{i_k}-f|^p$ then has finite integral, so its terms tend to zero almost everywhere. The same subsequence already tends to $g$ off a null set; uniqueness of the pointwise limit gives the claim.

## Proof depends on

- [Mazur's lemma, explicit finite convex combinations](../../../Analysis/banach-spaces/duality-and-weak-topologies/mazur-s-lemma/exists-finite-convex-combination-norm-su.md): choose one norm approximation from each tail, with error tending to zero.
- [Monotone convergence theorem](../../integration/monotone-convergence-theorem/monotone-convergence-integrals.md): integrate the increasing partial sums of the chosen subsequence’s nonnegative errors to obtain almost-everywhere convergence.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.5, Theorem 5.32 and Remark 5.33, p. 146](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=149); [Lemma 5.31, convex combinations of tails, p. 145](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=148); [§1.4, Corollary 1.34, subsequence from norm convergence, p. 17](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=20).

## Related topics

- [Bounded almost everywhere convergent sequences in $L^p$, $1 < p < \infty$, converge weakly](bounded-almost-everywhere-convergent-sequences/tendsto-integral-mul-of-ae-tendsto-of-e.md)
