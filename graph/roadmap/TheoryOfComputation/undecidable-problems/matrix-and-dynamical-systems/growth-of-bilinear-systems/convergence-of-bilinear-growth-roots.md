# Undecidability of convergence of the roots of the largest bilinear entries

The input is a positive integer $d$, a seed $s\in\mathbb Q_{\ge 0}^d$, and nonnegative rational coefficients $c_{ijk}$ for $1\le i,j,k\le d$, all rationals given as fractions of integers. These data specify the bilinear operation $(x*y)_k=\sum_{i,j=1}^d c_{ijk}x_i y_j$ on $\mathbb R^d$. For $n\ge 1$, let $g(n)$ be the largest coordinate of any vector obtained from $n$ copies of $s$ by $n-1$ applications of $*$, over all bracketings.

**Theorem (Bui).** No algorithm halts on every such input and correctly decides whether the sequence $g(n)^{1/n}$ converges to a real limit as $n\to\infty$.

## Proof idea

Bui reduces the test $\lambda\le 1$, where $\lambda=\limsup_{m\to\infty}g(m)^{1/m}$, to convergence for another system. First double the leaf count: the new maxima are $g(m)$ at $2m$ leaves and zero at $2m+1$ leaves for $m\ge 1$. Then append a scalar coordinate with seed one and ordinary multiplication, leaving all earlier coordinates unchanged. That coordinate is one at every tree. The final maxima are therefore $\max\{1,g(m)\}$ at $2m$ leaves and one at $2m+1$ leaves. The test in the reduction is whether the final roots converge, not whether the original roots converge.

Bui's theorem answers a question of Rosenfeld. In contrast, [the limit always exists for a strictly positive seed](bilinear-systems-growth-rate.md) when the coefficients are nonnegative.

## Depends on

- [Bilinear systems and their growth rate](bilinear-systems-and-their-growth-rate.md)
- [Rational data for a bilinear system](rational-data.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the bilinear growth-rate test at one](bilinear-growth-rate-threshold.md)
- [Doubling the leaf count](doubling-the-leaf-count.md)
- [Root comparison for the final odd and even maxima](root-comparison-after-doubling.md)
- [Decidability pulls back along a many-one reduction](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Vuong Bui, “Growth of bilinear maps III: Decidability,” *Theoretical Computer Science* 1056 (2025), 115515, [doi:10.1016/j.tcs.2025.115515](https://doi.org/10.1016/j.tcs.2025.115515); [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), §4, Theorem 3 and its proof using Proposition 1 and the threshold theorem of §2 (Theorem 1). See §1 for Rosenfeld's question and §5.2, Corollary 1, for the positive-seed contrast.
