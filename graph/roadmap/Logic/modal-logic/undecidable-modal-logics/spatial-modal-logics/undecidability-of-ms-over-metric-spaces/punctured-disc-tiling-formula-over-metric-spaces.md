# A tiling formula with the punctured discs of radius 1 and 4 over metric spaces

Let $T=\{T_1,\dots,T_l\}$ be a finite set of [Wang tiles](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) with the colors $\mathrm{left}(T_k)$, $\mathrm{right}(T_k)$, $\mathrm{up}(T_k)$ and $\mathrm{down}(T_k)$. Take pairwise distinct variables $S_{i,j}$ for $i,j\in\{0,1,2,3,4\}$ and $Z_1,\dots,Z_l$ of the logic MS, and read the indices $i,j$ modulo $5$. Let $\bot=S_{0,0}\sqcap\neg S_{0,0}$, let $\sqcup$ be the union defined by $\neg$ and $\sqcap$, and let the empty union be $\bot$. Let $\psi_T$ be the conjunction of $\neg(S_{0,0}\sqsubseteq\bot)$ and of the following formulas for all $i,j$ and all $k,k'\in\{1,\dots,l\}$:

$$
\begin{aligned}
&S_{i,j}\sqsubseteq\neg\exists^{<4}_{>0}S_{i,j},\qquad S_{i,j}\sqsubseteq\exists^{<1}_{>0}S_{i+1,j},\qquad S_{i,j}\sqsubseteq\exists^{<1}_{>0}S_{i,j+1},\\
&S_{i,j}\sqsubseteq Z_1\sqcup\dots\sqcup Z_l,\qquad S_{i,j}\sqcap Z_k\sqsubseteq\neg Z_{k'}\quad\text{for }k\ne k',\\
&S_{i,j}\sqcap Z_k\sqsubseteq\neg\exists^{<1}_{>0}(S_{i+1,j}\sqcap Z_{k'})\quad\text{if }\mathrm{right}(T_k)\ne\mathrm{left}(T_{k'}),\\
&S_{i,j}\sqcap Z_k\sqsubseteq\neg\exists^{<1}_{>0}(S_{i,j+1}\sqcap Z_{k'})\quad\text{if }\mathrm{up}(T_k)\ne\mathrm{down}(T_{k'}).
\end{aligned}
$$

A tiling of $\mathbb N\times\mathbb N$ by $T$ is a map $\tau\colon\mathbb N\times\mathbb N\to T$ with $\mathrm{right}(\tau(m,n))=\mathrm{left}(\tau(m+1,n))$ and $\mathrm{up}(\tau(m,n))=\mathrm{down}(\tau(m,n+1))$ for all $m,n$.

1. If there is a tiling of $\mathbb N\times\mathbb N$ by $T$, then $\psi_T$ is true in a model on $\mathbb N\times\mathbb N$ with the metric $d((m,n),(m',n'))=\frac9{10}(|m-m'|+|n-n'|)$.
2. If $\psi_T$ is true in some model on a metric space, then there is a tiling of $\mathbb N\times\mathbb N$ by $T$.

So $\psi_T$ is [satisfiable over metric spaces](../../metric-satisfiable.md) if and only if $T$ tiles $\mathbb N\times\mathbb N$. The formula has no nominals, and its only distance operators are $\exists^{<1}_{>0}$ and $\exists^{<4}_{>0}$.

## Depends on

- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Term](../../term-2.md)
- [Formula](../../formula-4.md)
- [Distance Test](../../distance-test.md)
- [Model](../../model-2.md)
- [Denote](../../denote.md)
- [Is Metric](../../is-metric.md)
- [Metric Satisfiable](../../metric-satisfiable.md)

## Proof depends on

- [A grid from separated classes of points with near successors](grid-from-separated-classes-with-near-successors.md), for assertion 2
- [Colour classes of a scaled grid](colour-classes-of-a-scaled-grid.md), with $N=5$ and $s=\frac9{10}$, for assertion 1

## Expansion

The geometric steps of both assertions have pages, listed above; the rest is the translation of the conjuncts of $\psi_T$. It remains to compare the formula with the idea of a proof in the survey that the page on the [undecidability for punctured discs](punctured-disc-ms-undecidable-over-metric-spaces.md) cites.

## Related topics

- [The MS₁ tiling formula of a set of tile types](ms1-tiling-formula.md), for closed discs and spaces in which the distance need not be symmetric

## Sources

- The formula is defined here, and the statement and its proof are derived here.
