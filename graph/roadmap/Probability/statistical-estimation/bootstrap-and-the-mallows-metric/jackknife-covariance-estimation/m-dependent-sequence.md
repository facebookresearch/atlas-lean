# M-dependent sequence

Let $M\ge0$ be an integer. A sequence $(X_i)_{i\ge0}$ of random vectors in $\mathbb R^n$, on one probability space, is *$M$-dependent* if for every integer $a\ge0$ the families $(X_i)_{i\le a}$ and $(X_i)_{i>a+M}$ are independent.

If $(X_i)$ is $M$-dependent and $i_1<i_2<\cdots<i_k$ are indices with $i_{j+1}-i_j>M$ for all $j$, then the vectors $X_{i_1},\ldots,X_{i_k}$ are independent. For $M=0$ the sequence is $M$-dependent if and only if its terms are independent.

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Independent tuples on disjoint index sets](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md), for $M=0$: independent terms give an $M$-dependent sequence
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md), for passing from a family to one of its terms and to finitely many of them

## Expansion

First compare the definition with the cited article. The consequence for indices at distance more than $M$ follows by adding one index at a time.

## Sources

- W. Hoeffding and H. Robbins, *The central limit theorem for dependent random variables*, Duke Mathematical Journal 15 (1948), 773–780, [doi:10.1215/S0012-7094-48-01568-3](https://doi.org/10.1215/S0012-7094-48-01568-3), for the notion of $m$-dependence (not read; unverified).
