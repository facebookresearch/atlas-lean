# Social choice correspondence and Maskin monotonicity

Let $N=\{1,\dots,n\}$ be a finite set of agents and $A$ a nonempty set of alternatives, and write $\mathcal{R}(A)$ for the set of orderings (complete and transitive relations) of $A$. A *domain* is a set $\mathcal{D}\subseteq\mathcal{R}(A)^N$ of preference profiles $R=(R_1,\dots,R_n)$. A *social choice correspondence* on $\mathcal{D}$ is a map $F$ assigning to each $R\in\mathcal{D}$ a nonempty subset $F(R)\subseteq A$. The *lower contour set* of $a\in A$ at $R_i\in\mathcal{R}(A)$ is $L(a,R_i)=\{b\in A : a\,R_i\,b\}$.

The correspondence $F$ is *Maskin monotonic* if, for all $R,R'\in\mathcal{D}$ and every $a\in F(R)$,

$$L(a,R_i)\subseteq L(a,R_i')\ \text{for all }i\in N\implies a\in F(R').$$

The correspondence $F$ satisfies *no veto power* if, for every $R\in\mathcal{D}$, every $a\in A$ and every agent $i\in N$ such that $a\,R_j\,b$ for every $b\in A$ and every $j\ne i$, we have $a\in F(R)$.

## Remarks

A social choice function $f\colon\mathcal{D}\to A$ is identified with the correspondence $R\mapsto\{f(R)\}$. On profiles of linear orders, these are the [Social choice functions](../../gibbard-satterthwaite-theorem/social-choice-function.md), and for them Maskin monotonicity of $R\mapsto\{f(R)\}$ corresponds to the condition in [Maskin monotonicity and single-voter monotonicity](../maskin-monotonicity-and-single-voter-monotonicity.md). This page extends those strict-profile notions to orderings with indifference and to set-valued rules.

## Depends on

None beyond orderings.

## Sources

- [Eric Maskin and Tomas Sjöström, *Implementation theory*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 5, pp. 237–288](https://iasedu2.prod.acquia-sites.com/sites/default/files/sss/papers/econpapersix.pdf), [doi:10.1016/S1574-0110(02)80009-1](https://doi.org/10.1016/S1574-0110(02)80009-1), read in the authors' final version of September 2001: Section 2 (social choice rules as nonempty-valued correspondences, the unrestricted domain and no veto power), Section 3.1 (lower contour sets) and Section 3.2 (monotonicity and no veto power).
- Eric Maskin, *Nash Equilibrium and Welfare Optimality*, *The Review of Economic Studies* 66(1):23–38, 1999, [doi:10.1111/1467-937x.00076](https://doi.org/10.1111/1467-937x.00076) (not read; unverified).
- Eric S. Maskin, *Mechanism Design: How to Implement Social Goals*, *American Economic Review* 98(3):567–576, 2008, [doi:10.1257/aer.98.3.567](https://doi.org/10.1257/aer.98.3.567), read in the [Harvard repository copy](https://dash.harvard.edu/server/api/core/bitstreams/7312037d-f303-6bd4-e053-0100007fdf3b/content), footnote 4 (a social choice rule as a correspondence) and Section IV with footnote 11 (monotonicity for set-valued rules, and no veto power).
