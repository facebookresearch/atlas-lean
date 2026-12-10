# Mittag-Leffler towers have vanishing first derived limit

Let $(A_n, f_n)_{n \in \mathbb{N}}$ be a tower of abelian groups, with transition maps $f_n : A_{n+1} \to A_n$. It
satisfies the Mittag-Leffler property if for each $n$ there is an $m$ such that the image of the composite
$A_{n+k} \to A_n$ equals the image of $A_{n+m} \to A_n$ for every $k \ge m$. If the tower satisfies the
Mittag-Leffler property, then its [first derived limit](first-derived-limit-of-a-tower.md), the cokernel of the
difference map $\prod_n A_n \to \prod_n A_n$, $(x_n) \mapsto (x_n - f_n(x_{n+1}))$, vanishes:

$$
\varprojlim\nolimits^1_n A_n = 0.
$$

## Remarks

An inverse system of modules over a ring is in particular a tower of abelian groups, with the same images and the
same first derived limit, so the statement covers inverse systems of modules. Every tower of finite abelian groups
satisfies the Mittag-Leffler property, since a decreasing sequence of subgroups of a finite group is eventually
constant; so $\varprojlim^1_n A_n = 0$ for every tower of finite abelian groups.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter II, §7, the Mittag-Leffler property,
  pp. 138–139, and Proposition (2.7.4), p. 140, with its proof, pp. 140–141.
- The Stacks Project, <https://stacks.math.columbia.edu/tag/07KW>: Homology, Definition 12.31.2 (Tag 02N0), the
  Mittag-Leffler condition, and More on Algebra, Lemma 15.88.1 (Tag 07KW), part (3).
