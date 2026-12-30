# If S^1_2 = T^1_2, every PLS problem has a polynomial-time solution

Let $(F, s_0, c, N)$ be a polynomial local search problem in the convention of [Buss–Krajíček PLS witnessing theorem for T^1_2](pls-witnessing-for-t21.md): for each input $x$, a nonempty polynomial-time decidable set $F(x)$ of feasible solutions of polynomially bounded length, an initial solution $s_0(x)\in F(x)$, a cost $c(x,s)$, and a neighbour $N(x,s)\in F(x)$ with either $N(x,s)=s$ or $c(x,N(x,s))<c(x,s)$, all computable in polynomial time. A *local optimum* for $x$ is an $s\in F(x)$ with $N(x,s)=s$.

**Statement.** Suppose that [$S^1_2$](../bounded-arithmetic-correspondences/buss-s2i.md) proves every theorem of [$T^1_2$](../bounded-arithmetic-correspondences/buss-t2i.md), so that the two theories have the same theorems. Then for every such problem there is a polynomial-time computable function $f$ such that $f(x)$ is a local optimum for $x$, for every input $x$.

Equivalently, if some polynomial local search problem has no polynomial-time computable function choosing a local optimum, then $S^1_2 \ne T^1_2$.

## Remarks

The source's claims beyond the statement above. Buss notes that it is open whether polynomial local search is in polynomial time (Buss 1997, Section 4.2).

## Depends on

- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md), for $i=1$
- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md), for $i=1$
- [Buss–Krajíček PLS witnessing theorem for T^1_2](pls-witnessing-for-t21.md) for the convention on polynomial local search problems.

## Proof depends on

- [Buss–Krajíček PLS witnessing theorem for T^1_2](pls-witnessing-for-t21.md), for the provable totality of every polynomial local search problem in $T^1_2$.
- [Buss's witnessing theorem](../bounded-arithmetic-correspondences/buss-witnessing-theorem.md), case $i = 0$.

## Expansion

A good expansion:

- finds the locator of the implication in the paper of Buss and Krajíček cited below;
- links a page saying that $T^1_2$ proves that every polynomial local search problem has a local optimum, for a definition of the problem whose defining conditions $S^1_2$ proves;
- links a page replacing the neighbour function of a problem by one with the same local optima for which those conditions are provable.

It also compares the statement with that paper.

## Sources

- S. R. Buss, "Bounded arithmetic and propositional proof complexity", in *Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 4.2, Theorem 19: every polynomial local search function is $\Sigma^b_1$-definable by $T^1_2$; Section 2.6, Theorem 6 and Corollary 9: the $\Sigma^b_1$-definable functions of $S^1_2$ are the polynomial-time functions; Section 4.2 also notes that it is open whether polynomial local search is in polynomial time).
- S. R. Buss and J. Krajíček, "An application of Boolean complexity to separation problems in bounded arithmetic", *Proceedings of the London Mathematical Society* (3) 69(1):1–21, 1994, [doi:10.1112/plms/s3-69.1.1](https://doi.org/10.1112/plms/s3-69.1.1), credited for the implication (not read; unverified).

The main result is derived here from the two theorems of the first source.
