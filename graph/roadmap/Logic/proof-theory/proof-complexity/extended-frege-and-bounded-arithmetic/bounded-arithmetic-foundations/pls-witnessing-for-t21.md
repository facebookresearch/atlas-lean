# Buss–Krajíček PLS witnessing theorem for T^1_2

The $\Sigma^b_1$-definable total search problems (and functions) of Buss's theory $T^1_2$ are precisely those definable as projections of Polynomial Local Search ($\mathrm{PLS}$) problems.

A *Polynomial Local Search* ($\mathrm{PLS}$) problem is specified by polynomial-time computable functions $(F, s_0, c, N)$ where for each instance $x$, $F(x)$ is a polynomial-time decidable nonempty finite set of feasible solutions of bit-length at most $p(|x|)$ containing a designated initial solution $s_0(x) \in F(x)$, $c(x, s) \in \mathbb{N}$ is an integer cost bounded by $2^{p(|x|)}$, and $N(x, s) \in F(x)$ returns a neighbor satisfying either $N(x, s) = s$ (a local optimum) or $c(x, N(x, s)) < c(x, s)$.

**Theorem (Buss–Krajíček).**

1. *Witnessing for $T^1_2$:* Let $\varphi(x, y)$ be a $\Sigma^b_1$-formula such that $T^1_2 \vdash \forall x\, \exists y\, \varphi(x, y)$. Then there exist a $\mathrm{PLS}$ problem $(F, s_0, c, N)$ and a polynomial-time projection function $g$ such that for every input $x$ and every local optimum $s \in F(x)$ (with $N(x, s) = s$), $\mathbb{N} \models \varphi(x, g(x, s))$. Conversely, every $\mathrm{PLS}$ problem is provably total in $T^1_2$ via $\Sigma^b_1$-minimization (equivalent to $\Sigma^b_1$-IND over $\mathrm{BASIC}$).

## Depends on

- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md)
- [The bounded formula classes $\Sigma^b_i$](../bounded-arithmetic-correspondences/buss-sigma-b.md)
- [Ordinary induction in bounded arithmetic (IND)](../bounded-arithmetic-correspondences/buss-ind.md)
- [Buss's base theory $\mathrm{BASIC}$](../bounded-arithmetic-correspondences/buss-basic.md)
- [The standard model of Buss's language](../bounded-arithmetic-correspondences/buss-standard-model.md)
- [Buss's witnessing theorem](../bounded-arithmetic-correspondences/buss-witnessing-theorem.md)

## Proof depends on

- [Buss's theory $T^i_2$](../bounded-arithmetic-correspondences/buss-t2i.md)
- [The bounded formula classes $\Sigma^b_i$](../bounded-arithmetic-correspondences/buss-sigma-b.md)
- [Ordinary induction in bounded arithmetic (IND)](../bounded-arithmetic-correspondences/buss-ind.md)
- [Buss's base theory $\mathrm{BASIC}$](../bounded-arithmetic-correspondences/buss-basic.md)
- [The standard model of Buss's language](../bounded-arithmetic-correspondences/buss-standard-model.md)
- [Buss's witnessing theorem](../bounded-arithmetic-correspondences/buss-witnessing-theorem.md)
- [Parikh's theorem for bounded arithmetic](parikh-theorem-for-bounded-arithmetic.md)

## Sources

- S. R. Buss and J. Krajíček, "An application of Boolean complexity to separation problems in bounded arithmetic", *Proceedings of the London Mathematical Society* (3) 69(1):1–21, 1994, [doi:10.1112/plms/s3-69.1.1](https://doi.org/10.1112/plms/s3-69.1.1) (Theorems 3 and 5: $\Sigma^b_1$-definable functions of $T^1_2$ are projections of $\mathrm{PLS}$ problems).
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter VIII, Section VIII.5: $TV^1$ and Polynomial Local Search).
