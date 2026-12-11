# Effective integration in the density formula

In the proof of Proposition 9.4, $X,Y$ are almost computable variables in computable Polish spaces $S,T$, $R\subseteq S$, and $p(x\mid y)$ is a bounded, positive conditional density computable on $R\times T$. Write $\Pr_Y$ for the law of $Y$. The parameterized integral to compute, for a $\Pr_Y$-almost decidable subset $B$ of $T$, is

$$
x\longmapsto\int_B p(x\mid y)\,\Pr_Y(dy),\qquad x\in R.
$$

This part of the proof calls for uniformity in a witness for almost decidability of $B$; a witness consists of computably enumerable open sets $U\subseteq B$ and $V\subseteq T\setminus B$ with $\Pr_Y(U)+\Pr_Y(V)=1$. The expansion concerns this use of parameterized integration and the approximation of computably enumerable open sets by almost decidable sets, before testing computability of the kernel itself.

## Depends on

- [Almost computable random variables](almost-computable-random-variables.md)
- [Computable Borel probability measures](computable-borel-probability-measures.md)
- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Computable Polish spaces](computable-polish-presentation.md)

## Proof depends on

None.

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §2.7, on almost decidable sets and Proposition 2.30, as invoked in §9.2 in the proof of Proposition 9.4.
