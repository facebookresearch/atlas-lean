# Computable Borel probability measures

Let $(S,d,(s_i))$ be a computable Polish space. Give its Borel probability measures the Prokhorov metric, where $A^\varepsilon=\{x:\exists a\in A,\ d(x,a)<\varepsilon\}$ and

$$
d_P(\mu,\nu)=\inf\{\varepsilon>0:\ \mu(A)\leq\nu(A^\varepsilon)+\varepsilon\text{ for every Borel }A\subseteq S\}.
$$

The ideal measures are finite sums of point masses at ideal points $s_i$ with nonnegative rational weights summing to one. A probability measure $\mu$ is *computable* if it is a computable point in this presentation: a program gives, on input $k$, an ideal measure $\nu_k$ with $d_P(\nu_k,\mu)<2^{-k}$.

## Depends on

- [Computable Polish spaces](computable-polish-presentation.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

None.

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §2.2, Definition 2.3, and §2.5, the presentation of probability measures preceding Proposition 2.14.
