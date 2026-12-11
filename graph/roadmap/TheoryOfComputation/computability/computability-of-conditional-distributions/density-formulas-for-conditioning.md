# Density formulas for conditioning

For random variables $X,Y$ in Polish spaces $S,T$, suppose $X$ given $Y$ has a conditional density $p(x\mid y)$ with respect to a σ-finite measure on $S$. Lemma 3.11 gives the probability kernel for the reverse conditioning: for Borel $B\subseteq T$ and a positive finite denominator it is

$$
\kappa(x,B)=\frac{\int_B p(x\mid y)\,\Pr_Y(dy)}{\int_T p(x\mid y)\,\Pr_Y(dy)}.
$$

At the other $x$ use a fixed probability distribution on $T$.

## Expansion

Separate this regular-version formula from Proposition 3.12: if $R\subseteq S$ and $p$ is continuous on $R\times T$, positive, and bounded, the formula gives a version of the conditional distribution map continuous on $R$.

## Depends on

- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Probability measures on a Polish space form a Polish space](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../../../Probability/foundations/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §3.2, Definitions 3.9–3.10, Lemma 3.11 and Proposition 3.12.
