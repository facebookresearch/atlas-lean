# The halting-time mixture

Fix a standard enumeration $(M_n)_{n\geq0}$ of Turing machines. Let $h(n)$ be the step at which $M_n$ halts on input zero, or $\infty$ if it never halts. On fair coin sequences take independent, almost computable random variables $N,C,U,V$: $\Pr(N=n)=(4/5)5^{-n}$ for $n=0,1,\ldots$, $C$ is a bit with $\Pr(C=1)=1/3$, and $U,V$ are uniform on $[0,1]$.

For $j\in\mathbb N$ put

$$
X_j=\frac{2\lfloor 2^jV\rfloor+C+U}{2^{j+1}}.
$$

Let $X_\infty$ be the almost sure limit of these variables, equal to $V$ almost surely. The observation is $X=X_{h(N)}$. The index $N$ and the observation $X$ are the pair used in the discrete conditional law.

## Depends on

- [Almost computable random variables](almost-computable-random-variables.md)
- [Halting set](../../degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [Bernoulli distribution on the Booleans](../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-measure.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

None.

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §5 for the geometric convention, and §7, the construction immediately before Proposition 7.1.
