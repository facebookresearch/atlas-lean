# Long-run cost rate of an age-replacement policy

Components with i.i.d. lifetimes $L > 0$ are replaced at failure or at age $T > 0$, whichever comes first; a failure at exactly age $T$ counts as a failure. A failure replacement costs $c_f$ and a planned replacement $c_p$. The replacement cycles are i.i.d. with length $\min(L, T) \in (0, T]$ and cost $c_p \mathbf 1\{L > T\} + c_f \mathbf 1\{L \le T\}$, so by the renewal–reward theorem the long-run cost per unit time is almost surely $\bigl(c_p P(L > T) + c_f P(L \le T)\bigr)/E[\min(L, T)]$. Replacement at failure only ($T = \infty$) has long-run cost rate $c_f/E[L]$, which requires $E[L] < \infty$; comparisons with it need that hypothesis.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Renewal processes](../../point-processes/renewal-processes/renewal-processes.md): replacement epochs and the count of completed cycles.
- [Almost-sure events](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Measurable functions of independent random variables are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md): the almost-sure long-run reward rate.

## Sources

- K. Sigman, *Renewal reward theorem*, lecture notes, Columbia University, 2009, <http://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RRT.pdf>, Theorem 2.1
