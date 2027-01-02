# Return cycles and normalized expected state occupation

Let $X$ be the minimal continuous-time Markov chain on a countable set $I$ with
at least two states. Its rates satisfy $q_{ij}\ge0$ for $i\ne j$ and
$q_i=-q_{ii}=\sum_{j\ne i}q_{ij}\lt\infty$. Assume irreducibility, non-explosion
from every state and positive recurrence. Here positive recurrence means finite
mean time to return to each starting state after leaving it, including the
initial holding time. Write $\pi$ for the stationary probability law.

Start at any $a\in I$. Let $Y_n$ be the state after $n$ jumps, with $Y_0=a$,
and let $H_n$ be the time spent there before the next jump. The jump chain has
transition probabilities $q_{ij}/q_i$ for $j\ne i$ and no self-loops. Given the
jump chain, the holding times are independent exponentials of rates $q_{Y_n}$.
Define the return indices by

$$
N_0=0,\qquad N_{r+1}=\inf\{n>N_r:Y_n=a\}\quad(r\ge0),
$$

where the infimum of the empty set is $+\infty$. The indices are almost surely
finite. The successive records

$$
\big((Y_n,H_n)\big)_{N_r\le n\lt N_{r+1}},\qquad r=0,1,\ldots,
$$

are independent and identically distributed. Each includes the first hold at
$a$ but leaves the hold on return for the next cycle. On the null event of a
missing return, the records may be assigned arbitrary fixed finite values.

Write $C=\sum_{n=0}^{N_1-1}H_n$ for the first cycle's duration and
$O_j=\sum_{n=0}^{N_1-1}H_n\mathbf 1_{\{Y_n=j\}}$ for its time in state $j$.
Then

$$
0\lt\mathbb E_a C\lt\infty,\qquad
\frac{\mathbb E_a O_j}{\mathbb E_a C}=\pi_j\quad(j\in I).
$$

No finite mean for the number of jumps per cycle is assumed.

## Depends on

- [Jump chain and holding times of a minimal continuous-time chain](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Invariant laws and positive recurrence](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Expected value](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Stopping times](../../stochastic-processes/stopping-times/observable-stopping-decisions.md) and the [strong Markov property at almost surely finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md) for the jump chain
- [Independent tuples on disjoint index sets](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md) for the holding-time variables given the jump chain
- [Mean of an exponential random variable](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-eq-inv-of-exp-measure.md)
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)

## Expansion

Separate regeneration of the visited states from regeneration of the holding
times. Use elapsed time, not the number of visits, to normalize occupation.

## Sources

The statement for complete cycle records is derived here. The return convention
and the occupation identity are those of [Invariant laws and positive recurrence](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md).
