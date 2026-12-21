# Binary relative entropy controls both Poisson-binomial tails

Let $n>0$ independent bits have success probabilities in $[0,1]$, with average $p$ strictly
between zero and one. For any interior fraction $u$, the probability of at least $nu$
successes when $u>p$, or at most $nu$ successes when $u\lt p$, is at most
$\exp[-nD(u\Vert p)]$, where $D(u\Vert p)=u\log(u/p)+(1-u)\log((1-u)/(1-p))$ in nats.
Individual bits need not have the same bias and may even be deterministic.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §15.2, Example 15.1, (15.18)–(15.19), p. 301, for interior thresholds. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
