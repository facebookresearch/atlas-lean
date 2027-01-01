# Primes for which $2$ has small order

For an odd prime $p$ let $t_p$ be the multiplicative order of $2$ modulo $p$, and for real $x > 0$ let
$Q(x)$ be the number of odd primes $p \le x$ with $t_p < p^{1/4}$. Then $Q(x) < 0.01588 \sqrt{x}$ for
every real $x > 0$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

The finite computation is specified under Expansion.

## Expansion

This node is still to be broken down. Bayless and Kinlaw check the bound by computer for $x \le e^{22}$,
where $Q(e^{22}) = 26$ and the product of those $26$ primes exceeds $e^{496.34447}$. For $x > e^{22}$,
every $p$ counted divides $2^{t} - 1$ for some $t < x^{1/4}$, so the product of the primes counted up to
$x$ is at most $\prod_{t < x^{1/4}} 2^t \le \exp(0.34799 x^{1/2})$, while it exceeds
$e^{496.34447} (e^{22})^{Q(x) - 26}$; comparing the two gives the bound. A good expansion states the
computation for $x \le e^{22}$ in a form that can be checked, and the comparison. Counts of primes by
the order of $2$ in other ranges are on the pages for
[small](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/order-of-two-odd-small-count-lt.md)
and [medium](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/order-of-two-odd-medium-count-lt.md)
odd orders.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §3.3, pp. 8–9:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
