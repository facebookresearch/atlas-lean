# Reciprocal sum of amicable numbers

Write $s(n)=\sum_{d\mid n,\ d<n}d$ for the sum of the positive proper
divisors of $n$. Let $\mathcal A$ consist of the positive integers $n$
for which there is a positive integer $m\ne n$ with $s(n)=m$ and $s(m)=n$.
Then

$$
\sum_{n\in\mathcal A}\frac1n
$$

converges, and its sum is less than $215$. Both members of each amicable
pair contribute, each once. Perfect numbers are not included: the partner
must be distinct. No infinitude assumption about amicable pairs is needed.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [Nguyen–Pomerance bound for reciprocal sums of smooth numbers](../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/smooth-reciprocal-tail-lt-nguyen-pomeran.md).

The distribution, subfamily and finite-range estimates are specified under Expansion.

## Expansion

Add the amicable-number predicate using the existing divisor-sum function.
For qualitative convergence, expand Pomerance's counting bound and its
partial-summation consequence. For the explicit bound $215$, expand the
subfamilies and tail estimates in Nguyen–Pomerance, reusing the linked
smooth-number bound. A density-zero theorem alone is insufficient.
Link the analytic and finite-range prerequisites before exposing the
numerical bound as a proof task.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable
  numbers*, Mathematics of Computation 88 (2019), 1503–1526, Theorem 1.1;
  the introduction also attributes qualitative convergence to Pomerance
  (1981): <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
- Jonathan Bayless and Dominic Klyve, *On the Sum of Reciprocals of Amicable
  Numbers*, INTEGERS 11A (2011), Article 5, §1 (definition and convergence):
  <https://math.colgate.edu/~integers/a3.5int2009/a3.5int2009.pdf>.
