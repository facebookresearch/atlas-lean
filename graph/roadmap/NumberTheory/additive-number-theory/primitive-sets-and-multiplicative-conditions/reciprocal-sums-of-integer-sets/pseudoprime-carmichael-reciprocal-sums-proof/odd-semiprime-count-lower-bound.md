# A lower bound for the count of odd products of two primes

For real $x$ let $\pi_2^*(x)$ be the number of integers $n = pq \le x$ with primes $2 < p < q$. Then
for every real $x \ge 10^{21}$,

$$
\pi_2^*(x) \ge \frac{x(\log\log x - 0.300711)}{\log x},
$$

where $\log$ is the natural logarithm.

## Depends on

All terminology is defined in the statement.

## Proof depends on

The source's argument is specified under Expansion.

## Expansion

This node is still to be broken down. Bayless and Kinlaw state this bound without proof: they say they
obtain it by slightly modifying Bayless and Klyve's lower bound for $\pi_2(x)$, citing *Sums over
primitive sets with a fixed number of prime factors* (their reference [6]), which their reference list
marks as submitted. An expansion needs a published source for that lower bound, or a written argument.
The count $\pi_2^*(x)$ is at most the [count of almost primes](../../../../distribution-of-primes/sieve-methods/almost-primes/almost-prime-counting.md)
$\pi_2(x)$ with two prime factors.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §4.2, p. 12, and
  reference [6], p. 16: <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
