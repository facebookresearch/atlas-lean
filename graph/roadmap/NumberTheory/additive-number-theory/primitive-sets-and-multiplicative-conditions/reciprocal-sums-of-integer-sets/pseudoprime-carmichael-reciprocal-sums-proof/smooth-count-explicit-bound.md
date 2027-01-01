# An explicit upper bound for the count of smooth numbers

For all real numbers $x \ge e^{100}$ and $y \ge e^{10}$, the number
[$\Psi(x, y)$](../../../../distribution-of-primes/multiplicative-number-theory/smooth-number-counting-function.md)
of positive integers $n \le x$ with no prime factor exceeding $y$ satisfies

$$
\Psi(x, y) \le 31.928253\, x^{1 - 1/(2 \log y)},
$$

where $\log$ is the natural logarithm.

## Depends on

- [Smooth-number counting function $\Psi(x, y)$](../../../../distribution-of-primes/multiplicative-number-theory/smooth-number-counting-function.md)

## Proof depends on

- [An explicit bound for partial sums of a multiplicative function](multiplicative-sum-explicit-bound.md)

The other estimates and the numerical constants are specified under Expansion.

## Expansion

This node is still to be broken down. Bayless and Kinlaw follow De Koninck and Luca (their reference
[9], Theorem 9.5): by Rankin's method, $\Psi(x, y) \le x^{3/4} + \sum_{n \le x} (n/x^{3/4})^{\beta}
\chi_y(n)$ with $\beta = 2/(3 \log y)$, and the linked lemma bounds the sum. They bound the Euler
factors numerically (the primes $p \le 13$ contribute less than $1.18817106$, and
$p/(p - p^\beta) < 1.07648742$ for $p \ge 17$), use $e^t - 1 \le 1.4216011t$ for $0 < t \le 2/3$, and
the Rosser–Schoenfeld bound $\sum_{p \le y} (\log p)/p < \log y$ for $y \ge 32$ (their reference [19],
(3.23)), reaching the constant $31.9282527$. A good expansion states the cited inputs and the numerical
steps. The same method bounds reciprocal sums of smooth numbers in
[Rankin's bound](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/smooth-reciprocal-tail-le-rpow-mul-smoot.md).

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §2, Lemma 10 and its
  proof, pp. 6–7: <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
