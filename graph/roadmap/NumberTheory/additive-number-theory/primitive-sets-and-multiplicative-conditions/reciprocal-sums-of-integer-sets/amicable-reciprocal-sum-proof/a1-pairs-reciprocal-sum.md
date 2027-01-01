# Amicable pairs with a member in $\mathcal A_1$

Let $\mathcal A_1$ be the set $A_1$ of the
[exceptional and residual classes of amicable pairs](../amicable-proof-classes.md): the
amicable numbers $n \notin \mathcal A_0$ with $\omega(n) > 4 \log\log n$. The sum of $1/n$ over the
amicable numbers $n$ such that at least one of $n, n'$ is greater than $e^{100}$ and at least one of
$n, n'$ lies in $\mathcal A_1$ is less than $0.029$.

## Depends on

- [Exceptional and residual classes of amicable pairs](../amicable-proof-classes.md)

## Proof depends on

The estimates and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance bound the sum over $n > e^K$ with
$\omega(n) > 4 \log\log n$ through $\tau_4(n) \ge 4^{\omega(n)}$ and their Lemma 2.5 (the bound
$\sum_{n \le x} \tau_j(n)/n \le (j + \log x)^j / j!$, from Kim and Pomerance, their reference [10]).
They account for the partner with the multipliers (3.2) and (3.3), where $\mu_k$ is the product of
$p/(p-1)$ over the first $\lfloor 4 \log k \rfloor$ odd primes, use Rosser–Schoenfeld (their
reference [18], Theorem 15) to pass from $s(n) > e^{100}$ to $n > e^{97}$, and finish with computed
sums: less than $0.0249$ for $98 \le k \le 5000$, and less than $0.0036$ for $k > 5000$ using
$\mu_k < 1.3 \log(1 + 4 \log k)$, verified directly for $5000 < k \le 20\,000$ and from
Rosser–Schoenfeld beyond. A good expansion states these inputs and the computations.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 3.2
  and its proof, p. 1510, with Lemma 2.5, pp. 1505–1506. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
