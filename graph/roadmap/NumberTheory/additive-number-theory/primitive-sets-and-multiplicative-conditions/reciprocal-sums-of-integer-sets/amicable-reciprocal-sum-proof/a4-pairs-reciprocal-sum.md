# Amicable pairs with a member in $\mathcal A_4$

Let $\mathcal A_4$ be the set $A_4$ of the
[exceptional and residual classes of amicable pairs](../amicable-proof-classes.md): the
amicable numbers $n$ with neither $n$ nor $n'$ in $\mathcal A_j$ for $j < 4$ and with $\gcd(n, s(n))$
divisible by a prime greater than $31 L(n)$. The sum of $1/n$ over the amicable numbers $n$ such that
at least one of $n, n'$ is greater than $e^{750}$ in the even case and greater than $e^{1500}$ in the
odd case, and at least one of $n, n'$ lies in $\mathcal A_4$, is at most $0.049$.

## Depends on

- [Exceptional and residual classes of amicable pairs](../amicable-proof-classes.md)

## Proof depends on

- [Tail of the reciprocal squares of the primes](prime-square-reciprocal-tail.md)

The other estimates and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance take a prime $q > 31 L_k'$ dividing
$\gcd(n, n')$ and a prime power $r^a \,\|\, n$ with $q \mid \sigma(r^a)$; when the bound $15 L(n)$ on
proper prime powers holds for this member $n$, that is, after the odd $n < e^{5000}$ with $h(n) > 2.5$
have been charged and the members in the padding intervals below the cutoffs excluded, this forces
$a = 1$ and $r \equiv -1 \pmod q$. They treat $r = 2q - 1$ with the linked tail bound and their
Lemma 2.2, and $r \ge 4q - 1$ with their Lemma 2.8 (the Brun–Titchmarsh inequality in the form of
Montgomery and Vaughan, their reference [14]), the linked tail bound and Lemma 2.2. The parts are
computed sums over $k \ge 750$ (even) and $k \ge 1500$ (odd), totalling at most $0.0489$. A good
expansion states Lemma 2.8 as an input and the computations.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 4.1
  and its proof, pp. 1516–1517, with Lemma 2.8, p. 1507. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
