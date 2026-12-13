# Amicable pairs with a member in $\mathcal A_4$

Let $\mathcal A_4$ be as in [the Nguyen–Pomerance subfamilies](nguyen-pomerance-subfamilies.md): the
amicable numbers $n$ with neither $n$ nor $n'$ in $\mathcal A_j$ for $j < 4$ and with $\gcd(n, s(n))$
divisible by a prime greater than $31 L(n)$. The sum of $1/n$ over the amicable numbers $n$ such that
at least one of $n, n'$ is greater than $e^{750}$ in the even case and greater than $e^{1500}$ in the
odd case, and at least one of $n, n'$ lies in $\mathcal A_4$, is at most $0.049$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](nguyen-pomerance-subfamilies.md)

## Proof depends on

- [A prime factor congruent to $-1$ modulo $q$](a4-pairs-reciprocal-sum-proof/a-prime-factor-congruent-to-minus-one.md)
- [Products of $q$ and $2q - 1$](a4-pairs-reciprocal-sum-proof/products-of-q-and-2q-minus-1.md)
- [Products $qr$ with $r \ge 4q - 1$: the even contribution](a4-pairs-reciprocal-sum-proof/products-qr-even-contribution.md)
- [Products $qr$ with $r \ge 4q - 1$: the odd contribution](a4-pairs-reciprocal-sum-proof/products-qr-odd-contribution.md)
- [Counting the products $qr$: the even contribution](a4-pairs-reciprocal-sum-proof/counting-products-qr-even-contribution.md)
- [Counting the products $qr$: the odd contribution](a4-pairs-reciprocal-sum-proof/counting-products-qr-odd-contribution.md)
- [Reciprocal sums over intervals of ratio $e$](reciprocal-sums-over-intervals-of-ratio-e.md)
- [Tail of the reciprocal squares of the primes](prime-square-reciprocal-tail.md)

The remaining steps are specified under Expansion.

## Expansion

This node is still to be broken down. The steps of Nguyen and Pomerance's proof have their own pages
in [Steps for amicable pairs with a member in $\mathcal A_4$](a4-pairs-reciprocal-sum-proof/README.md).
What remains is the assembly of the stated contributions into the stated bound: the reduction from
the amicable numbers in $\mathcal A_4$ to those divisible by $q(2q - 1)$ or by $qr$ with
$r \ge 4q - 1$, without a multiplier for the partner; the contribution less than $0.0026$ of the
numbers divisible by $q(2q - 1)$, even above $e^{750}$ together with odd above $e^{1500}$, which the
source obtains from the counts on the products page, the bound for reciprocal sums over intervals of
ratio $e$ and a calculation it does not print; and the source's total of at most $0.0489$ for the
proposition's bound of $0.049$.

## Remarks

The node's earlier Expansion read:

"This node is still to be broken down. Nguyen and Pomerance take a prime $q > 31 L_k'$ dividing
$\gcd(n, n')$ and a prime power $r^a \,\|\, n$ with $q \mid \sigma(r^a)$; outside $\mathcal A_2$ this
forces $a = 1$ and $r \equiv -1 \pmod q$. They treat $r = 2q - 1$ with the linked tail bound and their
Lemma 2.2, and $r \ge 4q - 1$ with their Lemma 2.8 (the Brun–Titchmarsh inequality in the form of
Montgomery and Vaughan, their reference [14]), the linked tail bound and Lemma 2.2. The parts are
computed sums over $k \ge 750$ (even) and $k \ge 1500$ (odd), totalling at most $0.0489$. A good
expansion states Lemma 2.8 as an input and the computations."

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 4.1
  and its proof, pp. 1516–1517, with Lemma 2.8, p. 1507. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
