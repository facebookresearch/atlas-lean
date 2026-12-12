# The remaining large amicable numbers

Let $\mathcal A_0, \ldots, \mathcal A_7$ be as in
[the Nguyen–Pomerance subfamilies](nguyen-pomerance-subfamilies.md). The sum of $1/n$ over the
amicable numbers $n$ such that $n$ and $n'$ are both greater than $e^{750}$ in the even case and both
greater than $e^{1500}$ in the odd case, and neither $n$ nor $n'$ lies in any $\mathcal A_j$, is less
than $9.879$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Tail of the reciprocal squares of the primes](prime-square-reciprocal-tail.md)

The other estimates and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance write $n = pm$ and $n' = p'm'$ with
$p > p'$, take $r = P(\sigma(m)) > 100 L(n)$ and the prime powers $q^\alpha \,\|\, m$ and
$q'^{\alpha'} \,\|\, n'$ with $r$ dividing $\sigma(q^\alpha)$ and $\sigma(q'^{\alpha'})$; outside
$\mathcal A_2$ and $\mathcal A_4$ this gives $\alpha = \alpha' = 1$, $q \equiv q' \equiv -1 \pmod r$
and a congruence placing $p$ in one residue class modulo $q'$. They sum over $p$ with their Lemma 2.8
(the Brun–Titchmarsh inequality in the form of Montgomery and Vaughan, their reference [14]), over
$m_1 = m/q$ with their Lemma 2.4, over $q'$ and $q$ with Lemma 2.8 again, and over $r$ with the linked
tail bound. The computed sums are less than $1.5215$ (odd, $1500 \le k \le 5000$), $0.0082$ (odd,
beyond) and $8.3484$ (even, $k \ge 750$), in total less than $9.879$. A good expansion states
Lemmas 2.4 and 2.8 as inputs and the computations.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, §5, pp. 1523–1525,
  with Lemmas 2.4 and 2.8, pp. 1505 and 1507. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
