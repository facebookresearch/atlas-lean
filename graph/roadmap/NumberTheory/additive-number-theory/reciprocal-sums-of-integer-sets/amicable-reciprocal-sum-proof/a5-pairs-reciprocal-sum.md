# Amicable pairs with a member in $\mathcal A_5$

Let $\mathcal A_5$ be as in [the Nguyen–Pomerance subfamilies](nguyen-pomerance-subfamilies.md): the
amicable numbers $n$ with neither $n$ nor $n'$ in $\mathcal A_j$ for $j < 5$ and with
$m m' \le n/(10 L(n))$. The sum of $1/n$ over the amicable numbers $n$ such that at least one of
$n, n'$ is greater than $e^{1500}$ in the odd case and greater than $e^{750}$ in the even case, and at
least one of $n, n'$ lies in $\mathcal A_5$, is at most $3.469$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Odd amicable pairs in $\mathcal A_5$: contribution](a5-pairs-reciprocal-sum-proof/odd-pairs-a5-contribution.md)
- [Amicable pairs with $m \equiv m' \equiv 2 \pmod 4$ and $5 \nmid m m'$ in $\mathcal A_5$: contribution](a5-pairs-reciprocal-sum-proof/twice-odd-pairs-a5-contribution.md)
- [Amicable pairs with $m \equiv m' \equiv 2 \pmod 4$ and $5 \mid m m'$ in $\mathcal A_5$: contribution](a5-pairs-reciprocal-sum-proof/twice-odd-five-pairs-a5-contribution.md)
- [Amicable pairs with $4 \mid m, m'$ in $\mathcal A_5$: contribution](a5-pairs-reciprocal-sum-proof/four-divides-pairs-a5-contribution.md)
- [Odd amicable pairs in $\mathcal A_5$: counting function](a5-pairs-reciprocal-sum-proof/odd-pairs-a5-count.md)
- [Amicable pairs with $m \equiv m' \equiv 2 \pmod 4$ and $5 \nmid m m'$ in $\mathcal A_5$: counting function](a5-pairs-reciprocal-sum-proof/twice-odd-pairs-a5-count.md)
- [Amicable pairs with $m \equiv m' \equiv 2 \pmod 4$ and $5 \mid m m'$ in $\mathcal A_5$: counting function](a5-pairs-reciprocal-sum-proof/twice-odd-five-pairs-a5-count.md)

Following Nguyen and Pomerance (pp. 1517–1520), the pairs counted here fall into the three cases $m, m'$ odd,
$m \equiv m' \equiv 2 \pmod 4$ and $m \equiv m' \equiv 0 \pmod 4$, by the case reduction under Expansion; the
second case splits according to whether $5 \mid m m'$. The sum is at most the sum of the four contribution bounds
above.

## Expansion

This node is still to be broken down. The reduction to the three cases rests on the proof of Nguyen and
Pomerance's Proposition 3.4 (p. 1513): there the members are written $n = pm$, $n' = p'm'$ with $p, p'$ their largest
prime factors, and the step that the pair $\{m, m'\}$ determines the pair $\{n, n'\}$ is taken from Pomerance's
earlier paper (their reference [17], step (v)). A good expansion states that reduction and the uniqueness step from
a source, or proves them.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 4.2
  and its proof, pp. 1517–1520. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
