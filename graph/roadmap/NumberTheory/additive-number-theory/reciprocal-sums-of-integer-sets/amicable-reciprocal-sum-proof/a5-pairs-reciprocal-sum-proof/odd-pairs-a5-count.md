# Odd amicable pairs in $\mathcal A_5$: counting function

Notation is as in [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md): for an amicable
number $n$ with partner $n'$, $m = n/P(n)$ and $m' = n'/P(n')$, and $L(x) = \exp(\sqrt{\lceil \log x \rceil}/5)$.
Let $\nu > 1$, and for $t > e^{1499}$ let $N_0(t)$ be the number of odd amicable numbers $n \le t$ such that
$n, n' > e^{1499}$, neither $n$ nor $n'$ lies in $\mathcal A_0 \cup \mathcal A_1$, and
$m m' < (\nu - 1) n / (10 L(n))$. With $t' = (\nu - 1) t / (10 L(t))$,

$$
N_0(t) < 0.005944\,(t' + 1)(\log t' + 1.28).
$$

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

The pair count and the abundancy estimate are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance write $\{m, m'\} = \{m_1, m_2\}$ with
$h(m_1) < h(m_2)$, where $h(x) = \sigma(x)/x$; since $P(n) > n^{1/(4 \log\log n)} > 3 \cdot 10^{28}$ for these $n$,
the abundant member of the pair gives $h(m_2) > 2 - 10^{-28}$. Counting $m_1$ for each $m_2$ bounds $N_0(t)$ by
$\tfrac{t'}{2}$ times the sum of $1/m_2$ over odd $m_2 < t'$ with $h(m_2) > 2 - 10^{-28}$; they bound that sum, following
the proof of their Proposition 3.5 (p. 1514) with $j = 18$, by $\tfrac12 (\log t' + 1.28) \cdot 0.023773$. The
constant comes from the Euler-product evaluation in that proof, (3.11), which is not printed here. The step from
$\{m, m'\}$ back to $\{n, n'\}$ is the one Nguyen and Pomerance take, in the proof of their Proposition 3.4
(p. 1513), from Pomerance's earlier paper (their reference [17], step (v)). A good expansion states the
Proposition 3.5 estimate with its computation and that uniqueness step.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.2, pp. 1517–1518 (the bound for $N_0(t)$). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
