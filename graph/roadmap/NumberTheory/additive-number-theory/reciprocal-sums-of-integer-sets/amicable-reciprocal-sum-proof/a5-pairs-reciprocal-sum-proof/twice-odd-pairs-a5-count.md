# Amicable pairs with $m \equiv m' \equiv 2 \pmod 4$ and $5 \nmid m m'$ in $\mathcal A_5$: counting function

Notation is as in [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md): for an amicable
number $n$ with partner $n'$, $m = n/P(n)$ and $m' = n'/P(n')$, and $L(x) = \exp(\sqrt{\lceil \log x \rceil}/5)$.
For $t > e^{749}$ let $N_1(t)$ be the number of amicable numbers $n \le t$ with $n \equiv 2 \pmod 4$ such that
$n, n' > e^{749}$, neither $n$ nor $n'$ lies in $\mathcal A_0 \cup \mathcal A_1$, $3 \nmid m m'$, $5 \nmid m m'$ and
$m m' < 2n/(10 L(n))$. With $t' = t/(5 L(t))$,

$$
N_1(t) < 0.000247\, t' \log t' + 0.004746\, t'.
$$

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

The two partial counts and their constants are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance write $\{m, m'\} = \{m_1, m_2\}$ with
$h(m_1) < h(m_2)$, where $h(x) = \sigma(x)/x$, note $h(m_2) > 2 - 10^{-14}$, and split $N_1(t)$ into the part
$N_{1,0}(t)$ with $m_2 \le t'/100$ and the part $N_{1,1}(t)$ with $m_2 > t'/100$. Following the abundancy method of
their Proposition 3.5 (p. 1514) with $j = 35$, they obtain $N_{1,0}(t) < 0.000247\, t' \log t' - 0.000758\, t'$ and
$N_{1,1}(t) < 0.005504\, t'$. The constants $0.013343$, $0.438617$ and $0.825$ entering these bounds come from
computations that are not printed. A good expansion states those two bounds with their computations.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.2, pp. 1518–1519 (the bound for $N_1(t)$). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
