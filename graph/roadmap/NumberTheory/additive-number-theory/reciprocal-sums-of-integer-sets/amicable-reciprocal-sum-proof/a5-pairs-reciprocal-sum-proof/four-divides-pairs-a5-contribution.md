# Amicable pairs with $4 \mid m, m'$ in $\mathcal A_5$: contribution

With $\mathcal A_5$, $m$ and $m'$ as in [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md),
the sum of $1/n + 1/n'$ over the amicable pairs $\{n, n'\}$ with $n \equiv n' \equiv 0 \pmod 4$, at least one member
in $\mathcal A_5$ and at least one member greater than $e^{750}$, is less than $1.5311$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

The five subcases and their computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance split by the $2$-adic valuations: (1)
$v_2(m) = v_2(m') = 2$; (2) $\{v_2(m), v_2(m')\} = \{2, 3\}$; (3) $\{v_2(m), v_2(m')\} = \{2, 4\}$; (4) one valuation
$2$ and the other at least $5$; (5) both at least $3$. Throughout $3, 7 \nmid m m'$; $5 \nmid m m'$ in case (2) since
$5 \mid \sigma(n) = \sigma(n')$, in cases (4) and (5) by three products of $s(a)/a$ that exceed $1$, and in the part of
case (3) where $v_2(m) = 2$. The multiplier is $7/3$ in cases (1)–(4) and $15/7$ in case (5). With the method used for
the case $2 \parallel m, m'$, $5 \mid m m'$, they state the five contributions $0.5175$, $0.3312$, $0.2329$,
$0.1656$ and $0.2839$, adding to $1.5311$; the counting functions and computations behind the five values are not
printed. The counting also rests on the pair $\{m, m'\}$ determining $\{n, n'\}$ (their reference [17], step (v);
quoted in the proof of their Proposition 3.4, p. 1513). A good expansion states each subcase's counting bound and
computed series.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.2, p. 1520 (the case $4 \mid m, m'$). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
