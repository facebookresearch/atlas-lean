# Amicable pairs with $m \equiv m' \equiv 2 \pmod 4$ and $5 \mid m m'$ in $\mathcal A_5$: counting function

Notation is as in [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md): for an amicable
number $n$ with partner $n'$, $m = n/P(n)$ and $m' = n'/P(n')$, and $L(x) = \exp(\sqrt{\lceil \log x \rceil}/5)$.
For $t > e^{749}$ let $N_2(t)$ be the number of amicable pairs $\{n, n'\}$ with $n \le t$, $n, n' > e^{749}$,
neither $n$ nor $n'$ in $\mathcal A_0 \cup \mathcal A_1$, $m \equiv m' \equiv 2 \pmod 4$, $3 \nmid m m'$,
$5 \mid m m'$ and $m m' < 2n/(10 L(n))$. With $t' = t/(5 L(t))$,

$$
N_2(t) < \frac{1}{200}\, t' \log t' + 0.004115\, t'.
$$

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

The two double sums and their constants are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance bound $N_2(t)$ by two double sums, according to
which of $m, m'$ is divisible by $5$, with the smaller factor at most $\sqrt{t'/2}$, and evaluate the inner and outer
sums with harmonic-type estimates over residue classes modulo $30$ that involve Euler's constant $\gamma$ and the
constants $0.4142$ and $0.4387$; those estimates are printed without derivation. A good expansion states the
restricted harmonic-sum estimates with their proofs and carries out the two double sums.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.2, p. 1520 (the bound for $N_2(t)$). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
