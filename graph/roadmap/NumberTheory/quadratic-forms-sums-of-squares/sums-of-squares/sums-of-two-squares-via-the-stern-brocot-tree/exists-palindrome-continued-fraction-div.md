# Perron's lemma

Let $p$ be a natural number with $p \equiv 1 \pmod 4$, and let $x_0$ be an integer
with $0 < x_0 < p/2$ and $x_0^2 \equiv -1 \pmod p$. Then there are positive integers
$q_0, q_1, \dots, q_m$ with $m + 1$ even and $q_i = q_{m-i}$ for every $i$ such that
$p / x_0 = [q_0; q_1, \dots, q_m] = q_0 + 1/(q_1 + 1/(\cdots + 1/q_m))$.

Since $x_0 < p/2$ forces $q_0 \ge 2$, such an expansion is the canonical continued fraction of
$p / x_0$ (the other expansion ends in $1$): the continued fraction of $p / x_0$ has an even
number of terms and is palindromic.

## Sources

- Hongshen Chua, *Binary Trees and Sum of Two Squares*, INTEGERS 26 (2026), Article A76, Lemma 1 (Perron). The source states the lemma for a prime $p$; the statement for every natural number $p \equiv 1 \pmod 4$ is derived here.
