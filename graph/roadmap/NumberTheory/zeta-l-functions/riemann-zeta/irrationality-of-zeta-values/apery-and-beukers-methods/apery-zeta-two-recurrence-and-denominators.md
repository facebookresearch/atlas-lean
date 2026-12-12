# Apéry's recurrence, Casoratian, and denominator bound for $\zeta(2)$

Both Apéry sequences $u_n = b_n^{(2)}$ and $u_n = a_n^{(2)}$ for $\zeta(2)$ satisfy the second-order linear recurrence

$$
(n + 1)^2 u_{n+1} - (11 n^2 + 11 n + 3) u_n - n^2 u_{n-1} = 0
$$

for every integer $n \ge 1$. Consequently, their Casoratian satisfies

$$
b_n^{(2)} a_{n+1}^{(2)} - b_{n+1}^{(2)} a_n^{(2)} = \frac{5 (-1)^n}{(n + 1)^2}
$$

for every $n \ge 0$, the ratios $a_n^{(2)} / b_n^{(2)}$ converge to $\zeta(2)$, and $d_n^2 a_n^{(2)} \in \mathbb{Z}$ for all $n \ge 0$, where $d_n = \operatorname{lcm}\{1, \dots, n\}$ (with $d_0 = 1$).

For example, at $n = 1$ the recurrence checks as $2^2 \cdot 19 - (11 + 11 + 3) \cdot 3 - 1^2 \cdot 1 = 76 - 75 - 1 = 0$ and $2^2 \cdot (125/4) - 25 \cdot 5 - 1^2 \cdot 0 = 125 - 125 = 0$, while $d_2^2 a_2^{(2)} = 2^2 \cdot (125/4) = 125 \in \mathbb{Z}$.

## Depends on

- [Apéry sequences for $\zeta(2)$](apery-zeta-two-sequences.md)
- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)

## Proof depends on

- [Apéry sequences for $\zeta(2)$](apery-zeta-two-sequences.md)
- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)

## Proof route

Verify the recurrence for $b_n^{(2)}$ and $a_n^{(2)}$ by creative telescoping (explicit rational-certificate telescoping in $k$) or via Beukers's double integral representation. Multiplying the recurrence for $a_n^{(2)}$ by $b_n^{(2)}$ and subtracting that for $b_n^{(2)}$ multiplied by $a_n^{(2)}$ yields $(n+1)^2 (b_n^{(2)} a_{n+1}^{(2)} - b_{n+1}^{(2)} a_n^{(2)}) = -n^2 (b_{n-1}^{(2)} a_n^{(2)} - b_n^{(2)} a_{n-1}^{(2)})$, which telescopes from $b_0^{(2)} a_1^{(2)} - b_1^{(2)} a_0^{(2)} = 5$ to the Casoratian identity. Summing the alternating Casoratian increments $a_{n+1}^{(2)}/b_{n+1}^{(2)} - a_n^{(2)}/b_n^{(2)} = 5(-1)^n / ((n+1)^2 b_n^{(2)} b_{n+1}^{(2)})$ shows convergence to $2 \sum_{m=1}^{\infty} (-1)^{m-1}/m^2 = \zeta(2)$, while divisibility $m \binom{k}{m} \mid d_n$ and $m \binom{n}{m} \mid d_n$ clears denominators of $a_n^{(2)}$ by $d_n^2$.

## Sources

- R. Apéry, [*Irrationalité de $\zeta(2)$ et $\zeta(3)$*](https://www.numdam.org/item/AST_1979__61__11_0/), *Astérisque* 61 (1979), pp. 11–13, p. 11.
- A. van der Poorten, [*A proof that Euler missed … Apéry's proof of the irrationality of $\zeta(3)$*](https://doi.org/10.1007/BF03028234), *The Mathematical Intelligencer* 1 (1979), no. 4, pp. 195–203, §9.
