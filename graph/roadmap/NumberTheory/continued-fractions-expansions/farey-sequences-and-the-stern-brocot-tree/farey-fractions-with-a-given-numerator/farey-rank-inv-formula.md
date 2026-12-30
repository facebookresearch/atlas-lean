# Rank of a unit fraction in a Farey sequence

Let $k$ and $n$ be natural numbers with
$0 < k$, let $q = \lfloor n/k \rfloor$, and let $\{n/d\} = (n \bmod d)/d$ denote the fractional
part. Then

$$I_n(1/k) = n \sum_{j=1}^{q} \frac{\varphi(j)}{j} - k \sum_{j=1}^{q} \varphi(j) -
\sum_{j=1}^{q} \sum_{d \mid j} \mu(d) \left\{\frac{n}{d}\right\},$$

where $I_n(x)$ counts the fractions $r$ of the Farey sequence of order $n$ with $0 < r < x$,
$\varphi$ is Euler's totient function, and $\mu$ is the Möbius function. The case $n < k$ (where
$q = 0$ and both sides are $0$) is derived here.

## Sources

- Rogelio Tomás García, "Farey Fractions with Equal Numerators and the Rank of Unit Fractions", INTEGERS 24 (2024), Article A63, Theorem 2.
