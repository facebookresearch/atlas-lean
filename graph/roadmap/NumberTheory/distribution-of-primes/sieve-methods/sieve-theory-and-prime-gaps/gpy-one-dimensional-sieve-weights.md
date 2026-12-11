# Goldston–Pintz–Yıldırım one-dimensional Selberg sieve weights

Let $\mathcal{H} = \{h_1, \dots, h_k\} \subset \mathbb{Z}$ be an admissible finite set of $k \ge 2$ distinct integers, let $R \ge 2$ be a real truncation level, and let $\ell \in \mathbb{Z}_{\ge 0}$ be an integer smoothing parameter. For every integer $n \in \mathbb{Z}$, write $P_{\mathcal{H}}(n) := \prod_{i=1}^k (n + h_i)$, and define the Goldston–Pintz–Yıldırım (GPY) one-dimensional Selberg sieve divisor weights for $d \in \mathbb{Z}_{\ge 1}$ by

$$
\lambda_d := \begin{cases} \dfrac{\mu(d)}{(k + \ell)!} \left(\log \dfrac{R}{d}\right)^{k + \ell} & \text{if } d \le R, \\ 0 & \text{if } d > R, \end{cases}
$$

and the corresponding nonnegative GPY detection weights by

$$
\Lambda_R(n; \mathcal{H}, \ell) := \sum_{d \mid P_{\mathcal{H}}(n)} \lambda_d,
\qquad
w_n := \bigl(\Lambda_R(n; \mathcal{H}, \ell)\bigr)^2 \ge 0.
$$

## Sources

- D. A. Goldston, J. Pintz, and C. Y. Yıldırım, *Primes in tuples I*, [Ann. of Math. (2) 170 (2009), no. 2, 819–862](https://doi.org/10.4007/annals.2009.170.819), Section 2, (2.1), (2.8) and (2.13); Section 3, (3.1)–(3.3).
