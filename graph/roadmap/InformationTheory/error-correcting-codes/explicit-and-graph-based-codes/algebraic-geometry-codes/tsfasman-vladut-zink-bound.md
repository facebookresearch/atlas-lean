# Tsfasman–Vlăduț–Zink asymptotic code bound

For any prime power $q$ with Ihara constant $A(q) > 1$, algebraic geometry codes over $\mathbb{F}_q$ achieve asymptotic rate $R(\delta) \ge 1 - \delta - 1/A(q)$ for $0 \le \delta \le 1 - 1/A(q)$; for square $q \ge 49$ this strictly surpasses the Gilbert–Varshamov bound.

Let $q$ be a prime power and let $A(q) = \limsup_{g \to \infty} N_q(g)/g$ denote Ihara's constant. Let $\alpha_q(\delta) = \limsup_{n \to \infty} \frac{1}{n} \log_q M_q(n, \lfloor \delta n \rfloor)$ be the asymptotic maximum rate of $q$-ary codes of relative minimum distance $\delta \in [0, 1]$.

1. **Asymptotic AG code bound (Tsfasman–Vlăduț–Zink):** If $A(q) > 1$, then for every $\delta \in [0, 1 - 1/A(q)]$, there exists a sequence of $\mathbb{F}_q$-linear algebraic geometry codes of lengths $n_i \to \infty$, rates $R_i$, and relative minimum distances $\delta_i$ satisfying $\liminf R_i \ge 1 - \delta - 1/A(q)$ and $\liminf \delta_i \ge \delta$, hence

$$
\alpha_q(\delta) \ge 1 - \delta - \frac{1}{A(q)}.
$$

2. **Beating the Gilbert–Varshamov bound:** Since $A(q) = \sqrt{q} - 1$ whenever $q$ is a square prime power (via modular curves or the Garcia–Stichtenoth tower), for every square prime power $q \ge 49$ there is a nonempty open interval $(\delta_1, \delta_2) \subset (0, 1 - 1/q)$ on which

$$
1 - \delta - \frac{1}{\sqrt{q} - 1} > 1 - H_q(\delta),
$$

where $H_q(\delta) = \delta \log_q(q - 1) - \delta \log_q \delta - (1 - \delta) \log_q(1 - \delta)$ is the $q$-ary entropy function.

## Depends on

- [Goppa dimension and minimum distance bound for algebraic geometry codes](goppa-dimension-and-distance-bound.md)
- [Gilbert–Varshamov bound for linear codes](../../bounds-on-code-size/exists-linear-code-finrank-eq.md)
- [Abstract Ihara constant of a sequence](../../../../NumberTheory/function-fields/ihara-constant/ihara-constant-of.md)

## Proof depends on

- [Goppa dimension and minimum distance bound for algebraic geometry codes](goppa-dimension-and-distance-bound.md)
- [Gilbert–Varshamov bound for linear codes](../../bounds-on-code-size/exists-linear-code-finrank-eq.md)

## Expansion

Break down into: (1) choosing a sequence of function fields $F_i/\mathbb{F}_q$ with $g_i \to \infty$ and $N(F_i)/g_i \to A(q)$ (using one rational place $P_\infty$ for $G = m P_\infty$ and the remaining $n_i = N(F_i) - 1$ places for $D$); (2) passing to the limit in $k_i/n_i + d_i/n_i \ge 1 + (1 - g_i)/n_i$; (3) calculus verification that the line $1 - \delta - 1/(\sqrt{q} - 1)$ crosses above the $q$-ary GV curve $1 - H_q(\delta)$ whenever $\sqrt{q} \ge 7$.

## Sources

- M. A. Tsfasman, S. G. Vlăduț, and Th. Zink, "Modular curves, Shimura curves, and Goppa codes, better than Varshamov–Gilbert bound", *Mathematische Nachrichten* **109** (1982), 21–28, [doi:10.1002/mana.19821090103](https://doi.org/10.1002/mana.19821090103).
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Theorem 8.4.7 and Corollary 8.4.9.
