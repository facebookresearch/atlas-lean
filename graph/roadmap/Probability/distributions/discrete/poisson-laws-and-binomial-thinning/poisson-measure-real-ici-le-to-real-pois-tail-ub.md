# Fixed-point upper bound for Poisson tails

A natural number $u$ stands for the real number $u / 2^{30}$. For natural numbers $a$ and $i$, write $\alpha = a / 2^{30}$. The function $\mathrm{poisTailUb}$ maps $a$ and $i$ to a natural number computed with natural-number arithmetic only: $2^{30}$ (standing for $1$) for $i = 0$, $0$ for $a = 0 < i$, and otherwise the smaller of two bounds, each with its operations rounded towards the safe side: $1 - e^{-\alpha} \sum_{j < i} \alpha^j / j!$ when $i \le 35$ and $\alpha \le 15$, and $1$ otherwise; and the sum of the first five terms of $\sum_{j \ge i} \alpha^j / j!$ plus a geometric bound on the remaining terms, divided by a lower bound of $e^{\alpha}$, when $\alpha < i + 5$ and the ratio $\alpha / (i + 5)$ rounds below $1$, and $1$ otherwise.

Let $r \ge 0$ be a real number and $a, i$ natural numbers with $r \le a / 2^{30}$, and let $K$ have the Poisson law with mean $r$. Then

$$\Pr(K \ge i) \le \mathrm{poisTailUb}(a, i) / 2^{30}.$$
