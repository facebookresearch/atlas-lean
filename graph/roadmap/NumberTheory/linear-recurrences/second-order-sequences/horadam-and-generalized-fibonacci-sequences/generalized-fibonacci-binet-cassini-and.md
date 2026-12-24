# Binet, Cassini, mixed identity and ratio limit for generalized Fibonacci sequences

Let $p \ge 1$, $a \ge 0$ and $b > 0$ be integers, let $m$ be any integer (the source assumes $m \ge 0$; the case of negative $m$ is derived here), and let $n \ge 0$ be an integer.
Let $W, F : \mathbb{Z} \to \mathbb{R}$ satisfy $W_0 = a$, $W_1 = b$, $F_0 = 0$, $F_1 = 1$,
$W_{k+2} = p W_{k+1} + W_k$ and $F_{k+2} = p F_{k+1} + F_k$ for every integer $k$. Put
$s = \sqrt{p^2 + 4}$, $\alpha = (p + s)/2$ and $\beta = (p - s)/2$. Then
$W_n = \frac{b - a \beta}{s} \alpha^n + \frac{a \alpha - b}{s} \beta^n$,
$F_{m-2} W_{n-2} - F_{m-3} W_{n-1} = (-1)^{m-1} W_{n-m+1}$,
$W_n W_{n+2} - W_{n+1}^2 = (-1)^n (a^2 + p a b - b^2)$, and $W_{k+1}/W_k$ tends to $\alpha$ as
$k \to \infty$ through the natural numbers.

Here $a^2 + pab - b^2$ is the source's $\Delta$. The four parts also hold separately under weaker
hypotheses; in particular the mixed identity holds for all integers $m$ and $n$.

## Sources

- Abdelhak Taane, Ihab-Eddine Djellas, and Mohammed Mekkaoui, "Total Positivity of Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers," Journal of Integer Sequences 29 (2026), Article 26.2.5, https://cs.uwaterloo.ca/journals/JIS/VOL29/Djellas/djellas7.html
