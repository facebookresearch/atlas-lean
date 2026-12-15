# The Fibonacci fundamental system spans the solutions

Let $R$ be a commutative ring, let
$k_1, k_2 \in R$ and let $p, s$ be natural numbers. For $1 \le j \le s + p$ let $v^{(j)}$ be the
solution of the Padovan–Perrin recurrence with parameters $k_1, k_2, p, s$ whose initial values
are $v^{(j)}(n) = 1$ if $n + 1 = j$ and $v^{(j)}(n) = 0$ otherwise, for $n < s + p$. Then the
submodule of $R^{\mathbb{N}}$ formed by all solutions of this recurrence is the submodule spanned
by $v^{(1)}, \dots, v^{(s+p)}$. Here the recurrence is `padovanPerrinRecurrence`, of order
$s + p$: for $s > 0$ it is the source's $v_n = k_1 v_{n-s} + k_2 v_{n-s-p}$, for
$s = 0 < p$ it reads $v_{n+p} = k_2 v_n$, and for $s = p = 0$ it has order $0$, so only the zero
sequence solves it.

## Sources

- Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino, *On a Model of ([k]; p; s)-Generalized Padovan–Perrin and Fibonacci Fundamental System*, INTEGERS 24 (2024), Article A49, Corollary 1.
