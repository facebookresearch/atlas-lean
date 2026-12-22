# The Karchmer–Raz–Wigderson composition conjecture for formula depth

For a Boolean function $f$, let $\mathsf{D}(f)$ be the least depth of a de Morgan formula computing $f$ on every input. Input and constant leaves have depth zero. Each binary AND, binary OR or unary NOT gate adds one to the maximum depth of its children.

For nonnegative integers $m,n$, let $f:\{0,1\}^m\to\{0,1\}$ and $g:\{0,1\}^n\to\{0,1\}$. The block composition $f\diamond g$ applies $g$ to each of $m$ consecutive blocks of $n$ bits and feeds the results to $f$ in order:

$$
(f\diamond g)(x_1,\dots,x_m)=f(g(x_1),\dots,g(x_m)),\qquad x_i\in\{0,1\}^n.
$$

A function of arity zero takes the empty tuple as its only input.

The **KRW conjecture** is that there exists a constant $C\in\mathbb{N}$ such that for every rational $\varepsilon>0$ there is an $N\in\mathbb{N}$ such that for all $m,n\ge N$, the fraction of ordered pairs $(f,g)$ satisfying

$$
\mathsf{D}(f\diamond g)+C<\mathsf{D}(f)+\mathsf{D}(g)
$$

is less than $\varepsilon$. Each pair of truth tables counts once, regardless of how many formulas compute the functions.

## Sources

- James Cook and Ian Mertz, "Tree Evaluation Is in Space O(log n · log log n)", STOC (2024), doi:10.1145/3618260.3649664; ECCC TR23-174 (§6.1, Conjecture 1).
