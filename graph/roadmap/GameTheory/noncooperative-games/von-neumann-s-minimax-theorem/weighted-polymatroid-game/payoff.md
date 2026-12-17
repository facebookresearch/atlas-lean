# Expected payoff for a lottery on coordinates

Let $E$ be finite, $w,x\in\mathbb R^E$, and $p$ a probability vector on $E$ (nonnegative
entries summing to $1$). The maximizer receives $w_i x_i$ when the minimizer draws coordinate
$i$, so the expected receipt is $\sum_{i\in E} p_i w_i x_i$. The expression needs neither
positive weights nor base feasibility of $x$; a lottery cannot exist on an empty $E$.

## Sources

- Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988; open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3), 17 October 2021, §2.2, p. 6. This uses coordinate probabilities rather than weighted direction vectors, and defines the expression also for arbitrary real $w,x$.
