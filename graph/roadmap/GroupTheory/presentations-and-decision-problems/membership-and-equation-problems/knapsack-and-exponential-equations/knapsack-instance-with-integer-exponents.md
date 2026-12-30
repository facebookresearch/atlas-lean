# Solvable knapsack instance with integer exponents

Let $G$ be a group and $n \in \mathbb{N}$. A knapsack instance with bases $g_1, \dots, g_n \in G$ and target $g \in G$ is *solvable with integer exponents* if there are integers $x_1, \dots, x_n$ such that

$$
g_1^{x_1} g_2^{x_2} \cdots g_n^{x_n} = g ,
$$

where a negative power of $g_i$ is a power of $g_i^{-1}$. The factors are multiplied in this order, and each position has its own exponent. For $n = 0$ the product is $1$. With [natural exponents](knapsack-instance-with-natural-exponents.md) the same equation is asked for $x_i \ge 0$ only.

## Remarks

The source's claims beyond the statement above. Mishchenko and Treier state the problem for groups with solvable word problem, the setting of their results (introduction of arXiv:1606.08584v1); the definition here needs no such hypothesis.

## Sources

- A. Mishchenko and A. Treier, "Knapsack problem for nilpotent groups", Groups Complexity Cryptology 9 (2017), no. 1, https://doi.org/10.1515/gcc-2017-0006; introduction of arXiv:1606.08584v1 (the knapsack problem with integer exponents).
