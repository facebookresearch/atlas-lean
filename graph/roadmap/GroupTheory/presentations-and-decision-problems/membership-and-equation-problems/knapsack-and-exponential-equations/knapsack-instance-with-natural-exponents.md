# Solvable knapsack instance with natural exponents

Let $G$ be a group and $n \in \mathbb{N}$. A knapsack instance consists of elements $g_1, \dots, g_n \in G$, the bases, and a target $g \in G$. It is *solvable with natural exponents* if there are natural numbers $x_1, \dots, x_n \ge 0$ such that

$$
g_1^{x_1} g_2^{x_2} \cdots g_n^{x_n} = g .
$$

The factors are multiplied in this order, and each position has its own exponent, also when a base is repeated. For $n = 0$ the product is $1$.

## Sources

- P. Bergsträßer, M. Ganardi and G. Zetzsche, "A characterization of wreath products where knapsack is decidable", 38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021), Leibniz International Proceedings in Informatics (LIPIcs) 187 (2021), article 11, https://doi.org/10.4230/LIPIcs.STACS.2021.11; Section 2 of arXiv:2101.06132v1 (the knapsack problem).
