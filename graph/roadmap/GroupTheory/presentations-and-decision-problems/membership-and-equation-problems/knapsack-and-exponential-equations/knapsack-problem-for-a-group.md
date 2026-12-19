# Knapsack problem for a finitely generated group

The knapsack problem for a finitely generated group $G$ asks, given elements $g_1, \dots, g_n, g$ of $G$ as words, whether there are exponents $x_1, \dots, x_n$ with $g_1^{x_1} \cdots g_n^{x_n} = g$; the exponents range over the natural numbers or, in the integer version, over $\mathbb{Z}$.

Let $G$ be a [group](../../../group-basics/group.md). A *knapsack instance* in $G$ is a finite sequence of bases $g_1, \dots, g_n \in G$, $n \ge 0$, together with a target $g \in G$. It is *solvable* if there are natural numbers $x_1, \dots, x_n \ge 0$, one for each position, such that

$$g_1^{x_1} g_2^{x_2} \cdots g_n^{x_n} = g ,$$

the product taken in index order (for $n = 0$ the empty product is $1$). Let now $G$ be [generated](../../../group-basics/generated-subgroup.md) by a finite set $X$. The knapsack problem $\mathrm{KP}(G)$ is the decision problem

- input: words $g_1, \dots, g_n, g$ over $X \cup X^{-1}$, with $n$ part of the input, each standing for its value in $G$;
- question: is the knapsack instance formed by these values solvable?

The integer knapsack problem asks the same question with $x_1, \dots, x_n \in \mathbb{Z}$, a negative exponent being a power of the inverse. Mishchenko and Treier state the integer version for groups with solvable word problem, the setting of their results; the definition itself needs no such hypothesis. More generally, a system of exponent equations is a finite list of equations, each an ordered product of factors equal to $1$, where a factor is either a constant element of $G$ or a fixed base raised to the exponent of a variable; a variable may occur several times, within an equation and across equations. The problem of solving exponent equations asks whether one assignment of natural numbers to the variables satisfies every equation of the system.

## Sources

- P. Bergsträßer, M. Ganardi and G. Zetzsche, "A characterization of wreath products where knapsack is decidable", 38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021), Leibniz International Proceedings in Informatics (LIPIcs) 187 (2021), article 11, https://doi.org/10.4230/LIPIcs.STACS.2021.11; read in arXiv:2101.06132v1 (the knapsack problem and exponent equations as defined in the preliminaries of arXiv:2101.06132v1).
- A. Mishchenko and A. Treier, "Knapsack problem for nilpotent groups", Groups Complexity Cryptology 9 (2017), no. 1, https://doi.org/10.1515/gcc-2017-0006; read in arXiv:1606.08584v1 (introduction of arXiv:1606.08584v1, where the knapsack problem is stated with integer exponents for a group with solvable word problem).
