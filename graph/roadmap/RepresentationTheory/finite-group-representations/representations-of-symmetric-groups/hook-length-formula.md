# Hook length formula for the dimension of $V_\lambda$

Let $\lambda = (\lambda_1, \dots, \lambda_p)$ be a [partition](young-diagrams-and-tableaux.md) of a positive integer $n$, with Young diagram $Y_\lambda$ whose squares are the $(i, j)$ with $1 \le j \le p$ and $1 \le i \le \lambda_j$ (column $i$, row $j$). The *hook* of the square $(i, j)$ consists of the squares $(i', j')$ of $Y_\lambda$ with either $j' = j$ and $i' \ge i$, or $i' = i$ and $j' \ge j$: the square itself, the squares to its right in its row and the squares below it in its column. Its number of squares, written $h(i, j)$ here, is the [hook length](../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/hook-length.md) of the square (that page indexes cells by row first, counting from $0$). Then the [Specht module](specht-module.md) $V_\lambda$ has dimension

$$\dim V_\lambda = \frac{n!}{\prod_{(i, j) \,:\, i \le \lambda_j} h(i, j)},$$

the product running over all squares of $Y_\lambda$.

## Depends on

- [Partitions, Young diagrams and Young tableaux](young-diagrams-and-tableaux.md)
- [Hook length of a cell](../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/hook-length.md)
- [Specht module $V_\lambda$](specht-module.md)

## Proof depends on

- [Dimension of $V_\lambda$ from the Frobenius character formula](dimension-formula.md)

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.17, pp. 121–122 and Theorem 5.17.1, p. 122.
- P. Etingof et al., *Introduction to Representation Theory*, arXiv:0901.0827v5, Theorem 4.53, p. 64.
- Y. Zhao, [*Young Tableaux and the Representations of the Symmetric Group*](https://yufeizhao.com/research/youngtab-hcmr.pdf), Harvard College Mathematics Review 2.2, §4.4, Definition 24 and Theorem 25, p. 40 (hooks and the dimension of a Specht module).
