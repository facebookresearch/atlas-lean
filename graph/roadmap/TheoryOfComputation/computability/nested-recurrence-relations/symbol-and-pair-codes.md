# Symbol and ordered-pair codes for a reverse tag system

Let $\Sigma=\{s_1,\ldots,s_t\}$ be a finite alphabet enumerated without repetition. The following map $\alpha$ on the disjoint union of its symbols and its ordered pairs of symbols is injective:

$$
\begin{aligned}
\alpha(s_i)&=4^{i+1}+2,\\
\alpha(s_i,s_j)&=2\alpha(s_i)+\alpha(s_j)
               =2^{2i+3}+2^{2j+2}+6
               \qquad (1\leq i,j\leq t).
\end{aligned}
$$

## Depends on

This node has no prerequisites.

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), §5, definition of $\alpha$ and the binary-representation argument immediately before equation (5).
