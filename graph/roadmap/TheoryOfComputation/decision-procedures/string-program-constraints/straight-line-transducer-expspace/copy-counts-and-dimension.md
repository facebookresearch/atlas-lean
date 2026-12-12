# Copy counts and dimension of a straight-line constraint

The dimension of a straight-line constraint is the largest number of pieces assigned to any one variable by the concatenation-elimination construction. It depends on the syntax, not on a solution or on the lengths of its words.

Let $\varphi$ be a straight-line constraint over a finite alphabet, with a positive number of operands in every concatenation (an empty concatenation is instead a regular test for the empty word). Define the positive integer $d_x$ for each variable $x$ in input-before-output order. Give $x$ the count $1$ if it has no defining assignment, including when it occurs only in a regular test. If $x = y_1 \cdots y_k$, set $d_x = \sum_{j=1}^k d_{y_j}$. The sum is over occurrences on the right-hand side: if $x = y y$, it equals $2d_y$. If $x = R(y)$ for a transducer $R$, set $d_x = d_y$. Variables with no dependency on one another may be visited in either order; the counts use only earlier values. The dimension $D(\varphi)$ is $\max_x d_x$ (take it to be $0$ if there are no variables).

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 4.2.1, Step 2 (the source’s $\max_x$), and Section 4.2.2 (the definition of dimension).
