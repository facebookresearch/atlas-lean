# Partitions, Young diagrams and Young tableaux

Let $n$ be a positive integer. A *partition* $\lambda$ of $n$ is an expression

$$n = \lambda_1 + \lambda_2 + \cdots + \lambda_p$$

of $n$ as a sum of positive integers with $\lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_p$; the $\lambda_j$ are its parts and $p$ is its number of parts.

The *Young diagram* $Y_\lambda$ of $\lambda$ is the union, over $j = 1, \dots, p$, of the rectangles

$$\{(x, y) \in \mathbb{R}^2 : 0 \le x \le \lambda_j,\ -j \le y \le -j + 1\}$$

in the coordinate plane. It is made of $n$ unit squares: for $1 \le j \le p$ and $1 \le i \le \lambda_j$, the square $(i, j)$ is $\{(x, y) : i - 1 \le x \le i,\ -j \le y \le -j + 1\}$, so that $i$ indexes the column (from the left) and $j$ the row (from the top). Here $Y_\lambda$ has $p$ rows, and row $j$ has $\lambda_j$ squares.

A *Young tableau* of shape $\lambda$ is a filling of the $n$ squares of $Y_\lambda$ with the numbers $1, \dots, n$, each used exactly once. The tableau $T_\lambda$ is the one filled in increasing order from left to right along each row, the rows taken from top to bottom.

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.12, Definition 5.12.1 (p. 112) and the following paragraph (p. 113).
- P. Etingof et al., *Introduction to Representation Theory*, arXiv:0901.0827v5, Definition 4.35 and following paragraph, p. 58.
- A. Savage, [*Modern Group Theory*](https://alistairsavage.ca/mat5145/notes/MAT5145-Modern_group_theory.pdf), Fall 2017, §§3.1.2–3.1.3, pp. 81–82 (diagrams and tableaux; positions are ordered by row, then column, rather than column, then row as here), and §3.1.4, p. 85 (the row-by-row filling).
