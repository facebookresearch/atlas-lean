# Dimension of $V_\lambda$ from the Frobenius character formula

Let $n$ be a positive integer and let $\lambda = (\lambda_1, \dots, \lambda_p)$ be a [partition](young-diagrams-and-tableaux.md) of $n$ with $p$ parts; set $\lambda_j = 0$ for $j > p$. Let $N \ge p$ and put $l_j = \lambda_j + N - j$ for $j = 1, \dots, N$. Then the [Specht module](specht-module.md) $V_\lambda$ has dimension

$$\dim V_\lambda = \frac{n!}{l_1!\, l_2! \cdots l_N!} \prod_{1 \le i < j \le N} (l_i - l_j).$$

## Depends on

- [Partitions, Young diagrams and Young tableaux](young-diagrams-and-tableaux.md)
- [Specht module $V_\lambda$](specht-module.md)

## Proof depends on

- [Frobenius character formula for the Specht modules](frobenius-character-formula.md)

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.17, formula (5.17.1) and the derivation before it, p. 121.
- The same formula is formula (5), pp. 63–64, of the earlier lecture-notes version, arXiv:0901.0827v5.
