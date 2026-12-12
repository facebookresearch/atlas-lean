# Subdeterminant bound for minimal positive solutions

Let $A$ be an $m\times r$ integer matrix with $r\ge 1$, let $b\in\mathbb Z^m$, and write $I_r$ for the $r\times r$ identity matrix. Suppose $M$ bounds the absolute determinant of every square submatrix of the stacked coefficient matrix

$$
\begin{pmatrix} A \\ I_r \end{pmatrix}.
$$

Let $q$ be a positive integer solution of $Aq=b$ that is minimal in the componentwise order: no distinct positive integer solution $q'$ satisfies $q'_j\le q_j$ for all $j$. Put $w=\sum_{i=1}^m |b_i|+r$. Then

$$
q_j\le (w+r)M\qquad(1\le j\le r).
$$

This is the application of Claim 5 to $Ax=b$, $I_rx\ge \mathbf 1$, where $\mathbf 1$ is the vector of $r$ ones. The right-hand sides contribute to $w$, not to the matrix whose minors are bounded.

## Depends on

None.

## Proof depends on

- [The mixed-system estimate behind the subdeterminant bound](mixed-system-minimal-solution-estimate.md)

## Sources

- Artur Jeż, [Recompression: A Simple and Powerful Technique for Word Equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016). [arXiv:1203.3705v3, §8, Claim 5 and the paragraph immediately following it, p. 34](https://arxiv.org/pdf/1203.3705v3#page=34), applied to system (5).
