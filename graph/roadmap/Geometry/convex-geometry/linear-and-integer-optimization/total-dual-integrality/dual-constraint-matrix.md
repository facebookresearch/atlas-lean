# Total unimodularity of the dual constraint matrix

Let $m,n\ge 0$ be integers and let $A\in\mathbb R^{m\times n}$ be totally unimodular. Then the following $(m+2n)\times m$ matrix is totally unimodular as well, where $I_m$ is the identity matrix of order $m$:

$$
D=\begin{pmatrix}
-I_m\\
A^{\mathsf T}\\
-A^{\mathsf T}
\end{pmatrix}.
$$

For $c\in\mathbb R^n$ and $y\in\mathbb R^m$, the three blocks of $Dy\le (0,c,-c)$ express $y\ge 0$ and the two inequalities making up $A^{\mathsf T}y=c$.

## Depends on

- [Totally unimodular matrix](totally-unimodular-matrix.md)

## Proof depends on

- [Adjoining signed coordinate rows preserves total unimodularity](adjoining-signed-coordinate-rows.md): for the identity block, up to row order.

## Sources

- A. Schrijver, [*A Course in Combinatorial Optimization*](https://homepages.cwi.nl/~lex/files/dict.pdf), CWI and University of Amsterdam, 23 March 2017, §8.2, Corollary 8.1b and its proof, (16)–(17), p. 135.
