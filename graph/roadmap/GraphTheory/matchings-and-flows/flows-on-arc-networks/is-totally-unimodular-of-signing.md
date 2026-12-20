# A signing criterion for total unimodularity

Let $A$ be a matrix over a commutative ring
whose entries are $0$, $1$ or $-1$ and each of whose columns has at most two nonzero entries:
for any rows $i_1, i_2, i_3$ at which column $j$ is nonzero, two of them are equal. Let $s$ assign
$1$ or $-1$ to each row so that $s_{i_1} A_{i_1 j} + s_{i_2} A_{i_2 j} = 0$ for every column $j$
and any two distinct rows $i_1, i_2$ at which column $j$ is nonzero. Then $A$ is totally
unimodular: every square submatrix of $A$ has determinant $0$, $1$ or $-1$.

## Sources

- derived here, by the induction on the size of the submatrix with which A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, version of March 23, 2017, proves that the incidence matrices of bipartite graphs (Theorem 8.3, §8.3, pp. 139–140) and of directed graphs (Theorem 8.4, §8.4, p. 144) are totally unimodular.
