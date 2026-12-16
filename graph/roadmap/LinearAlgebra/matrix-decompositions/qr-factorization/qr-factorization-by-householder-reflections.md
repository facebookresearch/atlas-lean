# QR factorization by Householder reflections

Let $A$ be a real $m\times n$ matrix, with $0\le n\le m$ and no rank assumption. There exist $s=\min(\max(m-1,0),n)$ vectors $u_1,\ldots,u_s\in\mathbb R^m$ with the following properties. Each $u_k$ is zero or has Euclidean norm one, and its first $k-1$ coordinates vanish. Set $H_k=I_m-2u_ku_k^{\mathsf T}$: a zero vector gives an identity step, which still counts toward $s$.

Start with $A_0=A$ and set $A_k=H_k A_{k-1}$ for $1\le k\le s$. Step $k$ changes only entries in the trailing rectangle: $(A_k)_{ij}=(A_{k-1})_{ij}$ whenever $i<k$ or $j<k$. In column $k$ of $A_k$ every entry below row $k$ is zero.

With $Q=H_1\cdots H_s$ and $R=A_s=H_s\cdots H_1 A$, one has

$$Q^{\mathsf T}=H_s\cdots H_1,\qquad Q^{\mathsf T}Q=QQ^{\mathsf T}=I_m,\qquad A=QR.$$

The matrix $R$ is upper trapezoidal: $R_{ij}=0$ whenever $i>j$. Its first $n$ rows form an upper triangular $n\times n$ matrix, and every row below them is zero. When $n=0$ (including $m=0$), or when $m=n=1$, there are no steps; the empty product is $I_m$ and $R=A$.

## Informally uses

- [A Householder reflection maps a vector to a multiple of the first unit vector](householder-reflection-maps-a-vector-to-a-multiple-of-e1.md): Demmel applies this to the current column from the pivot down.

## Related topics

- [Householder update cost](../householder-update-cost.md): the separate operation-count model for the trailing rectangles.
- [Existence of the reduced QR factorization](exists-qr.md): the Gram–Schmidt construction for matrices with independent columns.

## Sources

- J. W. Demmel, [Math 221, Lecture 7: Least squares](https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_07.txt), University of California, Berkeley, 4 October 2024, lines 199–216 (choosing the reflection), 218–230 (loop bounds and trailing update), and 240–242 (factor order). The zero normal for an identity step and the empty products above extend the algorithm to zero subcolumns and empty runs.
