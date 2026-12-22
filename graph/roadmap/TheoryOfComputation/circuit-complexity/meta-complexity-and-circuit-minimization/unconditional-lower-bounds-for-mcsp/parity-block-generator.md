# The parity-block generator

For positive integers $n$ and $k$, define $G_{n,k}: (\{0,1\}^{n})^k \to \{0,1\}^{nk+k}$ by concatenating the $k$ input blocks in order and then appending their parity bits in the same order:

$$
G_{n,k}(x_1,\ldots,x_k)=x_1\Vert\cdots\Vert x_k\Vert b_1\Vert\cdots\Vert b_k,\qquad b_i=\left(\sum_{j=1}^{n}(x_i)_j\right)\bmod 2\quad(1\le i\le k).
$$

Here $\Vert$ denotes concatenation, $(x_i)_j$ is bit $j$ of block $i$, and each $b_i$ is appended as a single bit.

## Depends on

None.

## Proof depends on

None.

## Sources

- Shuichi Hirahara and Rahul Santhanam, "On the Average-Case Complexity of MCSP and Its Variants", Computational Complexity Conference (CCC), 2017, doi:10.4230/LIPIcs.CCC.2017.7, Section 5, Definition 31, p. 7:14.
