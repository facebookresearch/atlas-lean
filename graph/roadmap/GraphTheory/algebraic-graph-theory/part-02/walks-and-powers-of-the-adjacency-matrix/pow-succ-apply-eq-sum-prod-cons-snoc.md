# Entries of the matrix power $A^{k+1}$ as sums over walks

Let $A$ be a square matrix over
a commutative semiring, indexed by a finite type $\alpha$, let $k$ be a natural number and
$a, b \in \alpha$. Then $(A^{k+1})_{ab}$ is the sum, over all sequences
$f = (f_0, \dots, f_{k-1})$ of intermediate vertices, of the products
$\prod_{i=0}^{k} A_{c_i c_{i+1}}$ of the entries of $A$ along the walk
$c = (a, f_0, \dots, f_{k-1}, b)$:

$$(A^{k+1})_{ab} = \sum_{f} A_{a f_0} A_{f_0 f_1} \cdots A_{f_{k-1} b},$$

which is $A_{ab}$ for $k = 0$.

Stanley states this for every power $A^n$, with $A^0 = I$, of the adjacency matrix of a finite
digraph whose edge weights lie in a commutative ring: $(A^n)_{ij}$ is the total weight of the walks
of length $n$ from $v_i$ to $v_j$.

## Sources

- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed. (2012), Section 4.7.1, proof of Theorem 4.7.1.
