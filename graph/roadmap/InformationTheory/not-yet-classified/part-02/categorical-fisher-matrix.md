# Fisher matrix, inverse and determinant for categorical probabilities

Use a finite index set of free coordinates $p_i>0$ and give the remaining category mass
$r=1-\sum_i p_i>0$. Let $J$ be the matrix of expected products of log-probability derivatives
with respect to the free coordinates. Then $J_{ij}=\mathbf1_{i=j}/p_i+1/r$, its inverse has
entries $\mathbf1_{i=j}p_i-p_i p_j$, and its determinant is the reciprocal of the product of
all category probabilities, including $r$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §2.6, Example 2.6, (2.37)–(2.39), p. 40. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
