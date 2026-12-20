# Jordan presentations and their labelled chain bases

Let $A,P$ be square matrices over a field. Fix a family of Jordan blocks with eigenvalues
$\mu_i$ and lengths $d_i+1$, and label the coordinate indices by their chain positions $(i,j)$.
Let $J$ be the resulting block matrix. Then $P$ is invertible and $AP=PJ$ if and only if its
columns in the specified order form a basis $b_{i,j}$ satisfying $Ab_{i,0}=\mu_i b_{i,0}$ and
$Ab_{i,j+1}=\mu_i b_{i,j+1}+b_{i,j}$. The eigenvalues need not be distinct.

## Sources

- S. Axler, *Linear Algebra Done Right*, 4th ed., §8C, [8.44, p. 322](https://linear.axler.net/LADR4e.pdf#page=336), for the Jordan-basis block convention. The equivalence for a prescribed change of coordinates and labels over any field is derived here.
