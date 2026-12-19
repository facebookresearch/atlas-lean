# Double cover of a regular multigraph

Let $V$ be a finite type, possibly empty, let $D$ be
a positive integer, and let $G$ be a rotation map on $V$ with ports $\{0,\ldots,D-1\}$: an
involution of the darts $V\times\{0,\ldots,D-1\}$, encoding a $D$-regular multigraph. Regard
the rotation as a bijection from darts on one copy of $V$ to darts on a second copy, the
bipartite double cover. Its normalized nontrivial singular value $\sigma_2$ equals the absolute
spectral expansion of $G$: the infimum of the reals $c\ge0$ with $\|Wf\|\le c\,\|f\|$ for every
function $f$ of mean zero on $V$, where $W$ is the normalized walk of $G$, averaging $f$ over the
$D$ darts at each vertex, and the norm is the root-mean-square norm. Both sides are norms on
mean-zero functions, not signed eigenvalues.

## Sources

- [S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications* (§2.4, p. 454)](<https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HLW06/hlw06.pdf>) define the adjacency parameter as the largest absolute value among the eigenvalues after the first. The equality for the normalized dart double cover is not stated in the cited passage and is proved here.
- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (web draft of 8 January 2007, §7.A.1, Definition 7.25, p. 135)](<https://theory.cs.princeton.edu/complexity/book.pdf>) define $\lambda(G)$ of a regular graph as the largest norm of its normalized adjacency matrix applied to a unit vector orthogonal to the uniform distribution. The equality for the dart double cover is not stated in the cited passage and is proved here.
