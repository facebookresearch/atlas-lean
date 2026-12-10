# Optimal spectral polynomial factor for GMRES

For a finite list `e` of complex points
and a nonnegative integer `m`, this factor is the infimum of $\max_j |p(e_j)|$ over real
polynomials `p` of degree at most `m` with $p(0)=1$. The maximum means the supremum norm
of the vector with entries $p(e_j)$, taken as zero for an empty list. The infimum is
attained. In the GMRES bound, `e` is the list of diagonal eigenvalues of the matrix.
