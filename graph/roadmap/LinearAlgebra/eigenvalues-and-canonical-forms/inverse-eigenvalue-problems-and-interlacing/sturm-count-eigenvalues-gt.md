# Sturm's eigenvalue count from the leading minors of a tridiagonal matrix

For a real symmetric tridiagonal matrix $A$ with nonzero subdiagonal, the number of eigenvalues
strictly greater than $x$, counted with multiplicity, is the number of sign changes in
$1,p_1(x),\ldots,p_n(x)$ after zeros are deleted. Here $p_j$ is the characteristic polynomial
of the leading principal block of order $j$. The threshold may itself be an eigenvalue of
any leading block, including the full matrix. No positive sign convention on the edges is needed.

## Sources

- J. T. Albrecht, C. P. Chan and A. Edelman, *Sturm sequences and random eigenvalue distributions*, Foundations of Computational Mathematics 9 (2009), 461–483, doi:10.1007/s10208-008-9037-x, §2.2.1, Lemma 2.1, p. 4 of the author's copy (https://math.mit.edu/~edelman/publications/sturm_sequences.pdf). The source counts negative eigenvalues by trailing minors and sets aside zero minors. The shifted, leading-minor version and the zero-omission rule for nonzero subdiagonal are derived here.
