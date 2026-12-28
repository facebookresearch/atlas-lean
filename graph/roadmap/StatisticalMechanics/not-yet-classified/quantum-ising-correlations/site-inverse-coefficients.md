# Site inverse coefficients

For $N\ge1$, work on $\mathcal H_N=(\mathbb C^2)^{\otimes N}$ with the Pauli
operators $X_j,Y_j,Z_j$ and $c_j=\frac12(\prod_{l\lt j}Z_l)(X_j+iY_j)$.
For a unit complex number $t$ and cyclic labels $k,j=0,\ldots,N-1$, define
$\phi^t_{kj}=N^{-1/2}t^{-j}e^{-2\pi ijk/N}$ and $d^t_k=\sum_j\phi^t_{kj}c_j$.

For every unit complex $t$ and cyclic site $j$, $c_j=\sum_k\overline{\phi^t_{kj}}d^t_k$.

## Sources

- the finite column-orthogonality proof is derived here. Fourier conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)](<https://arxiv.org/abs/2009.09208v2>).
