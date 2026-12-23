# Spin has Eigenvalue iff

On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r\lt j}Z_r)X_j$,
$b_j=(\prod_{r\lt j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j\lt N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$ and $z\in\mathbb C$, a nonzero vector $v$ with $Hv=zv$ exists exactly when
$z\in\{-2R,2R,-2J,2J\}$.

## Sources

- derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p. 9)](<https://arxiv.org/abs/2009.09208v2>). The two-site matrix calculation and its degenerate cases are derived here.
