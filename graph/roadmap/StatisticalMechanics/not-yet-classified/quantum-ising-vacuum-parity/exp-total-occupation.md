# Exp total Occupation

On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r\lt j}Z_r)X_j$,
$b_j=(\prod_{r\lt j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j\lt N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge0$, including the empty chain.

For every $N\ge0$, $\exp(i\pi\sum_jc_j^\dagger c_j)=P$, with the matrix exponential and the
empty chain included.

## Sources

- derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (16), p. 8; §2, (27)–(28), p. 10; (287), p. 67)](<https://arxiv.org/abs/2009.09208v2>). The finite matrix formulation and the displayed result are derived here.
