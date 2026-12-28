# Spin XX apply

On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r\lt j}Z_r)X_j$,
$b_j=(\prod_{r\lt j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j\lt N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$ and bit strings $x,y$, $(X_jX_k)_{y,x}=1$ if $y=x+e_j+e_k$, and $0$
otherwise, including $j=k$.

## Sources

- derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33), pp. 9–11](<https://arxiv.org/abs/2009.09208v2>). The finite matrix formulation and the displayed result are derived here.
