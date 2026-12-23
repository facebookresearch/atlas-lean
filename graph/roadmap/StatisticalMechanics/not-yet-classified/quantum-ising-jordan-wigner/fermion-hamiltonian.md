# Fermion Hamiltonian

On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r\lt j}Z_r)X_j$,
$b_j=(\prod_{r\lt j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j\lt N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$

The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and

$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$

Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

Define the fermionic operator $K_{\rm open}-iJPb_{N-1}a_0$, where $K_{\rm
open}=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}$.

## Sources

- defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (16)–(20), pp. 8–9; §2, (24)–(27), p. 10)](<https://arxiv.org/abs/2009.09208v2>). The finite matrix formulation and this definition are introduced here.
