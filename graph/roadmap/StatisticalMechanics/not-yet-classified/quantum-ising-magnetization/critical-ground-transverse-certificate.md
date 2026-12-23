# A ground state of the critical periodic Ising chain and its transverse magnetization

Let
$N=n+1\ge2$ and $J>0$. On the complex $2^N$-dimensional space of $N$ qubits, let $X_j,Z_j$ be
the Pauli matrices on qubit $j$, and put
$H=-J\bigl(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\bigr)-J\sum_{j=0}^{N-1}Z_j$,
$P=\frac12(I+\prod_{j=0}^{N-1}Z_j)$ and $E=-2J/\sin(\pi/(2N))$. For $N=2$ both directed bonds
$X_0X_1$ and $X_1X_0$ occur. There is a nonzero complex $2^N\times2^N$ matrix $Q$ with
$\operatorname{tr}Q=1$, $Q^2=Q$, $Q^*=Q$, $PQ=Q$ and $HQ=EQ$, such that $H-EI$ is positive
semidefinite and
$\frac1N\operatorname{Re}\operatorname{tr}\bigl((\sum_{j=0}^{N-1}Z_j)Q\bigr)
=\frac{1}{N\sin(\pi/(2N))}$.

## Sources

- [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1, (66)–(67), p. 17; §3.1.2, (82)–(83), pp. 21–22; §8, Problem 9, (230), p. 55)](<https://arxiv.org/abs/2009.09208v2>), for the ground energy as a sum over momenta at even $N$ and $J>0$ and the spin convention; the closed form, odd $N$ and magnetization are derived here.
