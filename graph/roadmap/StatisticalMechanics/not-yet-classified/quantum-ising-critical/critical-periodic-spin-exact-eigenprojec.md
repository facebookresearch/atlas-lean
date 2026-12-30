# Critical periodic spin exact eigenprojection

Let $N=n+1\ge 2$, $J\ge 0$ and $a=\pi/(2N)$. On the $2^N$-dimensional complex space of $N$
qubits, let $X_j,Z_j$ be the Pauli matrices on qubit $j$ and
$H=-J\bigl(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\bigr)-J\sum_{j=0}^{N-1}Z_j$. For $N=2$ the
closing bond is also counted, so both $X_0X_1$ and $X_1X_0$ occur. Put
$P_1=\frac12(I-\prod_{j=0}^{N-1}Z_j)$. There is a nonzero complex $2^N\times2^N$ matrix $Q$ with
$Q^2=Q$, $Q^*=Q$, $P_1Q=Q$ and $HQ=-\frac{2J\cos a}{\sin a}Q$.

## Sources

- [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1, (71)–(73), p. 18)](<https://arxiv.org/abs/2009.09208v2>), for the periodic energy as a sum over momenta at even $N$ and $J>0$; the closed form, odd $N$ and $J=0$ are derived here.
