# Critical transverse magnetization tendsto

For $N\ge1$, real $J,h$ and a sector $q\in\{0,1\}$, work on the complex $2^N$-dimensional space
of $N$ qubits. Let $X_j,Y_j,Z_j$ be the Pauli matrices on qubit $j$, with $Z_j=+1$ on
$\lvert0\rangle$. Put $c_j=\frac12(\prod_{l\lt j}Z_l)(X_j+iY_j)$, $\theta_k=(2k+1)\pi/N$ for $q=0$
and $\theta_k=2\pi k/N$ for $q=1$, and $\tilde c_k=N^{-1/2}\sum_{j=0}^{N-1}e^{-ij\theta_k}c_j$.
Let $\bar k=-k-1$ for $q=0$ and $\bar k=-k$ for $q=1$, modulo $N$. Put
$w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$ and $v_k=\sin(\arg w_k/2)$,
with $\arg0=0$ and $\arg w=\pi$ for negative real $w$. Define $\gamma_k=u_k\tilde c_k-iv_k\tilde
c_{\bar k}^{\dagger}$, $\eta_k=u_k\tilde c_{\bar k}+iv_k\tilde c_k^{\dagger}$ and
$Q_q=\prod_{k=0}^{N-1}(I-\gamma_k^{\dagger}\gamma_k)$. At $q=0$, fixed $J>0$ and $h=J$, let
$Q_0^{(N)}$ denote the defined vacuum for $N$ qubits. Then
$\frac1N\operatorname{Re}\operatorname{tr}\bigl((\sum_{j=0}^{N-1}Z_j)Q_0^{(N)}\bigr)\to2/\pi$ as
$N\to\infty$.

## Sources

- derived here; the vacuum expectation of $Z_j$ follows [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2, (82)–(83), pp. 21–22; §8, Problem 9, (230), p. 55)](<https://arxiv.org/abs/2009.09208v2>).
