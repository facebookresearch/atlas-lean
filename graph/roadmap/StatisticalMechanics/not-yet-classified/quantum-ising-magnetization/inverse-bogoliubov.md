# Inverse bogoliubov

For $N\ge1$, real $J,h$ and a sector $q\in\{0,1\}$, work on the complex $2^N$-dimensional space
of $N$ qubits. Let $X_j,Y_j,Z_j$ be the Pauli matrices on qubit $j$, with $Z_j=+1$ on
$\lvert0\rangle$. Put $c_j=\frac12(\prod_{l\lt j}Z_l)(X_j+iY_j)$, $\theta_k=(2k+1)\pi/N$ for $q=0$
and $\theta_k=2\pi k/N$ for $q=1$, and $\tilde c_k=N^{-1/2}\sum_{j=0}^{N-1}e^{-ij\theta_k}c_j$.
Let $\bar k=-k-1$ for $q=0$ and $\bar k=-k$ for $q=1$, modulo $N$. Put
$w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$ and $v_k=\sin(\arg w_k/2)$,
with $\arg0=0$ and $\arg w=\pi$ for negative real $w$. Define $\gamma_k=u_k\tilde c_k-iv_k\tilde
c_{\bar k}^{\dagger}$, $\eta_k=u_k\tilde c_{\bar k}+iv_k\tilde c_k^{\dagger}$ and
$Q_q=\prod_{k=0}^{N-1}(I-\gamma_k^{\dagger}\gamma_k)$. Then $\tilde
c_k=u_k\gamma_k+iv_k\eta_k^{\dagger}$ for every $k=0,\ldots,N-1$.

## Sources

- the form with real $u_k,v_k$ and the partner $\bar k$ is derived here, following the inverse vacuum transformation in [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2, (82)–(83), pp. 21–22)](<https://arxiv.org/abs/2009.09208v2>).
