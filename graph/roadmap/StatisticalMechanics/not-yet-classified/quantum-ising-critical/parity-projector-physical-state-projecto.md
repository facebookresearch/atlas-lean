# Parity Projector physical State Projector

For $N\ge1$, real $J,h$ and a sector $q\in\{0,1\}$, work on the complex $2^N$-dimensional space
of $N$ qubits. Let $X_j,Y_j,Z_j$ be the Pauli matrices on qubit $j$, with $Z_j=+1$ on
$\lvert0\rangle$, and put $c_j=\frac12(\prod_{l\lt j}Z_l)(X_j+iY_j)$. Put
$\theta_{0,k}=(2k+1)\pi/N$, $\theta_{1,k}=2\pi k/N$ and $\tilde
c_k=N^{-1/2}\sum_{j=0}^{N-1}e^{-ij\theta_{q,k}}c_j$. Let $\bar k=-k-1$ for $q=0$ and $\bar k=-k$
for $q=1$, modulo $N$. Define $w_k=2(h-J\cos\theta_{q,k})+2iJ\sin\theta_{q,k}$, $u_k=\cos(\arg
w_k/2)$, $v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_k\tilde c_k-iv_k\tilde c_{\bar k}^{\dagger}$,
where $\arg0=0$ and $\arg w=\pi$ for negative real $w$. Put $n_k=\gamma_k^{\dagger}\gamma_k$ and
$P_q=\frac12(I+(-1)^q\prod_{j=0}^{N-1}Z_j)$. For an occupation $\sigma:\mathbb Z/N\mathbb
Z\to\{0,1\}$ let $E_q(\sigma)=\prod_{k=0}^{N-1}\bigl(\sigma(k)n_k+(1-\sigma(k))(I-n_k)\bigr)$
and $Q_q(\sigma)=P_qE_q(\sigma)$. Then $P_qQ_q(\sigma)=Q_q(\sigma)$.

## Sources

- derived here.
