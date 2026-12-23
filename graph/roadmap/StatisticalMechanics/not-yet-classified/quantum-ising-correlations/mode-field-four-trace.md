# Mode Field four trace

For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l\lt j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every four coefficient pairs, the finite-matrix trace is

$$
\operatorname{tr}(\Phi(a)\Phi(b)\Phi(c)\Phi(d)Q_q)
=\chi(a,b)\chi(c,d)-\chi(a,c)\chi(b,d)+\chi(a,d)\chi(b,c).
$$

## Sources

- derived here from the concrete matrix CAR and the empty-mode projector. [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3, (55)–(64), p. 15; §3.1, (66), p. 17)](<https://arxiv.org/abs/2009.09208v2>) gives the Bogoliubov and vacuum conventions.
