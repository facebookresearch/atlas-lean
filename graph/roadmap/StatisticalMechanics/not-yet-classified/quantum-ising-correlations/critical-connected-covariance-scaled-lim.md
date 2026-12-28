# Critical connected covariance scaled limit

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
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs

$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$



$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$

For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

Fix $J>0$ and define
$C_N^J(r)=\operatorname{Re}\operatorname{tr}(Z_0Z_{r\bmod N}Q)
-\operatorname{Re}\operatorname{tr}(Z_0Q)\operatorname{Re}\operatorname{tr}(Z_{r\bmod N}Q)$.
For every positive integer $r$, the thermodynamic limit
$L_J(r)=\lim_{n\to\infty}C_{n+2}^J(r)$ exists. Its subsequent large-distance limit is

$$
\lim_{r\to\infty,\ r\in\mathbb N}r^2L_J(r)=\frac{1}{\pi^2}.
$$

The size limit is taken before the distance limit.

## Sources

- the successive limiting argument is derived here. The critical covariance normalization agrees with the formula stated in the preprint [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8, (232), p. 55)](<https://arxiv.org/abs/2009.09208v2>).
