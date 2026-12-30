# Spin Partition Function cosh sinh

On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r\lt j}Z_r)X_j$,
$b_j=(\prod_{r\lt j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j\lt N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k\lt N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define

$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$

The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$

The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and

$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$

Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For $N=n+1\ge2$ and real $\beta,J,h$, the original-spin partition function is

$$\operatorname{tr}e^{-\beta H}=2^{N-1}\sum_{q=0}^1(C_q+\zeta_qS_q).$$

Both bonds of the two-site ring, odd lengths, signed parameters and zero energies are included.

## Sources

- derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) ((283), (287), (289)–(291), pp. 66–67)](<https://arxiv.org/abs/2009.09208v2>). The finite matrix formulation and the displayed result are derived here.
