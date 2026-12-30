# Majorana XY trace in the critical Ising vacuum

Let $N\ge1$ and $J\ge0$.
On the complex $2^N$-dimensional space of $N$ qubits, let $X_j,Y_j,Z_j$ be the Pauli
matrices on site $j$, with $Z_j=+1$ on $\lvert0\rangle$. For $j=0,\ldots,N-1$, put
$S_j=\prod_{l\lt j}Z_l$, $a_j=S_jX_j$, $b_j=S_jY_j$ and $c_j=(a_j+ib_j)/2$.
At $h=J$ in the antiperiodic sector, define $\theta_k=(2k+1)\pi/N$,
$\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$, $d_k=\sum_{j=0}^{N-1}\phi_{kj}c_j$ and
$p(k)=-k-1$ modulo $N$. Put $w_k=2J(1-\cos\theta_k)+2iJ\sin\theta_k$,
$u_k=\cos(\arg(w_k)/2)$, $v_k=\sin(\arg(w_k)/2)$, with $\arg(0)=0$,
$\gamma_k=u_kd_k-iv_kd_{p(k)}^\dagger$ and
$Q=\prod_{k=0}^{N-1}(I-\gamma_k^\dagger\gamma_k)$.
Define $\alpha^-_{jk}=\overline{\phi_{kj}}(u_k+iv_k)$ and
$\beta^+_{jk}=\phi_{kj}(u_k+iv_k)$. For any cyclic sites $r,s$, including $r=s$,

$$
\operatorname{tr}(a_rb_sQ)=i\sum_{k=0}^{N-1}\alpha^-_{rk}\beta^+_{sk}.
$$

The matrices $a_r,b_s$ are Hermitian. The statement includes $J=0$.

## Sources

- derived here.
