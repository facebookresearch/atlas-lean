# Occupation kets and ladder maps on the finite-particle domain

The operators are defined on finite superpositions, not by cutting each oscillator off at a highest state.

**Definition.** For a nonempty finite label set $K$, let $S=\{n:K\to\mathbb N_0\}$. Put $\mathcal D_K=\mathbb C^{(S)}$, the finitely supported functions $S\to\mathbb C$, with inner product $\langle v,w\rangle=\sum_{n\in S}\overline{v(n)}w(n)$ (linear in $w$). Its completion is $\ell^2(S)$. Write $|n\rangle$ for the delta function at $n$, $|0\rangle$ for the ket of the zero occupation, and $e_k$ for the unit occupation at $k\in K$; the kets $|n\rangle$ are orthonormal, and $\||0\rangle\|=1$. The linear endomorphisms $a_k^\dagger,a_k:\mathcal D_K\to\mathcal D_K$ are determined by

$$
a_k^\dagger|n\rangle=\sqrt{n_k+1}\,|n+e_k\rangle,\qquad a_k|n\rangle=
\begin{cases}\sqrt{n_k}\,|n-e_k\rangle & n_k>0,\\0 & n_k=0.\end{cases}
$$

Set $N_k=a_k^\dagger a_k$; juxtaposition is composition, with the right factor applied first.

## Domain and adjoint check

Each delta ket maps to one multiple of a delta ket or to zero. Extension by finite linearity therefore stays in $\mathcal D_K$, and defines every finite word in the ladders on the same domain. For basis indices $r,n$, the coefficient of $|r\rangle$ in $a_k^\dagger|n\rangle$ is nonzero exactly when $r=n+e_k$, when it is $\sqrt{r_k}$. This is the coefficient of $|n\rangle$ in $a_k|r\rangle$. Thus $\langle v,a_k^\dagger w\rangle=\langle a_kv,w\rangle$ on $\mathcal D_K$. No bounded operator on the completion is asserted. In particular, the zero vector and the unit vacuum ket are different: $a_k|0\rangle=0$ but $a_k^\dagger|0\rangle=|e_k\rangle$.

## Sources

- David Tong, *Quantum Field Theory*, [§2.1.1, Eqs. (2.84)–(2.92)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1) and [§2.4, “Multi-Particle States, Bosonic Statistics and Fock Space,” Eqs. (2.123)–(2.126)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx1). Tong's repeatedly created kets need not be normalized; here $|n\rangle$ is a unit basis ket.
- Michael Dine, [*Free Scalar Fields*, §1, Eq. (4) and the following definition of the number operator](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf).
