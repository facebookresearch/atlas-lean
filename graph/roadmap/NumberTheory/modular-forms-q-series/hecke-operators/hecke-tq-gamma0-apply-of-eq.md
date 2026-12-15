# Hecke Tq Gamma0 apply of eq

For $\Gamma = \Gamma_0(N)$ and a prime $p$ not dividing $N$, the integral $\beta$ with
$\det \beta = p$ and $\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \pmod N$ represent
exactly one double coset: all of them lie in
$\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$, and
$\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}$ is one of them. They need not fill it. So the
operator $T_p$ of `CuspForm.heckeTq` is the double coset operator of that double coset.
