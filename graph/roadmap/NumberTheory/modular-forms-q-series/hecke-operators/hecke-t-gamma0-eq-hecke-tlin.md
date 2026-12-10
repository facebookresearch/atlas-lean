# Shimura's $T_p$ at level $N$ is main's $T_p$, in Mathlib's normalization

For
$\Gamma = \Gamma_0(N)$, a prime $p$ not dividing $N$ and a cusp form $f$ of weight $k$ for
$\Gamma_0(N)$, the Hecke operator $T_p$ of `CuspForm.heckeT` agrees with main's
`CuspForm.heckeTLin`, the sum of $f \mid_k \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}$,
$0 \le j < p$, and $f \mid_k \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}$. Here `CuspForm.heckeT`
follows Shimura's definition, $T_p = T_1 T_p$ with $T_p$ the sum over the double cosets of the
integral $\beta$ with $\det \beta = p$ and
$\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \pmod N$, but with Mathlib's slash
action, whose factor $\det(\alpha)^{k-1}$ differs from Shimura's $\det(\alpha)^{k/2}$ unless
$k = 2$; at $k = 2$ this is Shimura's $T_p$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc. Japan 25 (1973), 523–544, §1, p. 525 (the definition of $T_q$, with weight-two double coset operators).
