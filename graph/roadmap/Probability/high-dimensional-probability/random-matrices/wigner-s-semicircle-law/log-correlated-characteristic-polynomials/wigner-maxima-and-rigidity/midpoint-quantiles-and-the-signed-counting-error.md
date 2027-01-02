# Midpoint quantiles and the signed counting error

Let $\lambda_1\le\cdots\le\lambda_N$ be the eigenvalues of a Hermitian matrix. Write $F$ for the semicircle distribution function, $F(\gamma_j)=(j-1/2)/N$ for $1\le j\le N$, and $L_N$ for the semicircle-centered log-characteristic polynomial with logarithms taken from the upper half-plane.

Take integers $n\ge0$ and $n+2<k<N-(n+2)$, a real $M\in[n,n+1]$ and a noneigenvalue $E\in[\gamma_k,\gamma_{k+1})$. Then

$$
\begin{aligned}
\lambda_{k-n-2}>\gamma_{k+1}&\implies \operatorname{Im}L_N(E)/\pi\ge n+5/2>M,\\
\lambda_{k+n+2}<\gamma_k&\implies \operatorname{Im}L_N(E)/\pi< -n-3/2<-M.
\end{aligned}
$$

These are one-sided implications. They allow repeated eigenvalues and do not assert that a large absolute displacement has either prescribed sign.

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)
- [Classical semicircle eigenvalue locations](../../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Proof depends on

None.

## Sources

P. Bourgade, P. Lopatto and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, §3.4, Remark 3.2, (3.28), p. 184, for context. The signed bounds are derived here using midpoint quantiles.
