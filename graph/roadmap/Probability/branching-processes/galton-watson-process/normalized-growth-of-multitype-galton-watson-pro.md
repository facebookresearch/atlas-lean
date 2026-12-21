# Normalized growth of supercritical multitype Galton–Watson processes

Let $K\ge1$ types be given and let $(Z_n)_{n\ge0}$ be a [multitype Galton–Watson process](multitype-galton-watson-processes.md) with row vectors $Z_n\in\mathbb N^K$, so that $\mathbb E[Z_{n+1}\mid Z_0,\ldots,Z_n]=Z_nM$ for the mean matrix $M=(M_{ij})$. Assume:

- every offspring law has finite second moments;
- $M$ is primitive, with Perron root $\rho>1$, and by the [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md) let $u>0$ and $v>0$ satisfy $Mu=\rho u$, $v^{\mathsf T}M=\rho v^{\mathsf T}$ and $v\cdot u=1$;
- the process is nonsingular, that is, it is not the case that every individual has exactly one child almost surely;
- the initial population is deterministic, $Z_0=z_0\in\mathbb N^K\setminus\{0\}$, or more generally $Z_0$ is independent of the offspring variables with $\mathbb E\|Z_0\|^2<\infty$.

Then

$$W_n=\frac{Z_n\cdot u}{\rho^n}$$

is a nonnegative martingale for the natural filtration $\mathcal F_n=\sigma(Z_0,\ldots,Z_n)$ that converges almost surely and in $L^2$ to a limit $W$, and

$$\frac{Z_n}{\rho^n}\longrightarrow W\,v^{\mathsf T}\qquad\text{almost surely}.$$

For $K=1$ this is the [Galton–Watson martingale and its finite-variance limit](galton-watson-martingale/second-moments-of-the-galton-watson-martingale.md) with $u=v=1$ and $\rho=m$, the mean number of children $M_{11}$.

## Depends on

- [Mean identity for multitype Galton–Watson processes](multitype-galton-watson-processes.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Proof depends on

- [The Galton–Watson martingale and its finite-variance limit](galton-watson-martingale/second-moments-of-the-galton-watson-martingale.md)

## Sources

- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), <https://link.springer.com/chapter/10.1007/978-3-642-65371-1_1>, multitype limit theorems (statement and proof).
- T. E. Harris, [*Some Mathematical Models for Branching Processes*](https://digicoll.lib.berkeley.edu/nanna/record/112763/files/math_s2_article-22.pdf?withWatermark=0&withMetadata=0&registerDownload=1&version=1), *Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability* (1951), pp. 305–328, §3, printed pp. 312–315. For the positively regular case with fixed initial population and finite second moments, see equation (3.5) for the spectral remainder after the rank-one term, (3.6)–(3.8) for the Perron scalar martingale, and (3.10)–(3.17), especially (3.12), for the vector second-moment argument.
