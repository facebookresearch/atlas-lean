# Cycle formula for cumulants of determinantal linear statistics

**Lemma (Soshnikov, §2, Lemma 1, equation (14), p. 178).** Let $E$ be a locally compact second-countable Hausdorff space with a σ-finite Borel measure $\mu$ finite on compact sets. Let $\mathcal X$ be a determinantal point process on $E$ with Hermitian correlation kernel $K$ and locally trace-class integral operator $\mathcal K$ on $L^2(E,\mu)$. Use the diagonal convention of §1, equation (3): for each Borel set $B$ with compact closure, the trace of the compression of $\mathcal K$ to $L^2(B,\mu)$ equals $\int_B K(x,x)\,d\mu(x)$.

For bounded measurable $f:E\to\mathbb R$ with precompact support, set $S_f=\sum_{x\in\mathcal X}f(x)$. Write $C_n(S_f)$ for its $n$th cumulant: the $n$th derivative at $t=0$ of $\log\mathbb E[e^{itS_f}]$, divided by $i^n$, with the logarithm chosen to be zero at $t=0$. For every integer $n\ge1$,

$$C_n(S_f)=\sum_{m=1}^n\frac{(-1)^{m-1}}{m}\sum_{\substack{n_1,\ldots,n_m\ge1\\ n_1+\cdots+n_m=n}}\frac{n!}{n_1!\cdots n_m!}\int_{E^m}\prod_{j=1}^{m}\bigl(f(x_j)^{n_j}K(x_j,x_{j+1})\bigr)\,d\mu(x_1)\cdots d\mu(x_m),$$

where the inner sum is over ordered tuples of positive integers and $x_{m+1}=x_1$.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Sources

- A. Soshnikov, Gaussian limit for determinantal random point fields, Annals of Probability 30 (2002), 171–187, §1, pp. 171–172, equation (3); §2, p. 178, cumulant convention and Lemma 1, equation (14), <https://doi.org/10.1214/aop/1020107764>.
