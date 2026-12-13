# Single ring theorem

Matrices of the form U T V with independent Haar unitaries and a deterministic singular value profile have eigenvalues filling a single annulus, with radii given by moments of the singular value distribution.

**Theorem (Guionnet, Krishnapur and Zeitouni).** Let $A_n=U_nT_nV_n$, where $U_n,V_n$ are independent Haar-distributed unitary $n\times n$ matrices and $T_n=\operatorname{diag}(s_1,\dots,s_n)$ is a nonnegative diagonal matrix independent of them (deterministic, or random with its empirical distribution converging weakly in probability). Assume:

1. the empirical distribution of $(s_i)$ converges weakly to a compactly supported probability measure $\Theta$ on $[0,\infty)$, and $\lim_nP(\|T_n\|>M)=0$ for some $M$;
2. there are events $G_n$ with $P(G_n^c)\to0$ and constants $\delta,\delta'>0$ such that, for Lebesgue almost every $z\in\mathbb C$, the smallest singular value $\sigma_n^z$ of $zI-A_n$ satisfies $E\big[\mathbf 1_{G_n}\mathbf 1_{\{\sigma_n^z<n^{-\delta}\}}(\log\sigma_n^z)^2\big]<\delta'$;
3. there are constants $\kappa,\kappa_1>0$ such that the Stieltjes transform $G_{T_n}$ of the symmetrized empirical distribution of $(s_i)$ satisfies $|\operatorname{Im}G_{T_n}(z)|\le\kappa_1$ for $\operatorname{Im}z>n^{-\kappa}$.

Then the empirical eigenvalue distribution of $A_n$ converges in probability to a rotationally invariant probability measure $\mu_A$ with a radial density, given by $\rho_A(z)=\frac1{2\pi}\Delta_z\int\log|x|\,d\nu_z(x)$ with $\nu_z=\tilde\Theta\boxplus\lambda_{|z|}$, where $\tilde\Theta$ is the symmetrization of $\Theta$ and $\lambda_r=\frac12(\delta_r+\delta_{-r})$. Its support is exactly the annulus

$$
\operatorname{supp}\mu_A=\{z:\ a\le|z|\le b\},\qquad a=\Big(\int x^{-2}\,d\Theta(x)\Big)^{-1/2},\quad b=\Big(\int x^2\,d\Theta(x)\Big)^{1/2},
$$

with $a=0$ if and only if $\int x^{-2}d\Theta=\infty$; $\mu_A$ is the Brown measure of the R-diagonal operator $uh$ with $u$ Haar unitary free from $h\ge0$ of law $\Theta$.

## Expansion

Girko's Hermitization reduces the problem to the singular values of $A_n-z$ for each $z$: their limit is the free additive convolution of the symmetrized singular law with a symmetric two-point law at $\pm|z|$, computable by subordination since $U_nT_nV_n$ is asymptotically R-diagonal. The hard part is uniform integrability of $\log$ at $0$, which requires lower bounds on the smallest singular value of $A_n-z$ and control of moderately small singular values via the regularity conditions. Pages needed: Hermitization and logarithmic potentials, asymptotic freeness of Haar unitaries, and smallest-singular-value bounds for $UTV-z$.

## Depends on

- [Girko's Hermitization identity](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/girko-hermitization-identity.md)
- [Logarithmic potential of a planar probability measure](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [Asymptotic freeness of Haar-unitary matrices and spectral sums](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/asymptotic-freeness-haar-unitary-matrices.md)

## Proof depends on

- [Girko's Hermitization identity](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/girko-hermitization-identity.md)
- [Logarithmic potential of a planar probability measure](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [Asymptotic freeness of Haar-unitary matrices and spectral sums](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/asymptotic-freeness-haar-unitary-matrices.md)
- [Circular law for non-Hermitian i.i.d. random matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/circular-law-theorem.md)
- [Free additive convolution and additivity of the analytic $R$-transform](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)

## Sources

- A. Guionnet, M. Krishnapur and O. Zeitouni, The single ring theorem, Annals of Mathematics 174(2) (2011), 1189-1217, Theorem 1 and Remark 8, <https://doi.org/10.4007/annals.2011.174.2.10>
