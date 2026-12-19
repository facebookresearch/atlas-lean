# Stone's local limit theorem for non-lattice distributions

For i.i.d. non-lattice variables with finite variance, the probability that the partial sum hits a fixed window is asymptotically the window length times the normal density, uniformly in the window's position.

**Theorem (Shepp; Stone).** Let $X_1,X_2,\dots$ be independent identically distributed real random variables whose law is not concentrated on any lattice $b+h\mathbb{Z}$, $h>0$, with mean $\mu$ and variance $\sigma^2\in(0,\infty)$, and let $S_n=X_1+\dots+X_n$. Then for every bounded interval $I\subset\mathbb{R}$ of length $|I|>0$,

$$
\lim_{n\to\infty}\ \sup_{x\in\mathbb{R}}\ \Big|\sqrt n\,P(S_n\in x+I)-\frac{|I|}{\sigma}\,\varphi\Big(\frac{x-n\mu}{\sigma\sqrt n}\Big)\Big|=0,
$$

where $\varphi$ is the standard normal density.

## Expansion

The proof replaces the indicator of $I$ by smooth functions $g$ whose Fourier transforms have compact support, which sandwich $\mathbf 1_I$ up to small error; for such $g$, $Eg(S_n-x)=\frac1{2\pi}\int\hat g(t)e^{-itx}\phi(t)^n dt$. Near $t=0$ a second-order expansion gives the Gaussian main term; on compact sets away from $0$, the non-lattice hypothesis gives $|\phi(t)|<1$, so the contribution is exponentially small. Pages needed: the Fourier representation for compactly supported transforms and the non-lattice characterization $|\phi(t)|<1$ for $t\ne0$.

## Depends on

- [Lattice random variable](../lattice-distributions/is-lattice-rv.md)
- [Inversion formula for characteristic functions](../characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md)

## Proof depends on

- [Lattice random variable](../lattice-distributions/is-lattice-rv.md)
- [Inversion formula for characteristic functions](../characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md)
- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Sources

- L. A. Shepp, A local limit theorem, Annals of Mathematical Statistics 35(1) (1964), 419-423, main theorem, <https://doi.org/10.1214/aoms/1177703766>
- C. Stone, A local limit theorem for nonlattice multi-dimensional distribution functions, Annals of Mathematical Statistics 36(2) (1965), 546-551, main theorem, <https://doi.org/10.1214/aoms/1177700165>
- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter VII (Local Limit Theorems), <https://doi.org/10.1007/978-3-642-65809-9>
