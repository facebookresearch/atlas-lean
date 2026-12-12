# Gnedenko's local limit theorem for lattice distributions

For i.i.d. lattice variables with finite variance, the point probabilities of the partial sum, scaled by the standard deviation over the span, converge uniformly to the normal density: Gnedenko's local limit theorem.

**Theorem (Gnedenko).** Let $X_1,X_2,\dots$ be independent identically distributed random variables taking values in $a+h\mathbb{Z}$ for some $a\in\mathbb{R}$ and $h>0$, where $h$ is the maximal span (no lattice $b+h'\mathbb{Z}$ with $h'>h$ carries the law), with mean $\mu$ and variance $\sigma^2\in(0,\infty)$. Let $S_n=X_1+\dots+X_n$ and $\varphi(x)=(2\pi)^{-1/2}e^{-x^2/2}$. Then

$$
\lim_{n\to\infty}\ \sup_{k\in na+h\mathbb{Z}}\ \Big|\frac{\sigma\sqrt n}{h}\,P(S_n=k)-\varphi\Big(\frac{k-n\mu}{\sigma\sqrt n}\Big)\Big|=0 .
$$

## Expansion

The inversion formula for lattice variables gives $P(S_n=k)=\frac{h}{2\pi}\int_{-\pi/h}^{\pi/h}e^{-itk}\phi(t)^n\,dt$ with $\phi$ the characteristic function of $X_1$. After the change of variables $t=s/(\sigma\sqrt n)$, the integral splits into $|s|\le A$, where $\phi(s/(\sigma\sqrt n))^ne^{-is\mu\sqrt n/\sigma}\to e^{-s^2/2}$ by a second-order expansion, and the remainder, where maximality of the span gives $\sup_{\varepsilon\le|t|\le\pi/h}|\phi(t)|<1$. Pages needed: the lattice inversion formula and the strict bound on the characteristic function away from zero for maximal-span lattices.

## Depends on

- [Lattice random variable](../lattice-distributions/is-lattice-rv.md)
- [Inversion formula for characteristic functions](../characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md)

## Proof depends on

- [Lattice random variable](../lattice-distributions/is-lattice-rv.md)
- [Inversion formula for characteristic functions](../characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md)
- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Sources

- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter VII (Local Limit Theorems), <https://doi.org/10.1007/978-3-642-65809-9>
