# Meyer's inequalities on Wiener space

On Wiener space, for $1<p<\infty$, the $L^p$ Sobolev norms defined by iterated Malliavin derivatives are equivalent to those defined by powers of the Ornstein–Uhlenbeck operator.

**Theorem (Meyer's inequalities).** Let $W$ be an isonormal Gaussian process on a real separable Hilbert space $H$, let $D$ be the Malliavin derivative, $L$ the Ornstein–Uhlenbeck generator, and $\mathcal S$ the class of smooth cylindrical Wiener functionals. For every $p\in(1,\infty)$ and integer $k\ge1$ there are constants $0<c_{p,k}\le C_{p,k}<\infty$ such that for all $F\in\mathcal S$,

$$c_{p,k}\,\|D^kF\|_{L^p(\Omega;H^{\otimes k})}\le\|(I-L)^{k/2}F\|_{L^p(\Omega)}\le C_{p,k}\Bigl(\|F\|_{L^p(\Omega)}+\|D^kF\|_{L^p(\Omega;H^{\otimes k})}\Bigr).$$

Consequently the Sobolev spaces $\mathbb D^{k,p}$ defined by $D$ coincide with those defined by $(I-L)^{k/2}$, and the divergence operator extends continuously to $\mathbb D^{k,p}(H)\to\mathbb D^{k-1,p}$.

## Expansion

Introduce the Ornstein-Uhlenbeck semigroup through Mehler's formula and its action on Wiener chaoses. Prove L^p boundedness of the Riesz transform D(-L)^{-1/2} on mean-zero functionals, via Pisier's method using Mehler's formula and the boundedness of the Hilbert transform. Iterate with the commutation relation between D and L to treat higher derivatives, and use Nelson's hypercontractivity for multiplier estimates.

## Depends on

- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](../malliavin-calculus-and-rough-sdes/malliavin-derivative-and-sobolev-spaces.md)
- [Isonormal Gaussian process and Wiener chaoses](../malliavin-calculus-and-rough-sdes/isonormal-gaussian-process-and-wiener-chaos.md)

## Proof depends on

- [Isonormal Gaussian process and Wiener chaoses](../malliavin-calculus-and-rough-sdes/isonormal-gaussian-process-and-wiener-chaos.md)
- [Skorokhod divergence operator and Malliavin integration by parts](../malliavin-calculus-and-rough-sdes/skorokhod-divergence-and-malliavin-integration-by-parts.md)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../../../stochastic-processes/singular-spdes/mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Sources

- P.-A. Meyer, Transformations de Riesz pour les lois gaussiennes, Seminaire de Probabilites XVIII, Lecture Notes in Mathematics 1059, Springer (1984), 179-193, <https://doi.org/10.1007/BFb0100043>.
- D. Nualart, The Malliavin Calculus and Related Topics, 2nd ed., Springer (2006), Chapter 1, Section 1.5, <https://doi.org/10.1007/3-540-28329-3>.
