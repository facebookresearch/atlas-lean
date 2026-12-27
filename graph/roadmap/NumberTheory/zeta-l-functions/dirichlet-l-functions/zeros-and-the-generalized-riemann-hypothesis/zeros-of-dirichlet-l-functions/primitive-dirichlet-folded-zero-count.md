# Folded zero count for a primitive Dirichlet character

Let $\chi$ be a primitive complex Dirichlet character of integer modulus $q>1$.
Write $L_\chi(s)=L(s,\chi)$ and take $\kappa\in\{0,1\}$ with $\chi(-1)=(-1)^\kappa$.
In the degree-one case of Booker's notation, the gamma factor and completion are

$$
\gamma_\chi(s)=\epsilon q^{(s-1/2)/2}\pi^{-(s+\kappa)/2}
  \Gamma\!\left(\frac{s+\kappa}{2}\right),\qquad
\Lambda_\chi(s)=\gamma_\chi(s)L_\chi(s).
$$

Here $|\epsilon|=1$ is chosen so that the entire continuation satisfies
$\Lambda_\chi(s)=\overline{\Lambda_\chi(1-\bar s)}$.
For real $a<b$, let $N_\chi(a,b)$ count the zeros of $L_\chi$ in $0<\operatorname{Re}s<1$,
$a<\operatorname{Im}s\le b$, with their orders of vanishing.
Suppose neither endpoint is the ordinate of a strip zero. Let $P$ run along straight segments
in the order

$$
\tfrac12+ia\ \longrightarrow\ 2+ia\ \longrightarrow\ 2+ib\ \longrightarrow\ \tfrac12+ib.
$$

Then

$$
\begin{aligned}
N_\chi(a,b)
 &=\frac1\pi\operatorname{Im}\int_P\frac{\Lambda_\chi'(s)}{\Lambda_\chi(s)}\,ds\\
 &=\frac1\pi\operatorname{Im}\int_P\frac{\gamma_\chi'(s)}{\gamma_\chi(s)}\,ds
   +\frac1\pi\operatorname{Im}\int_P\frac{L_\chi'(s)}{L_\chi(s)}\,ds.
\end{aligned}
$$

## Depends on

- [Dirichlet character of a given modulus](../../conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md)
- [Zeros in a window](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/window-zeros.md)
- [The open critical strip](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/open-critical-strip.md)
- [Count with multiplicity](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/count-with-multiplicity.md)
- [Complex logarithmic derivative](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/complex-logarithmic-derivative.md)
- [Integral along a piecewise smooth path](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md)

## Proof depends on

- [Argument principle for a piecewise smooth Jordan contour](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md)
- [Nonvanishing of the gamma function away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)
- [Analyticity of the gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)
- [Zeros of a primitive Dirichlet L-function have real part less than one](re-lt-one-of-lfunction-eq-zero.md)

## Sources

- A. R. Booker, *Artin’s conjecture, Turing’s method and the Riemann hypothesis*, Experimental Mathematics 15 (2006), [arXiv:math/0507502v1](https://arxiv.org/abs/math/0507502v1), (1.2)–(1.3) and §4, (4.2). The displayed factor unfolds (1.2) at $r=1$, $N=q$, $\mu_1=\kappa$.
- D. J. Platt, *Numerical Computations Concerning the GRH*, Mathematics of Computation 85 (2016), [arXiv:1305.3087v1](https://arxiv.org/abs/1305.3087v1), §1 and proof of Theorem 3.2, for the Dirichlet parameters only.
- M. A. Bennett, G. Martin, K. O’Bryant and A. Rechnitzer, *Counting Zeros of Dirichlet L-Functions*, Mathematics of Computation 90 (2021), [arXiv:2005.02989v1](https://arxiv.org/abs/2005.02989v1), (1.1)–(1.2) and §2 through (2.1), for strip multiplicities and the primitive functional equation with the conjugate character.
