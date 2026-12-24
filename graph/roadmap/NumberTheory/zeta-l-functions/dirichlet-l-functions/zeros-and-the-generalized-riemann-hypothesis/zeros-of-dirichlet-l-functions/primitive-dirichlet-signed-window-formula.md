# Signed Dirichlet zero count at arbitrary endpoints

Fix a primitive complex Dirichlet character $\chi$ modulo an integer $q>1$ and write
$L_\chi(s)=L(s,\chi)$. Set $\kappa=(1-\chi(-1))/2$. For real $t$ that is not the ordinate
of a zero in $0<\operatorname{Re}s<1$, set

$$
S_\chi(t)=\frac1\pi\operatorname{Im}\int_{+\infty}^{1/2}
  \frac{L_\chi'(\sigma+it)}{L_\chi(\sigma+it)}\,d\sigma.
$$

At a zero ordinate use $S_\chi(t)=\lim_{h\downarrow0}S_\chi(t+h)$.
For the phase, use the following degree-one specialization of Booker's definition:

$$
\Phi_\chi(t)=\frac1\pi\left(\arg\epsilon+\frac{t}{2}\log q-\frac{t}{2}\log\pi
 +\operatorname{Im}\log\Gamma\!\left(\frac{1/2+it+\kappa}{2}\right)\right).
$$

Here $\log\Gamma$ is the branch on $\mathbb C\setminus(-\infty,0]$ real on the positive axis.
Choose $|\epsilon|=1$ with $-\pi/2<\arg\epsilon\le\pi/2$ so the entire continuation of

$$
\Lambda_\chi(s)=\epsilon q^{(s-1/2)/2}\pi^{-(s+\kappa)/2}\Gamma((s+\kappa)/2)L_\chi(s)
$$

satisfies $\Lambda_\chi(s)=\overline{\Lambda_\chi(1-\bar s)}$.

For **all** real $a<b$, the number $N_\chi(a,b)$ of zeros of $L_\chi$ with
$0<\operatorname{Re}s<1$ and $a<\operatorname{Im}s\le b$, counted with analytic multiplicity, is

$$
N_\chi(a,b)=\bigl(\Phi_\chi(b)+S_\chi(b)\bigr)-\bigl(\Phi_\chi(a)+S_\chi(a)\bigr).
$$

## Depends on

- [Dirichlet character of a given modulus](../../conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md)
- [Zeros in a window](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/window-zeros.md)
- [The open critical strip](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/open-critical-strip.md)
- [Count with multiplicity](../../../riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/count-with-multiplicity.md)
- [Complex logarithmic derivative](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/complex-logarithmic-derivative.md)
- [Argument of a complex number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Folded count at heights avoiding zeros](primitive-dirichlet-folded-zero-count.md)
- [The local zero alternative](../../../../../Analysis/calculus-in-normed-spaces/analytic-maps/isolated-zeros-of-analytic-maps/the-local-zero-alternative.md)

## Sources

- A. R. Booker, *Artin’s conjecture, Turing’s method and the Riemann hypothesis*, Experimental Mathematics 15 (2006), [arXiv:math/0507502v1](https://arxiv.org/abs/math/0507502v1), (1.2)–(1.3), (4.1) and the endpoint convention following it, (4.2)–(4.5) and the difference formula immediately after (4.5).
- D. J. Platt, *Numerical Computations Concerning the GRH*, Mathematics of Computation 85 (2016), [arXiv:1305.3087v1](https://arxiv.org/abs/1305.3087v1), §1 and proof of Theorem 3.2, for the substitution $r=1$, $N=q$, $\mu_1=\kappa$ in Booker's definitions.
- M. A. Bennett, G. Martin, K. O’Bryant and A. Rechnitzer, *Counting Zeros of Dirichlet L-Functions*, Mathematics of Computation 90 (2021), [arXiv:2005.02989v1](https://arxiv.org/abs/2005.02989v1), (1.2) for the strip and multiplicity conventions.
