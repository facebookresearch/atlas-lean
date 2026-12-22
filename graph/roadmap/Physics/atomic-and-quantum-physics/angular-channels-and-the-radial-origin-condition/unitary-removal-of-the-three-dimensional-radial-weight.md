# Unitary removal of the three-dimensional radial weight

Let $H=-\Delta+V(|x|)$ on $H^2(\mathbb R^3;\mathbb C)$. Suppose the real radial potential is $V=V_1+V_2$, where $V_1$ is bounded and vanishes at infinity and $\int_0^\infty |V_2(r)|^2r^2\,dr<\infty$. In a channel of angular index $\ell$, the unitary change from the radial factor to the reduced radial function is

$$U:L^2((0,\infty),r^2dr)\longrightarrow L^2((0,\infty),dr),\qquad u(r)=(UR)(r)=rR(r).$$

It carries the channel expression $-r^{-2}(r^2R')'+[\ell(\ell+1)/r^2+V]R$ to the reduced expression

$$\tau_\ell u=-u''+\left(\frac{\ell(\ell+1)}{r^2}+V(r)\right)u.$$

The conjugated operator has the transported channel domain. This change of measure alone does not impose a boundary condition.

## Depends on

- [Reducing spherical harmonic channels of a radial potential](reducing-spherical-harmonic-channels-of-a-radial-potential.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use the order-two weak-derivative space at exponent two, applied componentwise to the real and imaginary parts.

## Proof depends on

- [Reducing spherical harmonic channels of a radial potential](reducing-spherical-harmonic-channels-of-a-radial-potential.md): identify the weighted channel before conjugating it. The squared norm of the reduced function for Lebesgue measure equals the original weighted squared norm; the inverse divides by the positive radius almost everywhere.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): for $r>0$, $(rR)''=2R'+rR''$. Therefore multiplication by $r$ sends the radial kinetic expression to $-u''$; it leaves each potential multiplier unchanged.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=278), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, (10.48)–(10.50), p. 266, with radial measure and channel spaces from (10.45), p. 265.
