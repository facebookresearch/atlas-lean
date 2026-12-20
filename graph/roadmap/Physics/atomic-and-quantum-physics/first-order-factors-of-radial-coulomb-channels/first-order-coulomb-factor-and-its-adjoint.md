# First-order Coulomb factor and its adjoint

Work in $L^2((0,\infty),dr;\mathbb C)$, with $\gamma>0$ and an integer $\ell\ge0$. Put $c_\ell=\gamma/(2(\ell+1))$ and $w_\ell(r)=(\ell+1)/r-c_\ell$. Take $Q_\ell f=-f'+w_\ell f$ on all square-integrable $f$ having a locally absolutely continuous representative with $-f'+w_\ell f\in L^2$. This densely defined operator is closed. Its adjoint acts as $Q_\ell^*h=h'+w_\ell h$: its domain consists of locally absolutely continuous $h\in L^2$ with $h'+w_\ell h\in L^2$ for which $\overline{h(r)}f(r)$ tends to zero separately at $0$ and at $\infty$ for every $f\in D(Q_\ell)$.

The kernel of $Q_\ell^*$ is zero. The kernel of $Q_\ell$ is spanned by the normalized vector

$$u_{\ell,0}(r)=\frac{(2c_\ell)^{\ell+3/2}}{\sqrt{(2\ell+2)!}}\,r^{\ell+1}e^{-c_\ell r}.$$

The normalization is for the reduced radial measure $dr$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): on every compact interval away from zero the kernel equations have the integrating factors for $f'=w_\ell f$ and $h'=-w_\ell h$. They give multiples of $r^{\ell+1}e^{-c_\ell r}$ and $r^{-\ell-1}e^{c_\ell r}$, respectively; the latter is not square integrable.
- [Euler's gamma integral](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md): for the normalization, integrate $r^{2\ell+2}e^{-2c_\ell r}$ with shape $2\ell+3$ and rate $2c_\ell$.
- [Recurrence of the gamma function](../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md): the integer gamma value here is $\Gamma(2\ell+3)=(2\ell+2)!$, using $\Gamma(1)=1$ from its defining integral.

## Expansion

Attach the first-order maximal/minimal domain and endpoint product criterion used in (10.69)–(10.70), including existence of the two boundary limits; this criterion is posed as an exercise in Problem 9.3, p. 222.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=281), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, (10.69)–(10.72), pp. 269–270. The closedness and adjoint-domain description are stated on p. 269; the first-order endpoint calculation is posed as an exercise in Problem 9.3, p. 222. The kernels and normalization are stated on p. 270.
