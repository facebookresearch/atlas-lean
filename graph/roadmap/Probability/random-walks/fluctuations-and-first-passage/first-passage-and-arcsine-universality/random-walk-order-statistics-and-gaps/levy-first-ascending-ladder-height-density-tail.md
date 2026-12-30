# Density tail of the first ascending ladder height of a Lévy flight

Let $S_0=0$ and $S_n=X_1+\cdots+X_n$ for integers $n\ge1$, where the increments are independent and identically distributed with a continuous symmetric probability density $f$ on $\mathbb R$. Fix $a>0$ and $0<b<1$. For $\widehat f(k)=\int_{\mathbb R}e^{ikx}f(x)\,dx$ at real $k$, with $i^2=-1$, assume

$$
1-\widehat f(k)\sim(a|k|)^{2b}\quad(k\to0),\qquad f(x)\sim c|x|^{-1-2b}\quad(|x|\to\infty),\qquad c=\frac{a^{2b}\Gamma(1+2b)\sin(\pi b)}{\pi}.
$$

Here $\Gamma$ is Euler's gamma function. Let $H=S_\tau$, where $\tau=\inf\{n\ge1:S_n>0\}$ is almost surely finite. Write $dU$ for the ascending ladder renewal measure, the sum of the laws of sums of $m$ independent copies of $H$ over integers $m\ge0$, with unit mass at zero for $m=0$. Its cumulative function is $U(y)=\int_{[0,y]}dU$ for $y\ge0$. A Lebesgue density of $H$ on $(0,\infty)$ is given by

$$
J(\delta)=\int_{[0,\infty)}f(\delta+y)\,dU(y)\qquad(\delta>0).
$$

It satisfies

$$
J(\delta)\sim\frac{b a^b}{\Gamma(1-b)}\,\delta^{-1-b}\qquad(\delta\to\infty).
$$

## Proof

Condition on the position $-y$ immediately before the first strictly positive step. For each integer $m\ge0$, the law of the reflected position $y=-S_m$, restricted to paths that have not crossed by step $m$, equals the endpoint law of the symmetric walk restricted to stay nonnegative through step $m$. For $m\ge1$, ties with zero have probability zero. Reversing the first $m$ increments turns the positivity condition into the condition that step $m$ is a strict ascending record, without changing the endpoint or the law of the increments. Summing over $m$ therefore gives $dU$; the $m=0$ term is its unit atom. The next increment supplies the density factor $f(\delta+y)$.

Set $A=1/(a^b\Gamma(1+b))$, so the ladder renewal growth gives $U(y)\sim Ay^b$. For each $0<\varepsilon<1$, all sufficiently large $\delta$ satisfy

$$
(1-\varepsilon)c(\delta+y)^{-1-2b}\le f(\delta+y)\le(1+\varepsilon)c(\delta+y)^{-1-2b}\qquad(y\ge0).
$$

For any $\delta>0$, apply Tonelli's theorem to the representation of $(\delta+y)^{-1-2b}$ as the integral of $(1+2b)(\delta+t)^{-2-2b}$ over $t\ge y$. This gives

$$
\int_{[0,\infty)}(\delta+y)^{-1-2b}\,dU(y)=(1+2b)\int_0^\infty(\delta+t)^{-2-2b}U(t)\,dt.
$$

This identity retains the atom without requiring a pointwise asymptotic for a renewal density. After $t=\delta s$, the rescaled integrand, apart from the factor $1+2b$, is bounded by $C(1+s)^{-2-b}$ for some $C>0$, all $s\ge0$, and all $\delta\ge1$. The shifted-power integral with exponent $q=2+2b$ and the uniform two-sided comparison give

$$
\lim_{\delta\to\infty}\delta^{1+b}J(\delta)=c(1+2b)A\frac{\Gamma(1+b)^2}{\Gamma(2+2b)}=\frac{b a^b}{\Gamma(1-b)}.
$$

The last equality uses the gamma recurrence and Euler's reflection formula. This constant is the one in the direct $I_1$ beta calculation; it is not obtained by differentiating a tail equivalent.

## Depends on

- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)
- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Characteristic function of a measure](../../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Sparre Andersen universal survival theorem](../fluctuation-theory-and-sparre-andersen/sparre-andersen-universal-survival-theorem.md)
- [Ladder renewal growth in the symmetric Lévy-flight regime](levy-ladder-renewal-asymptotics.md)
- [Rescaling a shifted power integral of ladder renewal growth](shifted-power-integral-of-ladder-renewal-growth.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/pdf/1405.1222v2), §II, Eqs. (13)–(14), p. 10, and the path-sum identity accompanying Eq. (22), p. 12, for the constrained-walk integral; §III.B, Eqs. (45)–(47), pp. 16–17, for the renewal and jump asymptotics and the $I_1$ constant. The proof here uses cumulative renewal growth in place of a pointwise renewal-density asymptotic.
