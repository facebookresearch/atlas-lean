# Power-law tail of the stationary first gap of a Lévy flight

The stationary topmost gap has survival exponent $\mu$, twice the survival exponent $\mu/2$ of a single strict ascending ladder height.

Let $S_0=0$ and $S_n=X_1+\cdots+X_n$ for integers $n\ge1$, where the increments are independent and identically distributed with a continuous symmetric probability density $f$ on $\mathbb R$. Fix $a>0$ and $0<\mu<2$. With $\widehat f(k)=\int_{\mathbb R}e^{ikx}f(x)\,dx$ for real $k$ and $i^2=-1$, assume

$$
1-\widehat f(k)\sim(a|k|)^\mu\quad(k\to0),\qquad f(x)\sim c|x|^{-1-\mu}\quad(|x|\to\infty),\qquad c=\frac{a^\mu\Gamma(1+\mu)\sin(\pi\mu/2)}{\pi}.
$$

Here $\Gamma$ is Euler's gamma function. Let $H$ be the height at the first strictly positive position of the walk, and let $dU$ be the ascending ladder renewal measure. Its cumulative function is $U(y)=\sum_{m\ge0}\mathbb P(H_1+\cdots+H_m\le y)$ for $y\ge0$, where the $H_j$ are independent copies of $H$ and the empty sum is zero. Thus $dU$ is supported on $[0,\infty)$ and includes a unit atom at zero. For $\delta\ge0$, define

$$
I_2(\delta)=\int_0^\infty f(\delta+y)U(y)\,dy,\qquad J(\delta)=\int_{[0,\infty)} f(\delta+y)\,dU(y).
$$

The first integral is with respect to Lebesgue measure and the second is with respect to the renewal measure, including its atom. Let $D$ have the limiting law of the difference of the two highest positions among $S_0,\ldots,S_n$ as $n\to\infty$ for integers $n\ge1$. A density of $D$ on $[0,\infty)$ is $p_{\rm gap}(\delta)=2J(\delta)I_2(\delta)$. With $b=\mu/2$ and $K=a^b/\Gamma(1-b)$, the asymptotics as $\delta\to\infty$ are

$$
I_2(\delta)\sim K\delta^{-b},\qquad \mathbb P(D>\delta)\sim K^2\delta^{-\mu},\qquad p_{\rm gap}(\delta)\sim\mu K^2\delta^{-1-\mu}.
$$

## Proof

The ladder renewal growth gives $U(y)\sim A y^b$, with $A=1/(a^b\Gamma(1+b))$. Local boundedness and this asymptotic give $U(y)\le C(1+y)^b$ for some $C>0$ and all $y\ge0$. For all sufficiently large $\delta\ge1$ and every $s\ge0$, the density tail gives $\delta^{1+2b}f(\delta(1+s))\le2c(1+s)^{-1-2b}$. Hence the rescaled integrand for $\delta^b I_2(\delta)$ is bounded by $2cC(1+s)^{-1-b}$, independently of $\delta$. The shifted-power integral gives the limiting beta value

$$
\lim_{\delta\to\infty}\delta^b I_2(\delta)=cA\int_0^\infty\frac{s^b}{(1+s)^{1+2b}}\,ds=cA\frac{\Gamma(1+b)\Gamma(b)}{\Gamma(1+2b)}=K.
$$

The last equality uses Euler's reflection formula. The first ladder-height density estimate gives $J(\delta)\sim bK\delta^{-1-b}$, so the product formula yields the density asymptotic without differentiating a survival asymptotic. Also, Tonelli's theorem gives $I_2(\delta)=\int_\delta^\infty J(t)\,dt=\mathbb P(H>\delta)$: in the swapped integral, the renewal mass at $y$ contributes for $y\le x-\delta$, where $x=t+y$. Integrating $2J(t)I_2(t)$ over $t>\delta$ amounts to integrating $2J(t)J(u)$ over $\delta<t<u$, which by symmetry equals $I_2(\delta)^2$.

## Remarks

The large-gap limit is taken after the trajectory length tends to infinity at rank one. It is not a large-rank scaling limit. The density tail of the increments is a separate hypothesis here, and the endpoint $\mu=2$ is excluded.

## Depends on

- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)
- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Characteristic function of a measure](../../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Stationary first gap of a continuous symmetric walk via ladder heights](stationary-first-gap-via-ladder-heights.md)
- [Ladder renewal growth in the symmetric Lévy-flight regime](levy-ladder-renewal-asymptotics.md)
- [Rescaling a shifted power integral of ladder renewal growth](shifted-power-integral-of-ladder-renewal-growth.md)
- [Density tail of the first ascending ladder height of a Lévy flight](levy-first-ascending-ladder-height-density-tail.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/pdf/1405.1222v2), Eqs. (1)–(2), p. 4, for the walk and characteristic-function hypothesis; §III, Eq. (29), p. 14, for the density product; §III.B, Eqs. (45)–(50), pp. 16–17, for the renewal growth, jump tail, and large-gap constants. The survival formula follows by integrating the density product.
