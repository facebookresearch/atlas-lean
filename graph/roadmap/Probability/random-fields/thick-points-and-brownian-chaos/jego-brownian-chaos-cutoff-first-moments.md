# First-moment estimates for the Brownian chaos cutoffs

Use [Jego’s approximations](jego-brownian-multiplicative-chaos-measure.md) and the [good-event cutoffs](jego-brownian-chaos-good-events.md) for a bounded simply connected domain $D$, starting point $x_0\in D$, and $0<\gamma<2$. For Borel $A\subseteq D$ and $b\in\mathbb R$, put $T=(b,\infty)$ and

$$
I(A)=\int_A R_D(x)^{\gamma^2/2}G_D(x_0,x)\,dx.
$$

Here $R_D(x)=1/|f'(x)|$ for a conformal bijection $f:D\to\mathbb D$ with $f(x)=0$, and $G_D(x,y)=\pi\int_0^\infty p_D(s,x,y)\,ds$ for the killed standard Brownian transition density $p_D$. The normalizations give the following limits:

$$
\begin{aligned}
\lim_{\varepsilon\downarrow0}\mathbb E_{x_0}\nu_\varepsilon^\gamma(A\times T)&=I(A)\int_T\gamma e^{-\gamma t}\,dt,\\
\lim_{\varepsilon\downarrow0}\mathbb E_{x_0}\mu_\varepsilon^\gamma(A)&=\sqrt{2\pi}\,\gamma I(A).
\end{aligned}
$$

For fixed $\widehat\gamma>\gamma$ the differences of expectations between the original and truncated masses are nonnegative. Uniformly in $0<\varepsilon<\varepsilon_0$, the difference for the flat mass is bounded by a quantity tending to zero as $\varepsilon_0\downarrow0$, and that for the exponential mass by a quantity tending to zero as $\varepsilon_0\downarrow0$ and $M\to\infty$ (with $\gamma$, $\widehat\gamma$, the domain and the other fixed parameters held fixed).

## Depends on

- [Jego’s Brownian multiplicative chaos approximations](jego-brownian-multiplicative-chaos-measure.md)
- [Good-event cutoffs for Brownian multiplicative chaos](jego-brownian-chaos-good-events.md)
- [Planar Dirichlet inner product and Green’s function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Second Ray–Knight theorem for Brownian local time at inverse local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/ray-knight-second-theorem.md)

## Expansion

State the small-circle hitting and conditional exponential-local-time estimates of §2, especially Lemmas 2.1, 2.2, 2.4 and 2.5, in the Green-function normalization above. Record the Bessel barrier and tail estimates in Lemmas 3.1–3.2 used to remove the good events and the terminal window.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), (1.8)–(1.9), p. 8, Lemma 2.2 and its proof, pp. 9–10; §3, Propositions 3.1–3.2, (3.1)–(3.4), p. 15; proof on pp. 16–19 and the Bessel estimates cited there.
