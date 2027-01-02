# Brown–Low asymptotic equivalence of nonparametric regression and Gaussian white noise

Let $\Theta$ be a nonempty, uniformly bounded family of Borel functions $f:[0,1]\to\mathbb R$, with $M=\sup_{f\in\Theta}\sup_{t\in[0,1]}|f(t)|<\infty$. Let the known function $\sigma:[0,1]\to(0,\infty)$ have absolutely continuous square and satisfy $| (\log\sigma)' |\le K$ almost everywhere for some $K\ge0$. Write $\sigma_{\min}=\min_{[0,1]}\sigma>0$.

For each integer $n\ge1$, put $x_{n,i}=i/(n+1)$ for $1\le i\le n$, and let $I_{n,i}=[(i-1)/n,i/n)$, with $1$ included in the last cell. Set $f_n(t)=f(x_{n,i})$ for $t\in I_{n,i}$. Assume

$$
\lim_{n\to\infty}\sup_{f\in\Theta} n\int_0^1 |f(t)-f_n(t)|^2\,dt=0.
$$

Let $\mathcal E_n$ observe the independent variables $Y_{n,i}=f(x_{n,i})+\sigma(x_{n,i})\varepsilon_i$, where each $\varepsilon_i$ has the standard normal law. Let $\mathcal G_n$ observe the continuous path $Z$ on $[0,1]$ given by $Z_0=0$ and $dZ_t=f(t)\,dt+n^{-1/2}\sigma(t)\,dW_t$, with $W$ standard Brownian motion. Both experiments are indexed by the same $f\in\Theta$. Then their global Le Cam distance satisfies $\Delta(\mathcal E_n,\mathcal G_n)\to0$. This is Theorem 4.1 of Brown and Low for the uniform design distribution.

## Proof sketch

First replace $f$ by $f_n$ in the path experiment, keeping the same diffusion. The total variation distance between the two path laws is at most $\sqrt n\,\|(f-f_n)/\sigma\|_{L^2([0,1])}/\sqrt{2\pi}$. This tends to zero uniformly over $\Theta$ by the assumed approximation condition and the positive lower bound on $\sigma$.

In the step-drift experiment, put $A_{n,i}=\int_{I_{n,i}}\sigma(t)^{-2}\,dt$. The variance-matched sufficient coordinates have independent laws $N(f(x_{n,i})\sigma(x_{n,i})\sqrt{nA_{n,i}},\sigma(x_{n,i})^2)$, where the second argument is the variance. The step-drift path can be reconstructed from these coordinates by a parameter-independent kernel. The logarithmic derivative bound gives $e^{-K/n}\le\sigma(x_{n,i})\sqrt{nA_{n,i}}\le e^{K/n}$: the square of the middle quantity is the cell average of $(\sigma(x_{n,i})/\sigma(t))^2$.

The sufficient vector and the regression vector have the same covariance. For two such Gaussian product laws, let $D$ be the Euclidean distance between their means after division in each coordinate by its common standard deviation. Brown and Low's product and normal Hellinger formulas give squared Hellinger distance $2(1-e^{-D^2/8})$ in their normalization; their $L^1$ bound therefore gives total variation at most $D/2$. Here $D\le (M/\sigma_{\min})\sqrt n\,(e^{K/n}-1)\to0$, uniformly over $f$. The identity kernels on the common sample spaces, exact equivalence of the step-drift path and sufficient vector, and the triangle inequality give the result.

## Remarks

- For a bounded Hölder ball of smoothness $\beta>1/2$, the sampling error is $O(n^{1-2\min(\beta,1)})$ after multiplication by $n$. The same proof also gives the uniform-grid variant with $x_{n,i}=i/n$ and known $\sigma$ bounded above and away from zero and satisfying $|\sigma(t)-\sigma(s)|\le C|t-s|^\gamma$ for all $s,t\in[0,1]$, with $C\ge0$ and $\gamma>1/2$. Indeed the proof only uses that each design point belongs to the closure of its cell and that $|\log\sigma(t)-\log\sigma(x_{n,i})|=O(n^{-\gamma})$ there, uniformly in $i$. This variant is a consequence of the argument, not the grid or variance hypothesis stated in Theorem 4.1.
- The smoothness threshold cannot be lowered for the full Hölder ball, even with $\sigma\equiv1$. In Remark 4.6, Brown and Low compare zero drift with $g_n(t)=c\,\operatorname{dist}(t,\{x_{n,1},\ldots,x_{n,n}\})^{1/2}$, where $c>0$ can be chosen to fit any fixed positive bound on the supremum and Hölder seminorm for $0<\beta\le1/2$. Both drifts give identical regression laws, but $\sqrt n\int_0^1 g_n(t)\,dt\to c\sqrt2/3$, so the laws of $\sqrt n Z_1$ stay separated in total variation. Any kernel from regression to white noise gives the same output law for these two drifts and must incur at least half that separation for one of them.

## Depends on

- [Le Cam pseudometric and experiment types](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)

## Proof depends on

- [Total variation for Gaussian white noise with common diffusion](gaussian-white-noise-drift-total-variation.md)
- [Weighted sufficient statistics for step-drift white noise](weighted-step-drift-white-noise-sufficiency.md)
- [Hölder sampling error for uniform step approximations](holder-uniform-grid-step-approximation.md) for the Hölder-ball application.
- The Gaussian product Hellinger identity and its total variation bound, given in Brown and Low, equations (3.5)–(3.7).

## Sources

- L. D. Brown and M. G. Low, [Asymptotic equivalence of nonparametric regression and white noise](https://doi.org/10.1214/aos/1032181159), *Annals of Statistics* 24 (1996), 2384–2398. The deterministic design is specified in (1.1) and (1.3), pp. 2385–2386; the uniform-design specialization uses (4.1)–(4.5) and Theorem 4.1, pp. 2389–2391. The counterexample is Remark 4.6, pp. 2394–2395.
