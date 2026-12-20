# Nussbaum asymptotic equivalence of density estimation and Gaussian white noise

Fix $1/2<\alpha<1$, $M>0$, and $\varepsilon>0$. Let $\Sigma$ be any nonempty set of probability densities $f$ on $[0,1]$ satisfying, for all $x,y\in[0,1]$,

$$
f(x)\ge\varepsilon,\qquad |f(x)-f(y)|\le M|x-y|^\alpha.
$$

The densities are with respect to Lebesgue measure, so $\int_0^1 f(t)\,dt=1$. For each positive integer $n$, define two experiments with parameter set $\Sigma$:

- $\mathcal E_n$ observes $n$ independent draws from the probability measure $P_f(dx)=f(x)\,dx$ on $[0,1]$. Its observation space is $[0,1]^n$ with its Borel sigma-algebra.
- $\mathcal G_n$ observes the continuous path $Y$ given by

$$
Y_t=\int_0^t\sqrt{f(s)}\,ds+\frac{1}{2\sqrt n}W_t,\qquad 0\le t\le1,
$$

  where $W$ is standard Brownian motion starting at zero. The observation space is $C([0,1],\mathbb R)$ with the Borel sigma-algebra of the uniform norm.

Then the Le Cam distance $\Delta$ between the two experiments tends to zero:

$$
\lim_{n\to\infty}\Delta(\mathcal E_n,\mathcal G_n)=0.
$$

The convergence is global: the approximation in each direction is uniform over the same fixed class $\Sigma$, not just over a neighborhood of one density. The assertion for an empty class is vacuous.

## Proof sketch

1. **Compare likelihoods locally.** Fix a center $f_0\in\Sigma$. On the shrinking sup-norm neighborhoods used in §2, the radius is $o(n^{-1/4})$, so local Poissonization replaces the fixed-size sample by a point process of intensity $nf(t)\,dt$. The process has independent restrictions to disjoint intervals. Nussbaum compares those pieces to interval-censored fixed-size samples and applies a functional empirical-process coupling to the censored log-likelihoods. Observations inside an interval retain their locations; observations outside it produce a single censoring symbol. The product Hellinger bound combines the interval errors, yielding the local Gaussian approximation uniformly in $f_0$ (Theorem 2.1 and its proof).
2. **Remove the center from the Gaussian model.** At fixed $f_0$, the local Gaussian variant with drift $f$ and noise coefficient $n^{-1/2}\sqrt{f_0}$ can be transformed to noise coefficient $n^{-1/2}$ and drift $2\sqrt{f_0}+(f-f_0)/\sqrt{f_0}$. Taylor's formula on $[\varepsilon,\infty)$ bounds the $L^2([0,1])$ difference of this drift from $2\sqrt f$ by a constant times $\|f-f_0\|_\infty^2=o(n^{-1/2})$, uniformly on the local neighborhoods. The Gaussian Hellinger formula then gives a vanishing error. Dividing the path by two gives the square-root drift and noise coefficient in the statement, with neither depending on $f_0$.
3. **Replace both sample halves.** Split the sample into sizes $n_1=\lfloor n/2\rfloor$ and $n_2=n-n_1$, for $n\ge2$. Use a finite-valued density estimator from the first half to select the center for replacing the second half by white noise. The mixed experiment is a product because the replacement law no longer depends on the selected center. Use a finite-valued estimator from the white-noise half to select the center for replacing the first half as well (Lemmas 3.1 and 3.4 and the proof of Theorem 1.1). The resulting paths $Y_1,Y_2$ have independent noises and the same drift. Their weighted average $(n_1Y_1+n_2Y_2)/n$ has the required law; their difference is independent of that average and has a law not depending on $f$. Thus the pair and the single path are exactly equivalent as experiments.

## Depends on

- [Le Cam pseudometric and experiment types](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)

## Proof depends on

- [Local Poissonization of a density experiment](local-density-poissonization.md)
- [Functional KMT coupling for the uniform empirical process](functional-empirical-process-kmt-coupling.md)
- [Hellinger distance](../../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md), including its product bound
- [Hellinger distance between white-noise drifts](white-noise-drift-hellinger-distance.md)
- [Replacing one factor of an experiment using a finite pilot](finite-pilot-experiment-replacement.md)

## Sources

- Michael Nussbaum, [Asymptotic equivalence of density estimation and Gaussian white noise](https://doi.org/10.1214/aos/1032181160), *Annals of Statistics* 24 (1996), 2399–2430. Theorem 1.1 and equations (1)–(4), p. 2400; proof of Theorem 2.1 and equation (23), p. 2408; equations (37)–(38), p. 2411; and proof of Theorem 1.1, p. 2412.
- Related work: L. D. Brown, A. V. Carter, M. G. Low and C.-H. Zhang, *Equivalence theory for density estimation, Poisson processes and Gaussian white noise with drift*, *Annals of Statistics* 32 (2004), 2074–2097, doi:10.1214/009053604000000012.
