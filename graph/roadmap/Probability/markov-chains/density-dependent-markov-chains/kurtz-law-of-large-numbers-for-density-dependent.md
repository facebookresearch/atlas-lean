# Kurtz's law of large numbers for density-dependent chains

Fix an integer $d\ge 1$, a finite (possibly empty) set $\Lambda\subseteq\mathbb Z^d\setminus\{0\}$ of jump directions and bounded continuous rates $\beta_l:\mathbb R^d\to[0,\infty)$ for $l\in\Lambda$.

Let the $Y_l$ be independent unit-rate [Poisson counting processes](../../point-processes/poisson-processes/is-poisson-process.md) starting at zero. For each integer $N\ge 1$, let $X^N_0$ be a random point of $N^{-1}\mathbb Z^d$ independent of the clocks. Consider the càdlàg chain given by the [Poisson clock construction](poisson-clock-construction-on-the-lattice.md), with [jump rate](jump-rates-of-a-poisson-time-change.md) $N\beta_l(z)$ from $z$ to $z+l/N$:

$$X^N_t=X^N_0+\sum_{l\in\Lambda}\frac lN\,Y_l\!\left(N\int_0^t\beta_l(X^N_s)\,ds\right),\qquad t\ge 0.$$

Assume that the drift $F(z)=\sum_{l\in\Lambda}l\,\beta_l(z)$ is globally Lipschitz on $\mathbb R^d$. For $x_0\in\mathbb R^d$ let $x$ be the unique solution of $\dot x(t)=F(x(t))$, $x(0)=x_0$. If $X^N_0\to x_0$ in probability as $N\to\infty$, then for every $T>0$

$$\sup_{0\le t\le T}\bigl|X^N_t-x(t)\bigr|\longrightarrow0\qquad\text{in probability}.$$

For the Moran model with selection, take $d=1$, $\Lambda=\{1,-1\}$ and $X^N_0\in[0,1]$ almost surely. In a population of size $N$, individuals of the two types reproduce at rates $1+s\ge 0$ and $1$, respectively, and each birth replaces a uniformly chosen individual. Here $NX^N$ counts the first type. The rate functions for its frequency are

$$\beta_1(z)=(1+s)z(1-z),\qquad \beta_{-1}(z)=z(1-z)\qquad (0\le z\le 1),$$

extended by zero outside $[0,1]$. The limiting equation is $\dot x=s\,x(1-x)$.

For a related result with nonnegative counts and locally Lipschitz reaction rates, see [Kurtz's law of large numbers in supremum form](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/tendsto-measure-i-sup-deviation.md).

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Poisson clock construction of bounded lattice jump paths](poisson-clock-construction-on-the-lattice.md)
- [Jump rates of a Poisson time change](jump-rates-of-a-poisson-time-change.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Proof depends on

- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Functional law of large numbers for the unit Poisson process](../../point-processes/poisson-processes/functional-lln-and-clt-for-the-unit-poisson-proc.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Convergence in probability via subsequential a.s. convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)

## Sources

- T. G. Kurtz, *Solutions of ordinary differential equations as limits of pure jump Markov processes* (1970), <https://cir.nii.ac.jp/crid/1360579815925645568>, law of large numbers for pure jump processes (statement and proof).
- T. G. Kurtz, *Approximation of Population Processes*, CBMS-NSF Regional Conference Series in Applied Mathematics 36, SIAM (1981), <https://books.google.com/books?id=DOl9i1uN6QEC>, chapter on the law of large numbers (statement and proof).
