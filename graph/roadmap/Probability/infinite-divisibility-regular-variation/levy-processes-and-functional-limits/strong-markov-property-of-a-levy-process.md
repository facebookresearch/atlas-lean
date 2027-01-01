# Strong Markov property of a Lévy process

Let $X=(X_t)_{t\ge0}$ be an $\mathbb R^d$-valued Lévy process. A filtration $(\mathcal F_t)_{t\ge0}$ is **admissible** for $X$ if $\sigma(X_r:r\le t)\subseteq\mathcal F_t$ for every $t\ge0$ and $\mathcal F_t$ is independent of $\sigma(X_{t+s}-X_t:s\ge0)$ for every $t\ge0$. The natural filtration $\mathcal F^X_t=\sigma(X_r:r\le t)$ is admissible, and so is $\mathcal F_t=\sigma(Z)\vee\mathcal F^X_t$ for any random element $Z$ independent of $X$.

Let $\tau$ be an almost surely finite stopping time of an admissible filtration $(\mathcal F_t)$, and let

$$
\mathcal F_\tau=\{A\in\mathcal F_\infty:A\cap\{\tau\le t\}\in\mathcal F_t\ \text{ for all }t\ge0\},\qquad \mathcal F_\infty=\sigma\Bigl(\bigcup_{t\ge0}\mathcal F_t\Bigr)
$$

be the stopping field it induces. Then the post-$\tau$ process $Y=(X_{\tau+t}-X_\tau)_{t\ge0}$ is independent of $\mathcal F_\tau$ and has the same finite-dimensional distributions as $X$; having càdlàg paths with $Y_0=0$ and those distributions, it is itself a Lévy process.

For the natural filtration the conclusion holds with the larger field

$$
\mathcal F^X_{\tau+}=\{A\in\mathcal F^X_\infty:A\cap\{\tau<t\}\in\mathcal F^X_t\ \text{ for all }t>0\}
$$

in place of $\mathcal F_\tau$.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Natural filtration](../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Independence of σ-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Informally uses

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md): the dyadic times $\tau_n=(\lfloor2^n\tau\rfloor+1)2^{-n}$ decrease to $\tau$ and take countably many values, so that the independence can be read off at each $\tau_n$ and carried to $\tau$ by the right-continuity of the paths.

## Sources

- S. P. Lalley, [*Lévy processes, stable processes, and subordinators*](http://www.stat.uchicago.edu/~lalley/Courses/385/Old/LevyProcesses.pdf), course notes for Statistics 385, University of Chicago, dated 12 April 2007, PDF produced 5 April 2011, read 13 December 2026. Section 3: Definition 3.1 (admissible filtration, and the remark that it admits events of independent processes), Definition 3.2 (the stopping field $\mathcal F_\tau$) and Theorem 1 (Strong Markov Property I), which gives the independence of $\mathcal F_\tau$ and the equality of finite-dimensional distributions for an admissible filtration; the Lévy property of $Y$ follows from those distributions and its paths.
- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/abs/1603.00251v2), arXiv:1603.00251v2, course notes of 2016, read 13 December 2026. Theorem 4.12, the strong Markov property for the natural filtration, whose part a) gives independence of $\mathcal F^X_{\tau+}$ and part b) the equality of finite-dimensional distributions (not read; unverified).
