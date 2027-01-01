# Fresh start of the marked Poisson input after a stopping time

Let there be $K$ classes, class $j$ arriving by a Poisson process of rate $\lambda_j>0$ with right-continuous paths and carrying service requirements that are independent and identically distributed with the nonnegative law $B_j$, all the streams and requirements independent of one another. Record the input as the $\mathbb R^{2K}$-valued process $X=(X_t)_{t\ge0}$ whose $j$th pair of coordinates counts the class-$j$ arrivals in $[0,t]$ and accumulates their service requirements.

Each class contributes the compound Poisson process whose $k$th jump is the vector $(1,b_k)$ in its own pair of coordinates and $0$ elsewhere, where $b_k$ is the $k$th class-$j$ service requirement; the $K$ contributions are independent, so $X$ is an $\mathbb R^{2K}$-valued Lévy process.

Let $(\mathcal F_t)_{t\ge0}$ be any filtration admissible for $X$, that is $\sigma(X_r:r\le t)\subseteq\mathcal F_t$ and $\mathcal F_t$ independent of $\sigma(X_{t+s}-X_t:s\ge0)$ for every $t$; the natural filtration $\mathcal F^X_t=\sigma(X_r:r\le t)$ qualifies, and so does $\sigma(Z)\vee\mathcal F^X_t$ for an initial state $Z$ independent of the input. Let $\tau$ be an almost surely finite $(\mathcal F_t)$-stopping time and write

$$
\mathcal F_\tau=\{A\in\mathcal F_\infty:A\cap\{\tau\le t\}\in\mathcal F_t\ \text{ for all }t\ge0\},\qquad \mathcal F_\infty=\sigma\Bigl(\bigcup_{t\ge0}\mathcal F_t\Bigr)
$$

for the stopping field it induces. Then $Y=(X_{t+\tau}-X_\tau)_{t\ge0}$ is independent of $\mathcal F_\tau$ and has the same finite-dimensional distributions as $X$, so it is again a Lévy process: the input begins afresh at $\tau$, with the same classes, rates and service laws. For the natural filtration the independence holds against the larger field

$$
\mathcal F^X_{\tau+}=\{A\in\mathcal F^X_\infty:A\cap\{\tau<t\}\in\mathcal F^X_t\ \text{ for all }t>0\},
$$

which contains $\mathcal F^X_\tau$.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Lévy process](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/levy-process-definition.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Natural filtration](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Independence of σ-fields](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [A compound Poisson process is a Lévy process](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/compound-poisson-process-is-a-levy-process.md), applied to each class's pair of coordinates.
- [A sum of independent Lévy processes is a Lévy process](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/sum-of-independent-levy-processes.md), which assembles the $K$ independent contributions into $X$.
- [Strong Markov property of a Lévy process](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/strong-markov-property-of-a-levy-process.md), applied to $X$ and the admissible filtration at hand.

## Sources

- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/abs/1603.00251v2), arXiv:1603.00251v2, course notes of 2016, read 13 December 2026; published in *From Lévy-Type Processes to Parabolic SPDEs*, Birkhäuser (2017), ISBN 978-3-319-34119-4, whose text was not checked here. Theorem 3.4 for the compound Poisson process constructed from jump times; the [compound Poisson process argument](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/compound-poisson-process-is-a-levy-process.md) explains the extension to the increments definition; Lemma 7.2, that a sum of independent Lévy processes is a Lévy process; Theorem 4.12 a), the independence of $\mathcal F^X_{\tau+}$ for the natural filtration (not read; unverified).
- S. P. Lalley, [*Lévy processes, stable processes, and subordinators*](http://www.stat.uchicago.edu/~lalley/Courses/385/Old/LevyProcesses.pdf), course notes for Statistics 385, University of Chicago, dated 12 April 2007, PDF produced 5 April 2011, read 13 December 2026. Section 3, Definition 3.1 and Theorem 1, which give the independence of $\mathcal F_\tau$ and the equality of finite-dimensional distributions for an admissible filtration.
