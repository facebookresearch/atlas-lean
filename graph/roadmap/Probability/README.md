# Probability

Probability studies random phenomena through distributions, expectation, independence, concentration, and stochastic processes.

## Study stochastic processes

- **[Undergraduate course: model a service desk](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/stochastic-processes-undergraduate.md).** Start with [finite-chain hitting probabilities](markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/dirichlet-equation-for-absorption-probabilities.md), use [renewal rewards](point-processes/renewal-processes/renewal-reward-theorem.md) to measure uptime, then predict [customer delay](queueing-theory/markovian-queues/waiting-time-in-the-mm1-queue.md). An event log lets you check the difference between time waiting and total time in the system.
- **[Graduate course: approximate a random path](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/stochastic-processes-graduate.md).** Use [Donsker's principle](central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md) and [Brownian reflection](stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md) to predict a barrier crossing. Continue to stochastic integration and benchmark a simulated diffusion against the [exact mean-reverting transition](stochastic-calculus/ornstein-uhlenbeck-process/ornstein-uhlenbeck-process-from-a-deterministic-start.md).

## Explore probability

The subject starts from limit theorems for sums of independent variables.
[Laws of large numbers](laws-of-large-numbers/README.md) give almost-sure convergence, with the
[strong law](laws-of-large-numbers/strong-law-of-large-numbers/README.md) and Kolmogorov's three-series theorem, and
[central limit theorems](central-limit-theorems/README.md) give convergence in law, with the
[Berry–Esseen theorem](central-limit-theorems/berry-esseen-theorem/README.md) bounding the error by
$C\rho/(\sigma^3\sqrt{n})$. [Markov chains](markov-chains/README.md) include the convergence theorem for finite
irreducible aperiodic chains, and [stochastic calculus](stochastic-calculus/README.md) has the
[Itô integral](stochastic-calculus/it-integral/README.md) and its isometry.

[Percolation](percolation/README.md) is the largest field, with about an eighth of the articles. For Bernoulli bond
percolation on $\mathbb{Z}^d$ with $d \ge 2$ the critical probability lies strictly between $0$ and $1$
([phase transition](percolation/phase-transition/README.md)); below it, the probability that the origin is connected
to distance $n$ decays exponentially in $n$ ([sharpness](percolation/sharpness/README.md)); and on $\mathbb{Z}^2$ at
$p = 1/2$ the [Russo–Seymour–Welsh theorem](percolation/crossings/README.md) keeps the probability of crossing a
rectangle of fixed aspect ratio away from $0$ and $1$. [Correlation inequalities](correlation-inequalities/README.md)
supply the [Harris–FKG and van den Berg–Kesten inequalities](correlation-inequalities/harris-fkg-bk/README.md) and
[Reimer's inequality](correlation-inequalities/reimer-inequality/README.md), and
[high-dimensional probability](high-dimensional-probability/README.md) has bounds on the
[KLS constant](high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/kannan-lov-sz-simonovits-conjecture/README.md) of log-concave laws.

[Distributions](distributions/README.md), the second largest field, works out the moments, mass functions and tails of
named laws. About a sixth of the subject is statistics: [hypothesis testing](hypothesis-testing/README.md),
[linear models and multivariate analysis](linear-models-multivariate/README.md),
[statistical estimation](statistical-estimation/README.md), [Bayesian statistics](bayesian-statistics/README.md)
around the Dirichlet process, and [nonparametric and survival methods](nonparametric-survival/README.md) such as the
Kaplan–Meier estimator and the Cox proportional hazards model.

- [Foundations of probability](foundations/README.md)
- [Expectation, variance and moments](moments/README.md)
- [Probability distributions](distributions/README.md)
- [Characteristic functions and generating functions](characteristic-functions/README.md)
- [Infinitely divisible laws and regular variation](infinite-divisibility-regular-variation/README.md)
- [Convergence of probability measures](convergence-of-measures/README.md)
- [Laws of large numbers and random series](laws-of-large-numbers/README.md)
- [Central limit theorems and Poisson approximation](central-limit-theorems/README.md)
- [Large deviations](large-deviations/README.md)
- [Concentration inequalities](concentration-inequalities/README.md)
- [Martingales and optional stopping](martingales/README.md)
- [Random walks](random-walks/README.md)
- [Markov chains](markov-chains/README.md)
- [Branching processes](branching-processes/README.md)
- [Brownian motion and stochastic calculus](stochastic-calculus/README.md)
- [Point processes and stationary processes](point-processes/README.md)
- [Random fields](random-fields/README.md)
- [Percolation](percolation/README.md)
- [Correlation inequalities and stochastic domination](correlation-inequalities/README.md)
- [High-dimensional and geometric probability](high-dimensional-probability/README.md)
- [Statistical estimation](statistical-estimation/README.md)
- [Hypothesis testing](hypothesis-testing/README.md)
- [Linear models and multivariate analysis](linear-models-multivariate/README.md)
- [Nonparametric statistics and survival analysis](nonparametric-survival/README.md)
- [Causal inference and missing data](causal-inference/README.md)
- [Bayesian statistics](bayesian-statistics/README.md)
- [Markov kernels and disintegration](kernels/README.md)
- [Unsorted yet](not-yet-classified/README.md)

- [Queueing theory](queueing-theory/README.md)

- [Stochastic processes and stopping times](stochastic-processes/README.md)
- [Multivariate and nonparametric statistics](multivariate-and-nonparametric-statistics/README.md)
- [Statistical decision theory and minimax testing](statistical-decision-theory/README.md)
- [Asymptotic and semiparametric statistics](asymptotic-statistics/README.md)
