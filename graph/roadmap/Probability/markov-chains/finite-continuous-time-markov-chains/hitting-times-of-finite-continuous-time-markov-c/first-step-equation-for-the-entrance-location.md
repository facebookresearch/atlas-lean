# First-step equation for the entrance location

Let $Q$ be a [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a finite set $S$ with its discrete σ-algebra, let $R\subseteq S$ and $h\in R$, and let $X$ be the [path](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) of the chain with the [hitting time](ctmc-hitting-time.md) $H_R$. Write $\mathbb P_y$ for the probability, under the [law of the step sequence](../finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md), for the chain started at $y$, and put

$$
a_h(y)=\mathbb P_y(H_R<\infty,\ X_{H_R}=h)\qquad(y\in S).
$$

Here $X_{H_R}$ is evaluated only on the event $\{H_R<\infty\}$. Up to a null set the event $\{H_R<\infty,\ X_{H_R}=h\}$ is the countable union over $n\ge0$ of the events that the jump chain is outside $R$ at the steps before $n$ and at $h$ at step $n$, so it is measurable for the completed law. This uses that almost surely the jump chain never leaves a state of exit rate $0$, so that it does not visit $R$ for the first time after an infinite holding time.

1. For $y\in R$, $a_h(y)=1$ if $y=h$ and $a_h(y)=0$ otherwise.
2. $(Qa_h)(y)=\sum_{z\in S}Q(y,z)\,a_h(z)=0$ for every $y\in S\setminus R$.
3. $\sum_{h\in R}a_h(y)=\mathbb P_y(H_R<\infty)$ for every $y\in S$.

States of exit rate $0$ are allowed, and the states in $R$ need not be absorbing.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving step sequence of a Markov chain](../finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Hitting time of a continuous-time Markov chain](ctmc-hitting-time.md)

## Proof depends on

- [Jump matrix of a rate matrix](../finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md), whose row for a state of exit rate $0$ is the unit vector of this state, [law of one step](../finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure.md) and [holding times](../finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [First step and remaining steps of the continuous-time chain](../finite-continuous-time-markov-chains-as-path-pro/ctmc-map-first.md)
- [First-jump decomposition](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-ite.md) of the path and [of the hitting time](ctmc-hitting-time-eq-add.md)
- [Hitting time from inside the target set is zero](ctmc-hitting-time-eq-zero.md)
- [Non-explosion](../finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md), for item 3 and for the description of the event by the jump chain
- The measurability of the states of the jump chain and of the jump times, `ProbabilityTheory.measurable_ctmcJumpChain` and `ProbabilityTheory.measurable_ctmcJumpTime` in ATLAS

## Related results

- `ProbabilityTheory.sum_mul_ctmcJumpHitProb_eq_zero` in ATLAS (module `MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHitting`) states that the probability that the jump chain ever visits $R$ is harmonic for $Q$ off $R$. That probability is $\mathbb P_y(H_R<\infty)=\sum_{h\in R}a_h(y)$, by item 3 and the identification of the two hitting events, so the sum of item 2 over $h$ is that result; item 2 refines it to the location of the first entrance of the continuous-time path.

## Expansion

Compare the equations with those for hitting probabilities in the cited section.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge Series in Statistical and Probabilistic Mathematics 2, Cambridge University Press, 1997, Section 3.3: background, for hitting probabilities and mean hitting times.
- The statement in this form and its proof are derived here.
