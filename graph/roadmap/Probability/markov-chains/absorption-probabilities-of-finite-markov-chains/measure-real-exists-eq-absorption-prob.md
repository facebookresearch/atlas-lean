# Absorption probability of a finite Markov chain along its paths

Let $\mu$ be a probability
measure and let $X$ be a Markov chain under $\mu$ with transition matrix $P$ on the states
$\{0, \dots, M\}$ (`IsFiniteMarkovChain X P ℱ μ`) that starts at the state $i$ almost surely, and
let $a$ be an absorbing state, $P(a, a) = 1$. Then the probability that the chain ever visits $a$
is the absorption probability `StochasticMatrix.absorptionProb P i a`, the limit of $P^t(i, a)$
as $t \to \infty$:

$$\mu(\exists t,\ X_t = a) = \lim_{t \to \infty} P^t(i, a).$$

## Sources

- derived here: the events $\{X_t = a\}$ increase up to null sets (`IsFiniteMarkovChain.ae_stay_of_prob_eq_one`), so the probability of their union is the limit of their probabilities $P^t(i, a)$ (`IsFiniteMarkovChain.measureReal_eq_matPow`), which converges by `StochasticMatrix.tendsto_matPow_absorptionProb`.
