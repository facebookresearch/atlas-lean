# Non-explosion criteria and Kolmogorov equations on a countable state space

Let $Q$ be a stable conservative $Q$-matrix on a countable set $I$, with exit rates $q_i=-q_{ii}$, and let $X$ be its [minimal chain](jump-and-holding-time-construction-for-minimal-ctmcs.md) with jump chain $(Y_n)$, jump times $J_n$ and explosion time $\zeta=\sup_nJ_n$. Fix an initial state $i$.

1. **Characterization.** $\mathbb P_i(\zeta=\infty)=1$ if and only if $\sum_{n\ge0}1/q_{Y_n}=\infty$ $\mathbb P_i$-almost surely, with $1/0=\infty$.
2. **Sufficient conditions.** The chain started at $i$ does not explode if any of the following holds:
   - (a) $\sup_{j\in I}q_j<\infty$;
   - (b) $i$ is recurrent for the jump chain;
   - (c) there are $c\ge0$ and $V:I\to[0,\infty)$ with finite sublevel sets $\{V\le m\}$ for every $m$, such that $\sum_jq_{kj}V(j)$ converges and $\sum_jq_{kj}V(j)\le c\,V(k)$ for every $k\in I$.
3. **Kolmogorov equations.** If the chain does not explode from any state, its transition function $P(t)=(p_{jk}(t))$ is honest, $\sum_kp_{jk}(t)=1$ for all $j$ and $t$, and it satisfies both the backward equation $P'(t)=QP(t)$ and the forward equation $P'(t)=P(t)Q$, entrywise, with $P(0)=I$.

Example: the linear birth–death chain on $\{0,1,2,\ldots\}$ with rates $q_{n,n+1}=bn$ and $q_{n,n-1}=dn$ ($b,d\ge0$) does not explode, by criterion (c) with $V(n)=n$: $\sum_jq_{nj}V(j)=(b-d)n\le b\,V(n)$.

## Depends on

- [Minimal continuous-time Markov chain on a countable state space](jump-and-holding-time-construction-for-minimal-ctmcs.md): jump chain and the row-mass identity for honesty.
- [Jump probabilities](minimal-ctmcjump-probability.md): the jump kernel, including its absorbing rows.
- [Joint input law](has-minimal-ctmcinput-law.md): conditional independence given the whole jump chain.
- [Holding-time law](minimal-ctmcholding-measure.md): an infinite hold at rate zero.
- [Jump times](minimal-ctmcjump-time.md): the partial sums of holding times.
- [Explosion time](minimal-ctmcexplosion-time.md): the supremum of the jump times.
- [Return paths](../../foster-lyapunov-criteria/return-paths.md): the positive-time return event for a single state.

## Proof depends on

- [Scaling a gamma random variable](../../../distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-scaling/gamma-measure-map-const-mul.md): scaling of exponential clocks (shape one).
- [Mean of the exponential law](../../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md): mean holding time at a positive rate.
- [Laplace transform of the rate-one exponential law](../../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/lintegral-exp-neg-mul-exp-measure-one.md): the single-clock transform.
- [Integral of a product of independent functions](../../../foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md): factorisation of expectations under the conditional clock law.
- [Monotone convergence](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): the expectation of a nonnegative series.
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): convergence of the bounded clock transforms in expectation.
- [Bounded exit rates prevent explosion](returns-and-last-jumps/bounded-exit-rates-prevent-explosion.md): non-explosion from every state under a uniform rate bound.
- [Repeated visits after an almost-sure return](returns-and-last-jumps/repeated-visits-after-an-almost-sure-return.md): infinitely many visits to the recurrent starting state.
- [Foster–Lyapunov regularity criterion](../../../../Biology/systems-biology/stochastic-reaction-networks/stochastic-complex-balance-and-deficiency-zero/stationary-distributions-of-stochastic-reaction-networks/foster-lyapunov-criteria-for-continuous-time-markov-chains.md): the sufficient direction of criterion 1 with $d_1=c$ and $d_2=0$.
- [Foster–Lyapunov non-explosion for a jump–hold chain](../../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/ae-tendsto-jump-time-at-top.md): the positive-rate version with rates bounded on sublevel sets.
- [Minimal backward equation for a countable CTMC](minimal-backward-equation-for-countable-ctmcs.md): the backward equation and initial condition.
- [Forward equation for a minimal chain](returns-and-last-jumps/forward-equation-for-a-minimal-chain.md): entrywise differentiation, including at zero from the right, and convergence of the incoming rate sums.

## Expansion

- The equivalence between non-explosion and almost-sure divergence of the reciprocal-rate sum in (1).
- Non-explosion from a recurrent state of the jump chain in (2b).
- Non-explosion of the linear birth–death chain for all $b,d\ge0$.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), <https://www.statslab.cam.ac.uk/~jrn10//Markov/>, Theorem 2.7.1 and §2.8 (holding-time criteria and Kolmogorov equations).
- S. P. Meyn and R. L. Tweedie, [*Stability of Markovian processes III: Foster–Lyapunov criteria for continuous-time processes*](https://doi.org/10.2307/1427522), *Advances in Applied Probability* 25(3) (1993), 518–548, §2, condition (CD0) and Theorem 2.1 (stopped drift argument with a norm-like function).
- F. M. Spieksma, [*Kolmogorov forward equation and explosiveness in countable state Markov processes*](https://doi.org/10.1007/s10479-012-1262-7), *Annals of Operations Research* 241 (2016), 3–22, §§1–2, equation (1.1) and Lemma 2.2 (entrywise integral equation and countable-state non-explosion criteria).
