# Last-jump identity for a minimal chain

Let $Q=(q_{ij})$ be a stable conservative rate matrix on a nonempty countable set $I$,
with $q_j=-q_{jj}$. For its minimal continuous-time Markov chain $X$, write
$p_{ij}(t)=\mathbb P_i(X_t=j)$ for the transition probabilities between states of $I$.
For every $i,j\in I$ and $t\ge 0$,

$$
p_{ij}(t)=\mathbf 1_{\{i=j\}}e^{-q_jt}
+\int_0^t e^{-q_j(t-s)}\sum_{k\in I\setminus\{j\}} p_{ik}(s)q_{kj}\,ds.
$$

The integral is a nonnegative Lebesgue integral. The identity does not require non-explosion.

## Depends on

- [Minimal chain](../jump-and-holding-time-construction-for-minimal-ctmcs.md): transition probabilities with the process sent to the cemetery at explosion.
- [Path of the minimal chain](../minimal-ctmcpath.md): the state at the observation time.

## Proof depends on

- [Joint input law](../has-minimal-ctmcinput-law.md): the jump-chain probabilities and the conditional law of the holds.
- [Jump times](../minimal-ctmcjump-time.md): sums of successive holding times.
- [Holding-time law](../minimal-ctmcholding-measure.md): the convention at an absorbing state.
- [Integrals against the exponential law](../../../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-exp-measure-eq-set-integral.md): the density at positive rates.
- [Monotone convergence](../../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): integration of increasing nonnegative partial sums.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §2.8, proof of Theorem 2.8.6, equations (2.6)–(2.7).
